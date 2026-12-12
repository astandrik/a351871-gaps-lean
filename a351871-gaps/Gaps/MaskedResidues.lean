import Gaps.UniversalMasks
import Mathlib.Data.Nat.GCD.BigOperators

/-! Any fixed modulus can be made blind to the binary mask, even when the
whole open path must return modulo that modulus on both coordinates. -/

namespace A351871.WordLift

open LargeGcdRefinement OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem neutral_fix {w : List ℕ} {m : ℕ} (neutral : Neutral m w) :
    pairCongruent m (backward w (-1,-1)) (-1,-1) ∧ Signs m w (-1,-1) := by
  induction w with
  | nil => simp [pairCongruent, Signs, backward]
  | cons g gs ih =>
    obtain ⟨near,rest⟩ := ih (fun h mem ↦ neutral h (by simp [mem]))
    have eq := neutral g (by simp)
    have step : pairCongruent m (backwardStep g (-1,-1)) (-1,-1) :=
      mod_one_step eq (-1) (-1)
    have first : pairCongruent m (backward (g::gs) (-1,-1)) (-1,-1) :=
      congruent_trans (backward_congruent m [g] near) step
    refine ⟨first, signs_cons.mpr ⟨?_,rest⟩⟩
    have same := same_content first
    rw [show content (-1,-1) = 1 by decide] at same
    have gEq : m.gcd g = m.gcd 1 := by rw [Nat.gcd_rec,show g%m=1%m from eq,← Nat.gcd_rec]
    exact same.trans gEq.symm

theorem crt_avoiding (w : List ℕ) {m : ℕ} (positive : 0 < m)
    (r : ℕ → ℕ) :
    ∃ x : ℕ, (m:ℤ) ∣ (x:ℤ)-(-1) ∧
      ∀ p ∈ testPrimes w, ¬p ∣ m → x ≡ r p [MOD modulus w p] := by
  let primes := (testPrimes w).filter fun p ↦ ¬p ∣ m
  have prop (p : ℕ) (mem : p ∈ primes) : Nat.Prime p ∧ ¬p ∣ m := by
    obtain ⟨inside,outside⟩ := Finset.mem_filter.mp mem
    exact ⟨Nat.prime_of_mem_primeFactors inside,outside⟩
  let u := ∏ p ∈ primes, modulus w p
  have cp : m.Coprime u := Nat.coprime_prod_right_iff.mpr (fun p inside ↦
    (prop p inside).1.coprime_pow_of_not_dvd (prop p inside).2)
  obtain ⟨a,prior⟩ := crt_powers primes (fun p h ↦ (prop p h).1) (depth w) r
  obtain ⟨x,minus,combined⟩ := Nat.chineseRemainder cp (m-1) a
  refine ⟨x,?_,?_⟩
  · have toward := Nat.modEq_iff_dvd.mp minus.symm
    have neg : (m:ℤ) ∣ (((m-1:ℕ):ℤ)-(-1)) := by
      rw [show ((m-1:ℕ):ℤ)-(-1)=(m:ℤ) by omega]
    simpa only [sub_add_sub_cancel] using dvd_add toward neg
  · intro p inside outside
    have mem : p ∈ primes := Finset.mem_filter.mpr ⟨inside,outside⟩
    exact (combined.of_dvd (Finset.dvd_prod_of_mem _ mem)).trans (prior p mem)

theorem enlarge {w : List ℕ} {d m : ℕ} (cover : Covers d w) (positive : 0 < m) :
    Covers (m*d) w := by
  refine ⟨Nat.mul_pos positive cover.positive,dvd_mul_of_dvd_right cover.even _,
    fun p prime low ↦ dvd_mul_of_dvd_right (cover.small p prime low) _,
    fun g mem ↦ dvd_mul_of_dvd_right (cover.labels g mem) _, ?_⟩
  intro g mem p prime div
  rcases prime.dvd_mul.mp div with left|right
  · rw [Nat.mul_comm g p]
    exact Nat.mul_dvd_mul left (cover.labels g mem)
  · exact dvd_mul_of_dvd_right (cover.spare g mem p prime right) _

theorem compatible_minus_one {w : List ℕ} (labels : OddLabels w) {m : ℕ} (positive : 0 < m)
    (neutral : Neutral m w) (tests : LocalTests w) :
    ∃ z, OddPoint z ∧ Signs (m*(base w*base w)) w z ∧ pairCongruent m z (-1,-1) := by
  classical
  choose! x y parity valid using tests
  obtain ⟨a,ax,rx⟩ := crt_avoiding w positive x
  obtain ⟨b,by_,ry⟩ := crt_avoiding w positive y
  let z : Point := (a,b)
  have near : pairCongruent m z (-1,-1) := ⟨ax,by_⟩
  have selected (p : ℕ) (mem : p ∈ testPrimes w) (outside : ¬p ∣ m) :
      pairCongruent (modulus w p) z (x p,y p) :=
    ⟨Nat.modEq_iff_dvd.mp (rx p mem outside).symm, Nat.modEq_iff_dvd.mp (ry p mem outside).symm⟩
  have passM := signs_transport near (neutral_fix neutral).2
  have parityZ : OddPoint z := by
    by_cases two : 2 ∣ m
    · exact mod_two_odd two near (by unfold OddPoint; decide : OddPoint (-1,-1))
    have mem := (mem_testPrimes labels 2).mpr ⟨Nat.prime_two,Or.inl (le_max_right ..)⟩
    apply mod_two_odd (prime_depth_dvd Nat.prime_two) (selected 2 mem two)
    obtain ⟨⟨_,u⟩,⟨_,v⟩⟩ := parity 2 mem rfl
    change (x 2 : ℤ)%2=1 ∧ (y 2 : ℤ)%2=1
    omega
  have powers (p : ℕ) (mem : p ∈ testPrimes w) : Signs (modulus w p) w z := by
    by_cases included : p ∣ m
    · have prime := Nat.prime_of_mem_primeFactors mem
      have allOne : Neutral p w := fun g inside ↦ (neutral g inside).of_dvd included
      have test := signs_transport (congruent_weaken included near) (all_one_witness prime allOne).2
      exact unit_model_to_power prime test (fun g h ↦ prime_not_one prime (allOne g h)) _
    · exact signs_transport (selected p mem included) (valid p mem)
  have joint := from_powers labels powers
  refine ⟨z,parityZ,?_,near⟩
  intro i
  have eq := neutral _ (List.getElem_mem i.isLt)
  have aGcd : m.gcd w[i.val]=1 := by
    rw [Nat.gcd_rec,show w[i.val]%m = 1%m from eq,← Nat.gcd_rec,Nat.gcd_one_right]
  have cp : m.Coprime (content (backward (w.drop i.val) z)) := (passM i).trans aGcd
  have cg : m.Coprime w[i.val] := aGcd
  rw [cp.gcd_mul_left_cancel, cg.gcd_mul_left_cancel]
  exact joint i

theorem return_shadow {w : List ℕ} {m : ℕ} (positive : 0 < m) (neutral : Neutral m w)
    (labels : OddLabels w) (tests : LocalTests w) {u v : ℕ} (up : 0 < u) (vp : 0 < v)
    (co : u.Coprime v) :
    ∃ x y k : ℕ, 0 < k ∧ ∀ j : ℕ, Odd (x+j*k*u) ∧ Odd (y+j*k*v) ∧
      orbitGcds (x+j*k*u) (y+j*k*v) 0 w.length = w ∧
      (m ∣ (x+j*k*u)+1) ∧ (m ∣ (y+j*k*v)+1) := by
  obtain ⟨z,odd,pass,near⟩ := compatible_minus_one labels positive neutral tests
  obtain ⟨x,y,k,hk,all⟩ := on_ray_through labels (enlarge (base_covers labels) positive)
    odd pass up vp co
  refine ⟨x,y,k,hk,?_⟩
  intro j
  obtain ⟨ox,oy,word,proj⟩ := all j
  have lhs := congruent_weaken (dvd_mul_right m (base w*base w)) proj
  have same := congruent_trans lhs
    (congruent_trans (backward_congruent m w near) (neutral_fix neutral).1)
  refine ⟨ox,oy,word,Int.natCast_dvd_natCast.mp ?_,Int.natCast_dvd_natCast.mp ?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one,sub_neg_eq_add] using same.1
  · simpa only [Nat.cast_add,Nat.cast_one,sub_neg_eq_add] using same.2

end A351871.WordLift
