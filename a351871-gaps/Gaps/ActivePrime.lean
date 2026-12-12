import Gaps.WordWitness

namespace A351871.WordLift

open LargeGcdRefinement
set_option autoImplicit false
set_option maxHeartbeats 1500000

def Neutral (p : ℕ) (word : List ℕ) : Prop := ∀ g ∈ word, g ≡ 1 [MOD p]

/-- At each prime of a nonunit mark, we require that the preceding part survives
in reverse from zero. The later labels imitate units to precision g². -/
def Tagged (p : ℕ) (word : List ℕ) : Prop :=
  ∃ (before : List ℕ) (g : ℕ) (after : List ℕ), word = before ++ g :: after ∧
    p ∣ g ∧ (∀ h ∈ before, ¬p ∣ h) ∧ Signs p before (0,0) ∧ Neutral (g*g) after

private theorem next_of_zero {p g : ℕ} (prime : Nat.Prime p) (div : p ∣ g) (gp : 0 < g) (e : ℕ) :
    pairCongruent p (backwardStep g (0,1)) (0,0) ∧
    (p^e).gcd (content (backwardStep g (0,1))) = (p^e).gcd g := by
  have factor : (g : ℤ)*1-0-(g : ℤ)^2 = -((g*(g-1):ℕ):ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub gp, Nat.cast_one]
    ring
  have cop : (g-1).Coprime p := by
    apply Nat.Coprime.symm
    rw [prime.coprime_iff_not_dvd]
    intro both
    have result := Nat.dvd_sub div both
    rw [show g-(g-1)=1 by omega] at result
    exact prime.not_dvd_one result
  constructor
  · constructor
    · change (p:ℤ) ∣ (g:ℤ)*1-0-(g:ℤ)^2-0
      rw [factor,sub_zero,dvd_neg,Int.natCast_dvd_natCast]
      exact dvd_mul_of_dvd_left div _
    · simp [backwardStep]
  · simp only [content,backwardStep,factor,Int.natAbs_neg,Int.natAbs_natCast,Int.natAbs_zero,
      Nat.gcd_zero_right]
    exact (cop.pow_right e).gcd_mul_right_cancel_right g

theorem tagged_witness {w : List ℕ} {p : ℕ} (labels : OddLabels w)
    (prime : Nat.Prime p) (big : 3*2^w.length < p) (mark : Tagged p w) :
    ∃ x y : ℕ, (p = 2 → Odd x ∧ Odd y) ∧ Signs (modulus w p) w (x,y) := by
  obtain ⟨before,g,after,wordEq,div,early,zero,late⟩ := mark
  have gp := (labels g (by rw [wordEq];simp)).pos
  have eg : ∀ h ∈ w, h.factorization p ≤ g.factorization p := by
    intro h mem
    rw [wordEq,List.mem_append,List.mem_cons] at mem
    rcases mem with prev|same|following
    · rw [Nat.factorization_eq_zero_of_not_dvd (early h prev)]
      exact Nat.zero_le _
    · rw [same]
    · have eq := late h following
      have avoid := prime_not_one prime (eq.of_dvd (dvd_mul_of_dvd_left div _))
      rw [Nat.factorization_eq_zero_of_not_dvd avoid]
      exact Nat.zero_le _
  have bound : depth w p ≤ g.factorization p + 1 := by
    apply Nat.succ_le_succ
    exact Finset.sup_le fun h mem ↦ eg h (List.mem_toFinset.mp mem)
  have dg : p^g.factorization p ∣ g :=
    (prime.pow_dvd_iff_le_factorization gp.ne').mpr le_rfl
  have deeper : modulus w p ∣ g*g := by
    refine (Nat.pow_dvd_pow p bound).trans ?_
    rw [pow_succ]
    exact Nat.mul_dvd_mul dg div
  have one : Neutral (modulus w p) after := fun h mem ↦ (late h mem).of_dvd deeper
  have cap : 2^after.length*(0+1+2) < p := by
    have size : after.length ≤ w.length := by rw [wordEq,List.length_append,List.length_cons]; omega
    rw [Nat.mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) size)) big
  obtain ⟨x,y,suffix,close⟩ := follow_suffix prime (show 0 < depth w p by unfold depth; omega)
    one (by decide : 0 < 1) cap
  let endpoint : Point := ((x:ℤ),(y:ℤ))
  have atHead : pairCongruent (modulus w p) (backward (g::after) endpoint) (backwardStep g (0,1)) :=
    backward_congruent (modulus w p) [g] close
  obtain ⟨zeroEnd,matchHead⟩ := next_of_zero prime div gp (depth w p)
  have matchG : Signs (modulus w p) (g::after) endpoint :=
    signs_cons.mpr ⟨(same_content atHead).trans matchHead,suffix⟩
  have zeroBack := congruent_trans (congruent_weaken (prime_depth_dvd prime) atHead) zeroEnd
  have beforeMatch := unit_model_to_power prime (signs_transport zeroBack zero) early (depth w p)
  have tp : 2 < p := lt_of_lt_of_le (by decide : 2 < 3)
    ((Nat.le_mul_of_pos_right _ (show 0 < 2^w.length by positivity)).trans big.le)
  refine ⟨x,y,fun eq ↦ False.elim (by omega),?_⟩
  exact (show Signs (modulus w p) w endpoint by
    exact (congrArg (fun word ↦ Signs (modulus w p) word endpoint) wordEq).mpr
      ((signs_append _ _ _ _).mpr ⟨beforeMatch,matchG⟩))

theorem certificates_imply_local {w : List ℕ} (labels : OddLabels w)
    (covered : ∀ p : ℕ, Nat.Prime p → p ≤ max w.length 2 → Neutral p w)
    (tagged : ∀ p : ℕ, Nat.Prime p → p ∣ w.prod → 3*2^w.length < p ∧ Tagged p w) :
    LocalTests w := by
  intro p mem
  obtain ⟨prime,which⟩ := (mem_testPrimes labels p).mp mem
  rcases which with under|div
  · exact small_prime_witness prime (covered p prime under) (depth w p)
  · exact tagged_witness labels prime (tagged p prime div).1 (tagged p prime div).2

end A351871.WordLift
