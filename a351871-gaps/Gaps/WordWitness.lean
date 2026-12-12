import Gaps.FiniteWordTest

/-! Local witnesses for arbitrarily large pairwise coprime choices of nonunit
labels. The positions of all unit steps are prescribed before the construction. -/

namespace A351871.WordLift

open LargeGcdRefinement
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem congruent_trans {m : ℕ} {a b c : Point}
    (prior : pairCongruent m a b) (after : pairCongruent m b c) : pairCongruent m a c :=
  ⟨by simpa only [sub_add_sub_cancel] using dvd_add prior.1 after.1,
   by simpa only [sub_add_sub_cancel] using dvd_add prior.2 after.2⟩

theorem congruent_weaken {m n : ℕ} (d : n ∣ m) {a b : Point} (same : pairCongruent m a b) :
    pairCongruent n a b := by
  have cast := Int.natCast_dvd_natCast.mpr d
  exact ⟨cast.trans same.1,cast.trans same.2⟩

theorem signs_cons {m g : ℕ} {gs : List ℕ} {s : Point} :
    Signs m (g::gs) s ↔
      m.gcd (content (backwardStep g (backward gs s))) = m.gcd g ∧ Signs m gs s := by
  rw [signs_iff, segmentResidueCheck, Bool.and_eq_true, decide_eq_true_eq, signs_iff]
  rfl

theorem signs_append (m : ℕ) (u v : List ℕ) (s : Point) :
    Signs m (u++v) s ↔ Signs m u (backward v s) ∧ Signs m v s := by
  induction u with
  | nil => simp [Signs]
  | cons g gs ih =>
    rw [List.cons_append, signs_cons, signs_cons (gs := gs), ih, and_assoc]
    simp only [backward,List.foldr_append]

theorem mod_one_step {m g : ℕ} (eq : g ≡ 1 [MOD m]) (a b : ℤ) :
    pairCongruent m (backwardStep g (b,a+b+1)) (a,b) := by
  have d : (m:ℤ) ∣ (g:ℤ)-1 := by
    simpa only [Nat.cast_one] using Nat.modEq_iff_dvd.mp eq.symm
  constructor
  · change (m:ℤ) ∣ (g:ℤ)*(a+b+1) - b - (g:ℤ)^2 - a
    rw [show (g:ℤ)*(a+b+1) - b - (g:ℤ)^2 - a =
      ((g:ℤ)-1)*(a+b-g) by ring]
    exact dvd_mul_of_dvd_left d _
  · simp [backwardStep]

theorem prime_not_one {p g : ℕ} (prime : Nat.Prime p) (eq : g ≡ 1 [MOD p]) :
    ¬p ∣ g := by
  have unit : g%p = 1%p := eq
  rw [Nat.mod_eq_of_lt prime.one_lt] at unit
  exact fun d ↦ Nat.one_ne_zero (unit.symm.trans (Nat.mod_eq_zero_of_dvd d))

theorem all_one_witness {w : List ℕ} {p : ℕ} (prime : Nat.Prime p)
    (one : ∀ g ∈ w, g ≡ 1 [MOD p]) :
    pairCongruent p (backward w (-1,-1)) (-1,-1) ∧ Signs p w (-1,-1) := by
  induction w with
  | nil => simp [pairCongruent, Signs, backward]
  | cons g gs ih =>
    obtain ⟨near,rest⟩ := ih (fun h mem ↦ one h (by simp [mem]))
    have eq := one g (by simp)
    have step : pairCongruent p (backwardStep g (-1,-1)) (-1,-1) :=
      mod_one_step eq (-1) (-1)
    have first : pairCongruent p (backward (g::gs) (-1,-1)) (-1,-1) :=
      congruent_trans (backward_congruent p [g] near) step
    refine ⟨first, signs_cons.mpr ⟨?_,rest⟩⟩
    have same := same_content first
    rw [show content (-1,-1) = 1 by decide,Nat.gcd_one_right] at same
    exact same.trans (prime.coprime_iff_not_dvd.mpr (prime_not_one prime eq)).gcd_eq_one.symm

theorem unit_model_to_power {p : ℕ} (prime : Nat.Prime p) {w : List ℕ} {s : Point}
    (pass : Signs p w s) (avoid : ∀ g ∈ w, ¬p ∣ g) (e : ℕ) : Signs (p^e) w s := by
  intro i
  have label := prime.coprime_iff_not_dvd.mpr (avoid _ (List.getElem_mem i.isLt))
  have cp : Nat.Coprime p (content (backward (w.drop i.val) s)) :=
    (pass i).trans label.gcd_eq_one
  exact (cp.pow_left e).gcd_eq_one.trans (label.pow_left e).gcd_eq_one.symm

theorem small_prime_witness {p : ℕ} (prime : Nat.Prime p) {w : List ℕ}
    (one : ∀ g ∈ w, g ≡ 1 [MOD p]) (e : ℕ) :
    ∃ x y : ℕ, (p = 2 → Odd x ∧ Odd y) ∧ Signs (p^e) w (x,y) := by
  have component : (p:ℤ) ∣ ((p-1:ℕ):ℤ)-(-1) := by
    have := prime.one_lt
    rw [show ((p-1:ℕ):ℤ)-(-1) = (p:ℤ) by omega]
  have changeEnd : pairCongruent p (↑(p-1),↑(p-1)) (-1,-1) := ⟨component,component⟩
  refine ⟨p-1,p-1,?_,unit_model_to_power prime
    (signs_transport changeEnd (all_one_witness prime one).2)
    (fun g mem ↦ prime_not_one prime (one g mem)) e⟩
  intro two
  rw [two]
  decide

/-- All labels in the suffix agree with a unit step modulo the selected prime power.
Prescribe a nonnegative entry and propagate that simpler word forward. -/
theorem follow_suffix {p e : ℕ} (prime : Nat.Prime p) (ep : 0 < e)
    {w : List ℕ} (one : ∀ g ∈ w, g ≡ 1 [MOD p^e]) {a b : ℕ} (bp : 0 < b)
    (small : 2^w.length*(a+b+2) < p) :
    ∃ x y : ℕ, Signs (p^e) w (x,y) ∧ pairCongruent (p^e) (backward w (x,y)) (a,b) := by
  induction w generalizing a b with
  | nil => exact ⟨a,b,by simp [Signs],by simp [backward,pairCongruent]⟩
  | cons g gs ih =>
    have div : p ∣ p^e := dvd_pow_self p ep.ne'
    have h := one g (by simp)
    have coprime := prime.coprime_iff_not_dvd.mpr (prime_not_one prime (h.of_dvd div))
    have cap : 2^gs.length*((b+(a+b+1))+2) < p := by
      rw [List.length_cons,pow_succ, Nat.mul_assoc] at small
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) small
    have bSmall : b < p := by
      have pos : 0 < 2^(g::gs).length := by positivity
      have lower := Nat.le_mul_of_pos_left (a+b+2) pos
      omega
    obtain ⟨x,y,rest,last⟩ := ih (fun h mem ↦ one h (by simp [mem])) (a := b) (b := a+b+1)
      (by omega) cap
    have model : pairCongruent (p^e) (backwardStep g ((b:ℤ),((a+b+1:ℕ):ℤ))) ((a:ℤ),(b:ℤ)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using mod_one_step h a b
    have same := congruent_trans (backward_congruent (p^e) [g] last) model
    have impossible : ¬p ∣ content ((a:ℤ),(b:ℤ)) := by
      intro divisor
      exact (not_le_of_gt bSmall)
        (Nat.le_of_dvd bp (Int.natCast_dvd_natCast.mp (content_dvd.mp divisor).2))
    have cg := prime.coprime_iff_not_dvd.mpr impossible
    refine ⟨x,y,signs_cons.mpr ⟨?_,rest⟩,same⟩
    exact (same_content same).trans ((cg.pow_left e).gcd_eq_one.trans (coprime.pow_left e).gcd_eq_one.symm)

end A351871.WordLift
