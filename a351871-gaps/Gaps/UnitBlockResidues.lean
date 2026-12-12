import Gaps.FibonacciBlocks

namespace A351871

open OMA.S_oeis_a351871

private def shiftedStateMod (m a b i : ℕ) : ZMod m × ZMod m :=
  ((↑((st a b i).1 + 1) : ZMod m), (↑((st a b i).2 + 1) : ZMod m))

private def fibStepMod (m : ℕ) (s : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (s.2, s.1 + s.2)

private theorem nat_residue_zero_iff_dvd (n m : ℕ) : (n : ZMod m) = 0 ↔ m ∣ n := by
  rw [← Int.cast_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast]

private theorem congruent_step_shiftedStateMod (m : ℕ) {a b i : ℕ}
    (h : orbitGcd a b i ≡ 1 [MOD m]) :
    shiftedStateMod m a b (i + 1) = fibStepMod m (shiftedStateMod m a b i) := by
  refine Prod.ext rfl ?_
  have hGcd : (st a b i).1.gcd (st a b i).2 ≡ 1 [MOD m] := h
  have step := gcd_step_shift_congruence hGcd
  simpa only [shiftedStateMod, fibStepMod, st, Nat.cast_add] using
    (ZMod.natCast_eq_natCast_iff _ _ m).mpr step

private theorem congruent_block_shiftedStateMod (m : ℕ) {a b start k : ℕ}
    (steps : ∀ i < k, orbitGcd a b (start + i) ≡ 1 [MOD m]) :
    shiftedStateMod m a b (start + k) = (fibStepMod m)^[k] (shiftedStateMod m a b start) := by
  induction k with
  | zero => rfl
  | succ k prev =>
    rw [show start + (k + 1) = start + k + 1 by omega,
      congruent_step_shiftedStateMod m (steps k (Nat.lt_succ_self _)),
      prev (fun i hi ↦ steps i (Nat.lt_succ_of_lt hi)), Function.iterate_succ_apply']

private theorem unit_block_shiftedStateMod (m : ℕ) {a b start k : ℕ}
    (units : ∀ i < k, orbitGcd a b (start + i) = 1) :
    shiftedStateMod m a b (start + k) = (fibStepMod m)^[k] (shiftedStateMod m a b start) :=
  congruent_block_shiftedStateMod m (fun i hi ↦ by rw [units i hi])

private theorem nondvd_avoids_one_pair {m a b i : ℕ} (missing : ¬ m ∣ orbitGcd a b i) :
    shiftedStateMod m a b i ≠ (1, 1) := by
  intro eq
  have left := congrArg Prod.fst eq
  have right := congrArg Prod.snd eq
  change ((↑((st a b i).1 + 1) : ZMod m)) = 1 at left
  change ((↑((st a b i).2 + 1) : ZMod m)) = 1 at right
  have divides (n : ℕ) (h : ((↑(n + 1) : ZMod m)) = 1) : m ∣ n := by
    have eq : (n : ZMod m) + 1 = 0 + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one, zero_add] using h
    exact (nat_residue_zero_iff_dvd n m).mp (add_right_cancel eq)
  have pairDivides : m ∣ orbitGcd a b i := Nat.dvd_gcd (divides _ left) (divides _ right)
  exact missing pairDivides

private theorem congruent_avoids_one_pair {m a b i : ℕ} (hm : 1 < m)
    (congruence : orbitGcd a b i ≡ 1 [MOD m]) : shiftedStateMod m a b i ≠ (1, 1) := by
  apply nondvd_avoids_one_pair
  intro dvd
  change orbitGcd a b i % m = 1 % m at congruence
  rw [Nat.mod_eq_zero_of_dvd dvd, Nat.mod_eq_of_lt hm] at congruence
  omega

private theorem unit_avoids_one_pair {m a b i : ℕ} (hm : 1 < m) (unit : orbitGcd a b i = 1) :
    shiftedStateMod m a b i ≠ (1, 1) := by
  apply nondvd_avoids_one_pair
  rw [unit]
  exact fun dvd ↦ (not_le_of_gt hm) (Nat.le_of_dvd Nat.one_pos dvd)

private theorem fibStepMod_injective (m : ℕ) : Function.Injective (fibStepMod m) := by
  intro x y eq
  have right : x.2 = y.2 := congrArg Prod.fst eq
  have sum : x.1 + x.2 = y.1 + y.2 := congrArg Prod.snd eq
  rw [right] at sum
  exact Prod.ext (add_right_cancel sum) right

private theorem fibStepMod_from_one_pair (m t : ℕ) :
    (fibStepMod m)^[t] (1, 1) = ((Nat.fib (t + 1) : ZMod m), (Nat.fib (t + 2) : ZMod m)) := by
  induction t with
  | zero => simp [Nat.fib]
  | succ t prev =>
    rw [Function.iterate_succ_apply', prev]
    refine Prod.ext rfl ?_
    change (Nat.fib (t + 1) : ZMod m) + (Nat.fib (t + 2) : ZMod m) = (Nat.fib (t + 1 + 2) : ZMod m)
    rw [Nat.fib_add_two (n := t + 1), Nat.cast_add]

/-- If the shifted Fibonacci pair `(1,1)` returns modulo `m` in `t` steps,
a block of at least `t` gcds congruent to one modulo `m` cannot end at a gcd
divisible by `m`. -/
theorem congruent_block_terminal_avoids_fibonacci_modulus {m t a b start k : ℕ} (hm : 1 < m)
    (positive : 0 < t) (long : t ≤ k) (leftFib : (Nat.fib (t + 1) : ZMod m) = 1)
    (rightFib : (Nat.fib (t + 2) : ZMod m) = 1)
    (steps : ∀ i < k, orbitGcd a b (start + i) ≡ 1 [MOD m]) : ¬ m ∣ orbitGcd a b (start + k) := by
  intro divides
  have shiftedOne (n : ℕ) (h : m ∣ n) : ((↑(n + 1) : ZMod m)) = 1 := by
    rw [Nat.cast_add, (nat_residue_zero_iff_dvd n m).mpr h, zero_add, Nat.cast_one]
  have terminal : shiftedStateMod m a b (start + k) = (1, 1) :=
    Prod.ext (shiftedOne _ (divides.trans (Nat.gcd_dvd_left _ _)))
      (shiftedOne _ (divides.trans (Nat.gcd_dvd_right _ _)))
  have periodic : (fibStepMod m)^[t] (1, 1) = (1, 1) := by
    rw [fibStepMod_from_one_pair, leftFib, rightFib]
  let suffix := start + (k - t)
  have before (i : ℕ) (hi : i < t) : orbitGcd a b (suffix + i) ≡ 1 [MOD m] := by
    have inside : k - t + i < k := by omega
    simpa only [suffix, Nat.add_assoc] using steps (k - t + i) inside
  have eval := congruent_block_shiftedStateMod m before
  have endIndex : suffix + t = start + k := by dsimp only [suffix]; omega
  rw [endIndex, terminal] at eval
  have forced : shiftedStateMod m a b suffix = (1, 1) :=
    (fibStepMod_injective m).iterate t (eval.symm.trans periodic.symm)
  exact congruent_avoids_one_pair hm (steps (k - t) (by omega)) forced

/-- A short return of the inverse Fibonacci seed also excludes a terminal divisor. -/
theorem congruent_block_terminal_avoids_inverse_return {m t a b start k : ℕ} (hm : 1 < m)
    (positive : 0 < t) (short : t ≤ k) (returns : (undoResidue m)^[t] (1, 1) = (1, 1))
    (steps : ∀ i < k, orbitGcd a b (start + i) ≡ 1 [MOD m]) : ¬ m ∣ orbitGcd a b (start + k) := by
  have inverse : Function.LeftInverse (fibStepMod m) (undoResidue m) := by
    intro state
    refine Prod.ext rfl ?_
    simp only [fibStepMod, undoResidue]
    ring
  have forward := inverse.iterate t ((1, 1) : ZMod m × ZMod m)
  change (fibStepMod m)^[t] ((undoResidue m)^[t] (1, 1)) = (1, 1) at forward
  rw [returns, fibStepMod_from_one_pair] at forward
  exact congruent_block_terminal_avoids_fibonacci_modulus hm positive short
    (congrArg Prod.fst forward) (congrArg Prod.snd forward) steps

/-- Each divisor `m > 1` of the terminal gcd must satisfy `k < m²` if the
preceding `k` gcds are one modulo `m`. -/
theorem congruent_block_terminal_divisor_square_gt {m a b start k : ℕ} (hm : 1 < m)
    (steps : ∀ i < k, orbitGcd a b (start + i) ≡ 1 [MOD m])
    (divides : m ∣ orbitGcd a b (start + k)) : k < m ^ 2 := by
  let _ : NeZero m := ⟨by omega⟩
  let seq (i : Fin (m ^ 2 + 1)) : ZMod m × ZMod m := (fibStepMod m)^[i.val] (1, 1)
  have size : Fintype.card (ZMod m × ZMod m) < Fintype.card (Fin (m ^ 2 + 1)) := by
    simp [Fintype.card_prod, ZMod.card, pow_two]
  obtain ⟨i, j, distinct, same⟩ := Fintype.exists_ne_map_eq_of_card_lt seq size
  have fromCollision {i j : Fin (m ^ 2 + 1)} (order : i < j) (eq : seq i = seq j) :
      ∃ t, 0 < t ∧ t ≤ m ^ 2 ∧ (fibStepMod m)^[t] (1, 1) = ((1, 1) : ZMod m × ZMod m) := by
    let t := j.val - i.val
    have smaller : i.val < j.val := order
    have upper := j.isLt
    refine ⟨t, by dsimp only [t]; omega, by dsimp only [t]; omega, ?_⟩
    change (fibStepMod m)^[i.val] (1, 1) = (fibStepMod m)^[j.val] (1, 1) at eq
    have add : j.val = i.val + t := by dsimp only [t]; omega
    rw [add, Function.iterate_add_apply] at eq
    exact (fibStepMod_injective m).iterate i.val eq.symm
  obtain ⟨t, positive, short, periodic⟩ := (lt_or_gt_of_ne distinct).elim
    (fun order ↦ fromCollision order same) (fun order ↦ fromCollision order same.symm)
  rw [fibStepMod_from_one_pair] at periodic
  by_contra! long
  exact congruent_block_terminal_avoids_fibonacci_modulus hm positive (short.trans long)
    (congrArg Prod.fst periodic) (congrArg Prod.snd periodic) steps divides

theorem unit_block_terminal_divisor_square_gt {m a b start k : ℕ} (hm : 1 < m)
    (units : ∀ i < k, orbitGcd a b (start + i) = 1)
    (divides : m ∣ orbitGcd a b (start + k)) : k < m ^ 2 :=
  congruent_block_terminal_divisor_square_gt hm (fun i hi ↦ by rw [units i hi]) divides

/-- Fixed moduli useful for testing the terminal gcd after a long unit block. -/
theorem unit_block_terminal_avoids_small_fibonacci_moduli {a b start k : ℕ}
    (units : ∀ i < k, orbitGcd a b (start + i) = 1) :
    (8 ≤ k → ¬ 3 ∣ orbitGcd a b (start + k)) ∧
      (10 ≤ k → ¬ 11 ∣ orbitGcd a b (start + k)) ∧
      (14 ≤ k → ¬ 29 ∣ orbitGcd a b (start + k)) ∧
      (16 ≤ k → ¬ 7 ∣ orbitGcd a b (start + k)) ∧
      (18 ≤ k → ¬ 19 ∣ orbitGcd a b (start + k)) ∧
      (20 ≤ k → ¬ 5 ∣ orbitGcd a b (start + k)) := by
  have avoids {m t : ℕ} (hm : 1 < m) (ht : 0 < t) (left : (Nat.fib (t + 1) : ZMod m) = 1)
      (right : (Nat.fib (t + 2) : ZMod m) = 1) (long : t ≤ k) : ¬ m ∣ orbitGcd a b (start + k) :=
    congruent_block_terminal_avoids_fibonacci_modulus hm ht long left right (fun i hi ↦ by rw [units i hi])
  exact ⟨avoids (by decide) (by decide) (by decide) (by decide),
    avoids (by decide) (by decide) (by decide) (by decide),
    avoids (by decide) (by decide) (by decide) (by decide),
    avoids (by decide) (by decide) (by decide) (by decide),
    avoids (by decide) (by decide) (by decide) (by decide),
    avoids (by decide) (by decide) (by decide) (by decide)⟩

private theorem nonzero_mod_three_hits : ∀ u v : ZMod 3,
    (u, v) ≠ (0, 0) → ∃ k : Fin 8, (fibStepMod 3)^[k.val] (u, v) = (1, 1) := by
  decide

private theorem first_hit_from_one_mod_three : ∀ v : ZMod 3, ∃ i : Fin 8,
    (i.val = 0 ∨ i.val = 2 ∨ i.val = 7) ∧ (fibStepMod 3)^[i.val] (1, v) = (1, 1) ∧
    ∀ j : Fin 8, j.val < i.val → (fibStepMod 3)^[j.val] (1, v) ≠ (1, 1) := by
  decide

/-- Between two gcds divisible by three, a block of gcds congruent to one
modulo three has length zero, two, or seven. -/
theorem congruent_block_length_between_multiples_three {a b start k : ℕ}
    (before : 3 ∣ orbitGcd a b start) (after : 3 ∣ orbitGcd a b (start + 1 + k))
    (steps : ∀ j < k, orbitGcd a b (start + 1 + j) ≡ 1 [MOD 3]) : k = 0 ∨ k = 2 ∨ k = 7 := by
  have startDiv : 3 ∣ (st a b (start + 1)).1 := before.trans (Nat.gcd_dvd_right _ _)
  have lastLeft : 3 ∣ (st a b (start + 1 + k)).1 := after.trans (Nat.gcd_dvd_left _ _)
  have lastRight : 3 ∣ (st a b (start + 1 + k)).2 := after.trans (Nat.gcd_dvd_right _ _)
  have shifted_one (n : ℕ) (d : 3 ∣ n) : ((↑(n + 1) : ZMod 3)) = 1 := by
    rw [Nat.cast_add, (nat_residue_zero_iff_dvd n 3).mpr d, zero_add, Nat.cast_one]
  let v : ZMod 3 := ↑((st a b (start + 1)).2 + 1)
  have initial : shiftedStateMod 3 a b (start + 1) = (1, v) := Prod.ext (shifted_one _ startDiv) rfl
  have terminal : shiftedStateMod 3 a b (start + 1 + k) = (1, 1) :=
    Prod.ext (shifted_one _ lastLeft) (shifted_one _ lastRight)
  obtain ⟨i, possibilities, hit, beforeHit⟩ := first_hit_from_one_mod_three v
  have upper : k ≤ i.val := by
    by_contra! long
    have eval := congruent_block_shiftedStateMod 3 (fun j hj ↦ steps j (hj.trans long))
    rw [initial, hit] at eval
    exact congruent_avoids_one_pair (by decide : 1 < 3) (steps i long) eval
  have lower : i.val ≤ k := by
    by_contra! short
    have eval := congruent_block_shiftedStateMod 3 steps
    rw [initial, terminal] at eval
    exact beforeHit ⟨k, short.trans i.isLt⟩ short eval.symm
  rwa [le_antisymm lower upper] at possibilities

/-- Between two gcds divisible by three, a block made entirely of unit steps has
length zero, two, or seven. -/
theorem unit_block_length_between_multiples_three {a b start k : ℕ}
    (before : 3 ∣ orbitGcd a b start) (after : 3 ∣ orbitGcd a b (start + 1 + k))
    (units : ∀ j < k, orbitGcd a b (start + 1 + j) = 1) : k = 0 ∨ k = 2 ∨ k = 7 :=
  congruent_block_length_between_multiples_three before after (fun j hj ↦ by rw [units j hj])

private theorem off_line_mod_five_hits : ∀ u v : ZMod 5,
    v ≠ 3 * u → ∃ k : Fin 20, (fibStepMod 5)^[k.val] (u, v) = (1, 1) := by
  decide

/-- Eight gcds congruent to one modulo three require both shifted terms to be zero modulo three. -/
theorem congruent_block_mod_three {a b start : ℕ}
    (steps : ∀ i < 8, orbitGcd a b (start + i) ≡ 1 [MOD 3]) :
    ((↑((st a b start).1 + 1) : ZMod 3)) = 0 ∧
      ((↑((st a b start).2 + 1) : ZMod 3)) = 0 := by
  have eq : shiftedStateMod 3 a b start = (0, 0) := by
    by_contra off
    obtain ⟨k, hit⟩ := nonzero_mod_three_hits _ _ off
    have eval := congruent_block_shiftedStateMod 3 (fun i hi ↦ steps i (hi.trans k.isLt))
    exact congruent_avoids_one_pair (by decide : 1 < 3) (steps k k.isLt) (eval.trans hit)
  exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩

/-- Eight consecutive unit gcds require both shifted terms to be zero modulo three. -/
theorem unit_block_mod_three {a b start : ℕ} (units : ∀ i < 8, orbitGcd a b (start + i) = 1) :
    ((↑((st a b start).1 + 1) : ZMod 3)) = 0 ∧
      ((↑((st a b start).2 + 1) : ZMod 3)) = 0 :=
  congruent_block_mod_three (fun i hi ↦ by rw [units i hi])

/-- A unit block of length at least eight consists entirely of pairs with
both entries two modulo three, including its endpoint. -/
theorem long_unit_block_all_pairs_two_mod_three {a b start k : ℕ} (long : 8 ≤ k)
    (units : ∀ i < k, orbitGcd a b (start + i) = 1) (i : ℕ) (inside : i ≤ k) :
    (st a b (start + i)).1 % 3 = 2 ∧ (st a b (start + i)).2 % 3 = 2 := by
  obtain ⟨left, right⟩ := unit_block_mod_three (fun j hj ↦ units j (hj.trans_le long))
  have begin : shiftedStateMod 3 a b start = (0, 0) := Prod.ext left right
  have fixed (j : ℕ) : (fibStepMod 3)^[j] (0, 0) = (0, 0) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih]; simp [fibStepMod]
  have eval := unit_block_shiftedStateMod 3 (fun j hj ↦ units j (hj.trans_le inside))
  rw [begin, fixed] at eval
  have unshift (x : ℕ) (zero : ((x + 1 : ℕ) : ZMod 3) = 0) : x % 3 = 2 := by
    have h := (ZMod.natCast_eq_natCast_iff' (x + 1) 0 3).mp (by simpa only [Nat.cast_zero] using zero)
    omega
  exact ⟨unshift _ (congrArg Prod.fst eval), unshift _ (congrArg Prod.snd eval)⟩

private def equalSuccessorHit (a : ZMod 3) : ℕ := if a = 0 then 2 else if a = 1 then 3 else 5

private theorem equal_successor_hit_table : ∀ a : ZMod 3,
    (fibStepMod 3)^[equalSuccessorHit a] (a + 1, a) = (1, 1) := by decide

/-- The pair after an equal odd pair is `(a,a+2)`. The modulo-three
orbit of that pair limits the length of the following unit block. -/
theorem unit_block_from_equal_successor_bound {a n : ℕ} (units : ∀ i < n, orbitGcd a (a + 2) i = 1) :
    n ≤ 5 ∧ (a % 3 = 0 → n ≤ 2) ∧ (a % 3 = 1 → n ≤ 3) := by
  let u := (a : ZMod 3)
  have initial : shiftedStateMod 3 a (a + 2) 0 = (u + 1, u) := by
    change ((↑(a + 1) : ZMod 3), (↑(a + 3) : ZMod 3)) = (u + 1, u)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, show ((3 : ℕ) : ZMod 3) = 0 by decide, add_zero]
  have bound : n ≤ equalSuccessorHit u := by
    by_contra! long
    have eval := unit_block_shiftedStateMod 3 (a := a) (b := a + 2) (start := 0)
      (k := equalSuccessorHit u) (fun i inside ↦ by simpa only [zero_add] using units i (inside.trans long))
    rw [initial, equal_successor_hit_table, zero_add] at eval
    exact unit_avoids_one_pair (by decide : 1 < 3) (units (equalSuccessorHit u) long) eval
  refine ⟨bound.trans ?_, ?_, ?_⟩
  · unfold equalSuccessorHit
    split_ifs <;> decide
  · intro h
    have zero : u = 0 := (nat_residue_zero_iff_dvd a 3).mpr (Nat.dvd_of_mod_eq_zero h)
    simpa [equalSuccessorHit, zero] using bound
  · intro h
    have one : u = 1 := (ZMod.natCast_eq_natCast_iff' a 1 3).mpr h
    simpa [equalSuccessorHit, one] using bound

private def ratioThreeSuccessorHit (ascending : Bool) (a : ZMod 3) : ℕ :=
  if a = 0 then 7 else if ascending then (if a = 1 then 2 else 0) else (if a = 1 then 6 else 1)

private theorem ratio_three_successor_hit_table : ∀ (ascending : Bool) (a : ZMod 3),
    (fibStepMod 3)^[ratioThreeSuccessorHit ascending a] ((if ascending then 1 else a + 1), a + 2) =
      (1, 1) := by decide

/-- A unit block immediately after a `3:1` or `1:3` pair has length at
most seven, with smaller bounds for some residues of the smaller term. -/
theorem unit_block_from_ratio_three_successor_bound {a n : ℕ} (ascending : Bool)
    (units : ∀ i < n, orbitGcd (if ascending then 3 * a else a) (a + 4) i = 1) :
    n ≤ (if a % 3 = 0 then 7 else if ascending then (if a % 3 = 1 then 2 else 0)
      else (if a % 3 = 1 then 6 else 1)) := by
  let u := (a : ZMod 3)
  let x := if ascending then 3 * a else a
  have zeroThree : (3 : ZMod 3) = 0 := by decide
  have twoFive : (5 : ZMod 3) = 2 := by decide
  have initial : shiftedStateMod 3 x (a + 4) 0 = ((if ascending then 1 else u + 1), u + 2) := by
    cases ascending with
    | false =>
      change ((↑(a + 1) : ZMod 3), (↑(a + 5) : ZMod 3)) = (u + 1, u + 2)
      simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, twoFive, u]
    | true =>
      change ((↑(3 * a + 1) : ZMod 3), (↑(a + 5) : ZMod 3)) = (1, u + 2)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, zeroThree,
        zero_mul, zero_add, twoFive, u]
  have bound : n ≤ ratioThreeSuccessorHit ascending u := by
    by_contra! long
    have eval := unit_block_shiftedStateMod 3 (a := x) (b := a + 4) (start := 0)
      (k := ratioThreeSuccessorHit ascending u) (fun i inside ↦ by simpa only [zero_add] using units i (inside.trans long))
    rw [initial, ratio_three_successor_hit_table, zero_add] at eval
    exact unit_avoids_one_pair (by decide : 1 < 3) (units (ratioThreeSuccessorHit ascending u) long) eval
  have zero : u = 0 ↔ a % 3 = 0 := by
    simpa only [u, Nat.cast_zero, Nat.zero_mod] using ZMod.natCast_eq_natCast_iff' a 0 3
  have one : u = 1 ↔ a % 3 = 1 := by
    simpa only [u, Nat.cast_one, show 1 % 3 = 1 by decide] using ZMod.natCast_eq_natCast_iff' a 1 3
  simpa only [ratioThreeSuccessorHit, zero, one] using bound

/-- Twenty consecutive unit gcds require the shifted terms to lie on `v = 3u` modulo five. -/
theorem unit_block_mod_five {a b start : ℕ} (units : ∀ i < 20, orbitGcd a b (start + i) = 1) :
    ((↑((st a b start).2 + 1) : ZMod 5)) = 3 * ((↑((st a b start).1 + 1) : ZMod 5)) := by
  by_contra off
  obtain ⟨k, hit⟩ := off_line_mod_five_hits _ _ off
  have eval := unit_block_shiftedStateMod 5 (fun i hi ↦ units i (hi.trans k.isLt))
  exact unit_avoids_one_pair (by decide : 1 < 5) (units k k.isLt) (eval.trans hit)

/-- The shifted norm of an odd pair starting a block of twenty unit gcds is a multiple of 180. -/
theorem norm_dvd_of_long_unit_block {a b start : ℕ} (ha : Odd a) (hb : Odd b)
    (units : ∀ i < 20, orbitGcd a b (start + i) = 1) : 180 ∣ shiftedPairNorm a b start := by
  let u : ℤ := ((st a b start).1 : ℤ) + 1
  let v : ℤ := ((st a b start).2 : ℤ) + 1
  let q := u ^ 2 + u * v - v ^ 2
  change 180 ∣ q
  obtain ⟨u0, v0⟩ := unit_block_mod_three (fun i hi ↦ units i (by omega))
  have uDiv3 : 3 ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp (by simpa [u] using u0)
  have vDiv3 : 3 ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v 3).mp (by simpa [v] using v0)
  obtain ⟨_, uOdd⟩ := (odd_states ha hb start).1
  obtain ⟨_, vOdd⟩ := (odd_states ha hb start).2
  obtain ⟨s, hs⟩ : 6 ∣ u := by
    obtain ⟨_, divisible⟩ := uDiv3
    dsimp [u] at divisible ⊢
    omega
  obtain ⟨t, ht⟩ : 6 ∣ v := by
    obtain ⟨_, divisible⟩ := vDiv3
    dsimp [v] at divisible ⊢
    omega
  have qDiv36 : 36 ∣ q := ⟨s ^ 2 + s * t - t ^ 2, by dsimp [q]; rw [hs, ht]; ring⟩
  have line : (v : ZMod 5) = 3 * (u : ZMod 5) := by
    simpa [u, v] using unit_block_mod_five units
  have qDiv5 : 5 ∣ q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd q 5).mp
    dsimp [q]
    push_cast
    rw [line]
    calc
      _ = (-5 : ZMod 5) * (u : ZMod 5) ^ 2 := by ring
      _ = 0 := by rw [show (-5 : ZMod 5) = 0 by decide, zero_mul]
  obtain ⟨r, hr⟩ := qDiv36
  obtain ⟨s, hs⟩ := qDiv5
  exact ⟨s - 7 * r, by omega⟩

private theorem crossing_residues : ∀ g x y z : ZMod 3,
    (g = 0 → x = 0) → (g = 0 → y = 0) → g * z = x + y + g ^ 2 →
    ¬ ((x = 2 ∧ y = 2) ↔ (y = 2 ∧ z = 2)) →
    g = 2 ∧ ((x = 1 ∧ y = 2 ∧ z = 2) ∨ (x = 2 ∧ y = 2 ∧ z = 1)) := by
  decide

/-- Entering or leaving the pair of residues `(2,2)` modulo three requires gcd congruent
to two. The triples distinguish entry from exit. -/
theorem mod_three_crossing (x y : ℕ) :
    let g := x.gcd y
    let z := g + (x + y) / g
    ¬ ((x % 3 = 2 ∧ y % 3 = 2) ↔ (y % 3 = 2 ∧ z % 3 = 2)) →
    g % 3 = 2 ∧ ((x % 3 = 1 ∧ y % 3 = 2 ∧ z % 3 = 2) ∨
      (x % 3 = 2 ∧ y % 3 = 2 ∧ z % 3 = 1)) := by
  dsimp only
  intro crosses
  let g := x.gcd y
  let z := g + (x + y) / g
  have zero_of_dvd {n : ℕ} (d : g ∣ n) (zero : (g : ZMod 3) = 0) : (n : ZMod 3) = 0 := by
    apply (nat_residue_zero_iff_dvd n 3).mpr
    exact ((nat_residue_zero_iff_dvd g 3).mp zero).trans d
  have step : g * z = x + y + g ^ 2 := by
    dsimp only [z]
    rw [Nat.mul_add, Nat.mul_comm g ((x + y) / g),
      Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))]
    ring
  have castStep := congrArg (fun n : ℕ ↦ (n : ZMod 3)) step
  push_cast at castStep
  have one (n : ℕ) : (n : ZMod 3) = 1 ↔ n % 3 = 1 := by
    simpa using ZMod.natCast_eq_natCast_iff' n 1 3
  have two (n : ℕ) : (n : ZMod 3) = 2 ↔ n % 3 = 2 := by
    simpa using ZMod.natCast_eq_natCast_iff' n 2 3
  have residueCrosses : ¬ (((x : ZMod 3) = 2 ∧ (y : ZMod 3) = 2) ↔
      ((y : ZMod 3) = 2 ∧ (z : ZMod 3) = 2)) := by simpa only [two] using crosses
  have result := crossing_residues g x y z (zero_of_dvd (Nat.gcd_dvd_left x y))
    (zero_of_dvd (Nat.gcd_dvd_right x y)) castStep residueCrosses
  simpa only [one, two] using result

private def fibNormMod {m : ℕ} (s : ZMod m × ZMod m) : ZMod m :=
  s.1 ^ 2 + s.1 * s.2 - s.2 ^ 2

private theorem fibStepMod_norm_iterate {m : ℕ} (n : ℕ) (s : ZMod m × ZMod m) :
    fibNormMod ((fibStepMod m)^[n] s) = (-1 : ZMod m)^n * fibNormMod s := by
  have step (t : ZMod m × ZMod m) : fibNormMod (fibStepMod m t) = -fibNormMod t := by
    simp only [fibNormMod, fibStepMod]
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', step, ih, pow_succ]
    ring

private theorem shared_block_residue {m a b start k : ℕ}
    (firstDiv : m ∣ (st a b start).1) (ending : m ∣ orbitGcd a b (start + k))
    (steps : ∀ j < k, orbitGcd a b (start + j) ≡ 1 [MOD m]) :
    (fibStepMod m)^[k] (1, ((st a b start).2 : ZMod m) + 1) = (1, 1) := by
  have shiftedOne (n : ℕ) (h : m ∣ n) : ((↑(n + 1) : ZMod m)) = 1 := by
    rw [Nat.cast_add, (nat_residue_zero_iff_dvd n m).mpr h, zero_add, Nat.cast_one]
  have source : shiftedStateMod m a b start = (1, ((st a b start).2 : ZMod m) + 1) :=
    Prod.ext (shiftedOne _ firstDiv) (by simp [shiftedStateMod])
  have target : shiftedStateMod m a b (start + k) = (1, 1) :=
    Prod.ext (shiftedOne _ (ending.trans (Nat.gcd_dvd_left _ _)))
      (shiftedOne _ (ending.trans (Nat.gcd_dvd_right _ _)))
  rw [← source, ← congruent_block_shiftedStateMod m steps, target]

private theorem no_short_fib_return {m a b start k t : ℕ} (hm : 1 < m)
    (ending : m ∣ orbitGcd a b (start + k))
    (steps : ∀ j < k, orbitGcd a b (start + j) ≡ 1 [MOD m])
    (positive : 0 < t) (short : t ≤ k) :
    (fibStepMod m)^[t] (1, 1) ≠ (1, 1) := by
  intro returns
  rw [fibStepMod_from_one_pair] at returns
  exact congruent_block_terminal_avoids_fibonacci_modulus hm positive short
    (congrArg Prod.fst returns) (congrArg Prod.snd returns) steps ending

/-- A positive even block of gcds congruent to one has length two if its initial left
term and terminal gcd are multiples of `m`. -/
theorem even_congruent_block_with_shared_divisor {m a b start k : ℕ} (hm : 1 < m)
    (firstDiv : m ∣ (st a b start).1) (ending : m ∣ orbitGcd a b (start + k))
    (positive : 0 < k) (evenLength : Even k)
    (steps : ∀ j < k, orbitGcd a b (start + j) ≡ 1 [MOD m]) : k = 2 := by
  let z := (st a b start).2
  have terminal := shared_block_residue firstDiv ending steps
  have norm := fibStepMod_norm_iterate k (1, (z : ZMod m) + 1)
  change (fibStepMod m)^[k] (1, (z : ZMod m) + 1) = (1, 1) at terminal
  rw [terminal, evenLength.neg_one_pow, one_mul] at norm
  have zeroProduct : (z : ZMod m) * ((z : ZMod m) + 1) = 0 := by
    simp only [fibNormMod] at norm
    linear_combination norm
  have dividesProduct : m ∣ z * (z + 1) := (nat_residue_zero_iff_dvd _ _).mp (by
    push_cast
    exact zeroProduct)
  have survives : m.Coprime z := by
    let d := m.gcd z
    have dividesFirstGcd : d ∣ orbitGcd a b start :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left m z).trans firstDiv) (Nat.gcd_dvd_right m z)
    have congruence : orbitGcd a b start ≡ 1 [MOD d] := by
      simpa only [Nat.add_zero] using (steps 0 positive).of_dvd (Nat.gcd_dvd_left m z)
    exact Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp
      (congruence.symm.trans (Nat.modEq_zero_iff_dvd.mpr dividesFirstGcd)))
  have dividesShifted := survives.dvd_of_dvd_mul_left dividesProduct
  have shiftedZero : (z : ZMod m) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using (nat_residue_zero_iff_dvd _ _).mpr dividesShifted
  rw [shiftedZero] at terminal
  have two : (fibStepMod m)^[2] ((1, 0) : ZMod m × ZMod m) = (1, 1) := by
    simp [fibStepMod, Function.iterate_succ_apply']
  have lower : 2 ≤ k := by obtain ⟨_, eq⟩ := evenLength; omega
  rw [show k = k - 2 + 2 by omega, Function.iterate_add_apply, two] at terminal
  by_contra unequal
  exact no_short_fib_return hm ending steps (t := k - 2) (by omega) (by omega) terminal

theorem even_unit_block_with_shared_divisor {m a b i k : ℕ} (hm : 1 < m)
    (before : m ∣ orbitGcd a b i) (ending : m ∣ orbitGcd a b (i + 1 + k))
    (positive : 0 < k) (evenLength : Even k)
    (units : ∀ j < k, orbitGcd a b (i + 1 + j) = 1) : k = 2 :=
  even_congruent_block_with_shared_divisor hm (before.trans (Nat.gcd_dvd_right _ _)) ending positive evenLength
    (fun j hj ↦ by rw [units j hj])

/-- Gcds separated by a positive even unit block of length at least four are coprime. -/
theorem even_unit_block_coprime {a b i k : ℕ} (long : 4 ≤ k) (evenLength : Even k)
    (positiveGcd : 0 < orbitGcd a b i)
    (units : ∀ j < k, orbitGcd a b (i + 1 + j) = 1) :
    (orbitGcd a b i).Coprime (orbitGcd a b (i + 1 + k)) := by
  unfold Nat.Coprime
  by_contra unequal
  have hm : 1 < (orbitGcd a b i).gcd (orbitGcd a b (i + 1 + k)) :=
    lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ positiveGcd) (Ne.symm unequal)
  have exactLength := even_unit_block_with_shared_divisor hm (Nat.gcd_dvd_left _ _)
    (Nat.gcd_dvd_right _ _) (by omega) evenLength units
  omega

/-- Positive return times of the Fibonacci seed `(1,1)` modulo `m`. -/
def fibonacciPairPeriods (m : ℕ) : Set ℕ :=
  {t | 0 < t ∧ (Nat.fib (t + 1) : ZMod m) = 1 ∧ (Nat.fib (t + 2) : ZMod m) = 1}

private theorem fib_period_iff {m t : ℕ} :
    t ∈ fibonacciPairPeriods m ↔ 0 < t ∧ (fibStepMod m)^[t] (1, 1) = (1, 1) := by
  simp only [fibonacciPairPeriods, Set.mem_ofPred_eq, fibStepMod_from_one_pair, Prod.mk.injEq]

private theorem fibStepMod_iterate_neg {m : ℕ} (t : ℕ) (s : ZMod m × ZMod m) :
    (fibStepMod m)^[t] (-s) = -(fibStepMod m)^[t] s := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    refine Prod.ext rfl ?_
    simp [fibStepMod, add_comm]

private theorem least_fib_period_of_negative {m d : ℕ} (positive : 0 < d)
    (negative : (fibStepMod m)^[d] (1, 1) = -((1, 1) : ZMod m × ZMod m))
    (noShort : ∀ t, 0 < t → t ≤ d → (fibStepMod m)^[t] (1, 1) ≠ (1, 1)) :
    IsLeast (fibonacciPairPeriods m) (2 * d) := by
  let seed : ZMod m × ZMod m := (1, 1)
  change (fibStepMod m)^[d] seed = -seed at negative
  constructor
  · apply fib_period_iff.mpr
    refine ⟨by omega, ?_⟩
    change (fibStepMod m)^[2 * d] seed = seed
    rw [show 2 * d = d + d by omega, Function.iterate_add_apply, negative,
      fibStepMod_iterate_neg, negative, neg_neg]
  · intro j period
    obtain ⟨jpos, returns⟩ := fib_period_iff.mp period
    change (fibStepMod m)^[j] seed = seed at returns
    by_contra! tooShort
    have large : d < j := by
      by_contra! small
      exact noShort j jpos small returns
    let e := j - d
    have e_lt : e < d := by dsimp [e]; omega
    have atNegative : (fibStepMod m)^[e] seed = -seed := by
      rw [show j = e + d by dsimp [e]; omega, Function.iterate_add_apply, negative,
        fibStepMod_iterate_neg] at returns
      exact neg_eq_iff_eq_neg.mp returns
    have returnsEarlier : (fibStepMod m)^[d - e] seed = seed := by
      have atD := negative
      rw [show d = (d - e) + e by omega, Function.iterate_add_apply, atNegative,
        fibStepMod_iterate_neg] at atD
      exact neg_injective atD
    exact noShort (d - e) (by omega) (by omega) returnsEarlier

/-- Across an odd block of gcds congruent to one, an odd prime dividing the initial
left term and terminal gcd has Fibonacci period `k + 1` or `2 * (k - 3)`. -/
theorem odd_congruent_block_shared_prime_fib_period {q a b start k : ℕ} (prime : q.Prime) (oddPrime : 2 < q)
    (firstDiv : q ∣ (st a b start).1) (ending : q ∣ orbitGcd a b (start + k))
    (oddLength : Odd k) (steps : ∀ j < k, orbitGcd a b (start + j) ≡ 1 [MOD q]) :
    IsLeast (fibonacciPairPeriods q) (k + 1) ∨
      (3 < k ∧ IsLeast (fibonacciPairPeriods q) (2 * (k - 3))) := by
  let _ : Fact q.Prime := ⟨prime⟩
  let seed : ZMod q × ZMod q := (1, 1)
  let z : ZMod q := (st a b start).2
  have terminal := shared_block_residue firstDiv ending steps
  change (fibStepMod q)^[k] (1, z + 1) = seed at terminal
  have norm := fibStepMod_norm_iterate k (1, z + 1)
  rw [terminal, oddLength.neg_one_pow, neg_one_mul] at norm
  have zeroProduct : (z - 1) * (z + 2) = 0 := by
    simp only [seed, fibNormMod] at norm
    linear_combination -norm
  rcases mul_eq_zero.mp zeroProduct with residue | residue
  · have eq : z = 1 := sub_eq_zero.mp residue
    rw [eq] at terminal
    left
    constructor
    · apply fib_period_iff.mpr
      refine ⟨by omega, ?_⟩
      change (fibStepMod q)^[k + 1] seed = seed
      rw [Function.iterate_add_apply]
      exact terminal
    · intro t period
      obtain ⟨tpos, returns⟩ := fib_period_iff.mp period
      by_contra! short
      exact no_short_fib_return (by omega) ending steps tpos (by omega) returns
  · have startShape : z + 1 = -1 := by linear_combination residue
    rw [startShape] at terminal
    have threeSteps : (fibStepMod q)^[3] ((1, -1) : ZMod q × ZMod q) = -seed := by
      simp [seed, fibStepMod, Function.iterate_succ_apply']
    have twoNonzero : (2 : ZMod q) ≠ 0 := by
      intro zero
      have divides : q ∣ 2 := (nat_residue_zero_iff_dvd 2 q).mp (by exact_mod_cast zero)
      exact (not_le_of_gt oddPrime) (Nat.le_of_dvd (by decide) divides)
    have long : 3 < k := by
      by_contra! short
      obtain ⟨_, length⟩ := oddLength
      have options : k = 1 ∨ k = 3 := by omega
      rcases options with one | three
      · rw [one] at terminal
        have second := congrArg Prod.snd terminal
        change (1 : ZMod q) + -1 = 1 at second
        simp at second
      · rw [three, threeSteps] at terminal
        have first := congrArg Prod.fst terminal
        change -(1 : ZMod q) = 1 at first
        exact twoNonzero (by linear_combination -first)
    have hit : (fibStepMod q)^[k - 3] (-seed) = seed := by
      rw [show k = (k - 3) + 3 by omega, Function.iterate_add_apply, threeSteps] at terminal
      exact terminal
    rw [fibStepMod_iterate_neg] at hit
    exact Or.inr ⟨long, least_fib_period_of_negative (by omega) (neg_eq_iff_eq_neg.mp hit)
      (fun t ht short ↦ no_short_fib_return (by omega) ending steps ht (by omega))⟩

theorem odd_unit_block_shared_prime_fib_period {q a b i k : ℕ} (prime : q.Prime) (oddPrime : 2 < q)
    (before : q ∣ orbitGcd a b i) (ending : q ∣ orbitGcd a b (i + 1 + k))
    (oddLength : Odd k) (units : ∀ j < k, orbitGcd a b (i + 1 + j) = 1) :
    IsLeast (fibonacciPairPeriods q) (k + 1) ∨
      (3 < k ∧ IsLeast (fibonacciPairPeriods q) (2 * (k - 3))) :=
  odd_congruent_block_shared_prime_fib_period prime oddPrime (before.trans (Nat.gcd_dvd_right _ _))
    ending oddLength
    (fun j hj ↦ by rw [units j hj])

end A351871
