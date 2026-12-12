import Gaps.BackwardCycles

namespace A351871

open OMA.S_oeis_a351871

private def shiftedState (a b i : ℕ) : ℤ × ℤ :=
  ((↑(st a b i).1 : ℤ) + 1, (↑(st a b i).2 : ℤ) + 1)

private def undoFibonacci (s : ℤ × ℤ) : ℤ × ℤ := (s.2 - s.1, s.1)

private theorem undo_unit_step {a b i : ℕ} (h : orbitGcd a b i = 1) :
    undoFibonacci (shiftedState a b (i + 1)) = shiftedState a b i := by
  refine Prod.ext ?_ rfl
  have unit : (st a b i).1.gcd (st a b i).2 = 1 := h
  simp only [shiftedState, undoFibonacci, st, unit, Nat.div_one, Nat.cast_add, Nat.cast_one]
  ring

private theorem undo_unit_block {a b start length : ℕ}
    (units : ∀ i < length, orbitGcd a b (start + i) = 1) :
    shiftedState a b start = undoFibonacci^[length] (shiftedState a b (start + length)) := by
  induction length with
  | zero => rfl
  | succ length prev =>
    have last := undo_unit_step (units length (Nat.lt_succ_self _))
    calc
      _ = undoFibonacci^[length] (shiftedState a b (start + length)) :=
        prev (fun i hi ↦ units i (Nat.lt_succ_of_lt hi))
      _ = undoFibonacci^[length] (undoFibonacci (shiftedState a b (start + (length + 1)))) := by
        rw [show start + (length + 1) = start + length + 1 by omega, last]
      _ = _ := (Function.iterate_succ_apply undoFibonacci length _).symm

private theorem undo_unit_seed (k : ℕ) :
    undoFibonacci^[k] (1, 1) = (Int.fib (1 - (k : ℤ)), Int.fib (2 - (k : ℤ))) := by
  induction k with
  | zero => rfl
  | succ k prev =>
    rw [Function.iterate_succ_apply', prev]
    change (Int.fib (2 - (k : ℤ)) - Int.fib (1 - (k : ℤ)), Int.fib (1 - (k : ℤ))) =
      (Int.fib (1 - ((k + 1 : ℕ) : ℤ)), Int.fib (2 - ((k + 1 : ℕ) : ℤ)))
    have firstArg : 1 - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) := by omega
    have secondArg : 2 - ((k + 1 : ℕ) : ℤ) = 1 - (k : ℤ) := by omega
    rw [firstArg, secondArg]
    refine Prod.ext ?_ rfl
    rw [show 2 - (k : ℤ) = -(k : ℤ) + 2 by ring, show 1 - (k : ℤ) = -(k : ℤ) + 1 by ring]
    exact (Int.fib_eq_fib_add_two_sub_fib_add_one _).symm

private def pairModEq (m : ℤ) (x y : ℤ × ℤ) : Prop :=
  x.1 ≡ y.1 [ZMOD m] ∧ x.2 ≡ y.2 [ZMOD m]

private theorem undo_unit_modEq_iterate {m : ℤ} {x y : ℤ × ℤ} (h : pairModEq m x y) (k : ℕ) :
    pairModEq m (undoFibonacci^[k] x) (undoFibonacci^[k] y) := by
  induction k with
  | zero => exact h
  | succ k prev =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨prev.2.sub prev.1, prev.1⟩

/-- A block of `k` unit steps fixes both starting residues modulo its terminal gcd. -/
theorem unit_block_boundary_modEq (a b start k : ℕ)
    (units : ∀ i < k, orbitGcd a b (start + i) = 1) :
    let m : ℤ := (orbitGcd a b (start + k) : ℤ)
    ((st a b start).1 : ℤ) + 1 ≡ Int.fib (1 - (k : ℤ)) [ZMOD m] ∧
      ((st a b start).2 : ℤ) + 1 ≡ Int.fib (2 - (k : ℤ)) [ZMOD m] := by
  let m : ℤ := (orbitGcd a b (start + k) : ℤ)
  have left : m ∣ ((st a b (start + k)).1 : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have right : m ∣ ((st a b (start + k)).2 : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have terminal : pairModEq m (shiftedState a b (start + k)) (1, 1) := by
    constructor
    · change ((st a b (start + k)).1 : ℤ) + 1 ≡ 1 [ZMOD m]
      exact left.modEq_zero_int.add_right 1
    · change ((st a b (start + k)).2 : ℤ) + 1 ≡ 1 [ZMOD m]
      exact right.modEq_zero_int.add_right 1
  have bound := undo_unit_modEq_iterate terminal k
  rw [← undo_unit_block units, undo_unit_seed] at bound
  exact bound

/-- The gcds on the two sides of a unit block share only divisors of `fib (1-k) - 1`. -/
theorem gcd_across_unit_block_dvd {a b i k : ℕ}
    (units : ∀ j < k, orbitGcd a b (i + 1 + j) = 1) :
    ((orbitGcd a b i).gcd (orbitGcd a b (i + 1 + k)) : ℤ) ∣ Int.fib (1 - (k : ℤ)) - 1 := by
  let g := orbitGcd a b i
  let h := orbitGcd a b (i + 1 + k)
  let common := g.gcd h
  have firstDiv : common ∣ (st a b i).2 :=
    (Nat.gcd_dvd_left g h).trans (Nat.gcd_dvd_right _ _)
  have lastDiv : (common : ℤ) ∣ (h : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right g h)
  have residue := (unit_block_boundary_modEq a b (i + 1) k units).1
  have diff := (residue.of_dvd lastDiv).dvd
  change (common : ℤ) ∣ Int.fib (1 - (k : ℤ)) - (((st a b i).2 : ℤ) + 1) at diff
  have total := dvd_add diff (Int.natCast_dvd_natCast.mpr firstDiv)
  have cancel : (Int.fib (1 - (k : ℤ)) - (((st a b i).2 : ℤ) + 1)) +
      ((st a b i).2 : ℤ) = Int.fib (1 - (k : ℤ)) - 1 := by ring
  rwa [cancel] at total

/-- Short blocks of the listed lengths separate coprime gcds on an odd orbit. -/
theorem short_unit_block_coprime {a b i k : ℕ} (ha : Odd a) (hb : Odd b)
    (length : k = 1 ∨ (3 ≤ k ∧ k ≤ 6))
    (units : ∀ j < k, orbitGcd a b (i + 1 + j) = 1) :
    (orbitGcd a b i).Coprime (orbitGcd a b (i + 1 + k)) := by
  let g := orbitGcd a b i
  let h := orbitGcd a b (i + 1 + k)
  let common := g.gcd h
  change common = 1
  have absFour : Int.fib (1 - (k : ℤ)) - 1 ∣ 4 := by
    rcases length with rfl | ⟨lo, hi⟩
    · decide
    · interval_cases k <;> decide
  have dividesFour : common ∣ 4 := Int.natCast_dvd_natCast.mp
    ((gcd_across_unit_block_dvd units).trans absFour)
  have dividesA : common ∣ (st a b i).1 :=
    (Nat.gcd_dvd_left g h).trans (Nat.gcd_dvd_left _ _)
  obtain ⟨w, hw⟩ := dividesA
  have commonOdd := Nat.Odd.of_mul_left (show Odd (common * w) from hw ▸ (odd_states ha hb i).1)
  have upper := Nat.le_of_dvd (by decide : 0 < 4) dividesFour
  obtain ⟨_, parity⟩ := commonOdd
  have options : common = 1 ∨ common = 3 := by omega
  rcases options with one | three
  · exact one
  · rw [three] at dividesFour
    exact ((by decide : ¬ (3 : ℕ) ∣ 4) dividesFour).elim

private theorem scaled_next_term_bound {x y s : ℕ} (gBound : s ≤ x.gcd y)
    (qBound : s ≤ (x + y) / x.gcd y) :
    s * (x.gcd y + (x + y) / x.gcd y) ≤ x + y + s ^ 2 := by
  let g := x.gcd y
  let q := (x + y) / g
  have productN : q * g = x + y := Nat.div_mul_cancel (Nat.dvd_add
    (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))
  have productZ : (q : ℤ) * (g : ℤ) = (x : ℤ) + y := by exact_mod_cast productN
  have gl : (s : ℤ) ≤ g := by exact_mod_cast gBound
  have ql : (s : ℤ) ≤ q := by exact_mod_cast qBound
  have nonneg := mul_nonneg (sub_nonneg.mpr gl) (sub_nonneg.mpr ql)
  have bound : (s : ℤ) * ((g : ℤ) + q) ≤ (x : ℤ) + y + (s : ℤ) ^ 2 := by
    nlinarith only [nonneg, productZ]
  exact_mod_cast bound

/-- Positive unequal odd terms have normalized sum at least four, and at
least six unless their ratio is three. -/
theorem odd_unequal_quotient_bounds {x y : ℕ} (hx : Odd x) (hy : Odd y) (hne : x ≠ y) :
    4 ≤ (x + y) / x.gcd y ∧
      (x ≠ 3 * y → y ≠ 3 * x → 6 ≤ (x + y) / x.gcd y) := by
  let g := x.gcd y
  obtain ⟨u, ux⟩ := Nat.gcd_dvd_left x y
  obtain ⟨v, vy⟩ := Nat.gcd_dvd_right x y
  change x = g * u at ux
  change y = g * v at vy
  have uOdd := Nat.Odd.of_mul_right (show Odd (g * u) from ux ▸ hx)
  have vOdd := Nat.Odd.of_mul_right (show Odd (g * v) from vy ▸ hy)
  have different : u ≠ v := by
    intro eq
    exact hne (ux.trans ((congrArg (g * ·) eq).trans vy.symm))
  have xpos : 0 < x := by obtain ⟨_, eq⟩ := hx; omega
  have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ xpos
  have sum : x + y = g * (u + v) := by rw [Nat.mul_add, ← ux, ← vy]
  have quot : (x + y) / g = u + v := by rw [sum, Nat.mul_comm g, Nat.mul_div_cancel _ gpos]
  obtain ⟨_, up⟩ := uOdd
  obtain ⟨_, vp⟩ := vOdd
  change 4 ≤ (x + y) / g ∧ (x ≠ 3 * y → y ≠ 3 * x → 6 ≤ (x + y) / g)
  rw [quot]
  refine ⟨by omega, ?_⟩
  intro left right
  by_contra! h
  have cases : (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 3) := by omega
  rcases cases with ⟨ueq, veq⟩ | ⟨ueq, veq⟩
  · rw [ueq] at ux
    rw [veq] at vy
    exact left (by rw [ux, vy]; ring)
  · rw [ueq] at ux
    rw [veq] at vy
    exact right (by rw [ux, vy]; ring)

theorem odd_step_quarter_bound {x y : ℕ} (hx : Odd x) (hy : Odd y) (hne : x ≠ y)
    (hg : 4 ≤ x.gcd y) : 4 * (x.gcd y + (x + y) / x.gcd y) ≤ x + y + 16 :=
  scaled_next_term_bound hg (odd_unequal_quotient_bounds hx hy hne).1

theorem odd_step_fifth_bound {x y : ℕ} (hx : Odd x) (hy : Odd y) (hne : x ≠ y)
    (left : x ≠ 3 * y) (right : y ≠ 3 * x) (hg : 5 ≤ x.gcd y) :
    5 * (x.gcd y + (x + y) / x.gcd y) ≤ x + y + 25 :=
  scaled_next_term_bound hg ((by omega : 5 ≤ 6).trans
    ((odd_unequal_quotient_bounds hx hy hne).2 left right))

private def pairNorm (s : ℤ × ℤ) : ℤ := s.1 ^ 2 + s.1 * s.2 - s.2 ^ 2

def shiftedPairNorm (a b i : ℕ) : ℤ := pairNorm (shiftedState a b i)

private theorem undo_changes_norm (s : ℤ × ℤ) : pairNorm (undoFibonacci s) = -pairNorm s := by
  rcases s with ⟨x, y⟩
  simp only [pairNorm, undoFibonacci]
  ring

theorem shifted_norm_abs_unit {a b i : ℕ} (h : orbitGcd a b i = 1) :
    |shiftedPairNorm a b (i + 1)| = |shiftedPairNorm a b i| := by
  have flip : shiftedPairNorm a b i = -shiftedPairNorm a b (i + 1) := by
    unfold shiftedPairNorm
    rw [← undo_unit_step h, undo_changes_norm]
  rw [flip, abs_neg]

private theorem undo_iterate_norm (s : ℤ × ℤ) (k : ℕ) :
    pairNorm (undoFibonacci^[k] s) = (-1 : ℤ) ^ k * pairNorm s := by
  induction k with
  | zero => simp
  | succ k prev =>
    rw [Function.iterate_succ_apply', undo_changes_norm, prev, pow_succ]
    ring

/-- The terminal gcd of a unit block divides its initial shifted norm minus `(-1)^k`. -/
theorem unit_block_terminal_gcd_dvd_norm {a b start k : ℕ}
    (units : ∀ i < k, orbitGcd a b (start + i) = 1) :
    (orbitGcd a b (start + k) : ℤ) ∣ pairNorm (shiftedState a b start) - (-1 : ℤ) ^ k := by
  let d : ℤ := orbitGcd a b (start + k)
  have left : d ∣ ((st a b (start + k)).1 : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have right : d ∣ ((st a b (start + k)).2 : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have leftMod : ((shiftedState a b (start + k)).1) ≡ 1 [ZMOD d] :=
    left.modEq_zero_int.add_right 1
  have rightMod : ((shiftedState a b (start + k)).2) ≡ 1 [ZMOD d] :=
    right.modEq_zero_int.add_right 1
  have terminal : pairNorm (shiftedState a b (start + k)) ≡ 1 [ZMOD d] := by
    have combine := ((leftMod.mul leftMod).add (leftMod.mul rightMod)).sub (rightMod.mul rightMod)
    simpa [pairNorm, pow_two] using combine
  have changeNorm : pairNorm (shiftedState a b start) =
      (-1 : ℤ) ^ k * pairNorm (shiftedState a b (start + k)) := by
    rw [undo_unit_block units, undo_iterate_norm]
  have initial : pairNorm (shiftedState a b start) ≡ (-1 : ℤ) ^ k [ZMOD d] := by
    rw [changeNorm]
    simpa only [mul_one] using terminal.mul_left ((-1 : ℤ) ^ k)
  exact initial.symm.dvd

/-- The prime factors of the terminal gcd divide one of the two shifted norm offsets. -/
theorem unit_block_terminal_gcd_dvd_norm_square_sub_one {a b start k : ℕ}
    (units : ∀ i < k, orbitGcd a b (start + i) = 1) :
    let u : ℤ := (st a b start).1 + 1
    let v : ℤ := (st a b start).2 + 1
    (orbitGcd a b (start + k) : ℤ) ∣ (u ^ 2 + u * v - v ^ 2) ^ 2 - 1 := by
  let q := pairNorm (shiftedState a b start)
  let sign : ℤ := (-1 : ℤ) ^ k
  have hSign : sign ^ 2 = 1 := by
    dsimp [sign]
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  have factor : (q - sign) * (q + sign) = q ^ 2 - 1 := by nlinarith only [hSign]
  change (orbitGcd a b (start + k) : ℤ) ∣ q ^ 2 - 1
  rw [← factor]
  exact dvd_mul_of_dvd_left (unit_block_terminal_gcd_dvd_norm units) _

/-- The inverse Fibonacci transition on residues. -/
def undoResidue (p : ℕ) (s : ZMod p × ZMod p) : ZMod p × ZMod p := (s.2 - s.1, s.1)

private def reducePair (p : ℕ) (s : ℤ × ℤ) : ZMod p × ZMod p := (s.1, s.2)

private theorem reduce_undo_iterate (p k : ℕ) (s : ℤ × ℤ) :
    reducePair p (undoFibonacci^[k] s) = (undoResidue p)^[k] (reducePair p s) := by
  induction k with
  | zero => rfl
  | succ k prev =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← prev]
    simp [reducePair, undoFibonacci, undoResidue]

theorem undo_residue_seed (p k : ℕ) :
    (undoResidue p)^[k] (1, 1) = ((Int.fib (1 - (k : ℤ)) : ZMod p),
      (Int.fib (2 - (k : ℤ)) : ZMod p)) := by
  have seed := congrArg (reducePair p) (undo_unit_seed k)
  rw [reduce_undo_iterate] at seed
  simpa [reducePair] using seed

private def forwardFibonacci (s : ℤ × ℤ) : ℤ × ℤ := (s.2, s.1 + s.2)

private theorem forward_undo_fibonacci : Function.LeftInverse forwardFibonacci undoFibonacci := by
  intro s
  exact Prod.ext rfl (by dsimp only [forwardFibonacci, undoFibonacci]; ring)

private theorem positive_fibonacci_bounds (s : ℤ × ℤ) (left : 0 < s.1) (right : 0 < s.2) (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ≤ (forwardFibonacci^[n] s).1 ∧
      (Nat.fib (n + 2) : ℤ) ≤ (forwardFibonacci^[n] s).2 := by
  induction n with
  | zero =>
    norm_num [Nat.fib]
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.2, ?_⟩
    change (Nat.fib (n + 3) : ℤ) ≤ (forwardFibonacci^[n] s).1 + (forwardFibonacci^[n] s).2
    rw [Nat.fib_add_two (n := n + 1), Nat.cast_add]
    exact add_le_add ih.1 ih.2

private theorem undo_positive_sum_bound {u v n : ℕ}
    (left : 0 < (undoFibonacci^[n] ((u : ℤ), (v : ℤ))).1)
    (right : 0 < (undoFibonacci^[n] ((u : ℤ), (v : ℤ))).2) : Nat.fib (n + 3) ≤ u + v := by
  have forward := positive_fibonacci_bounds _ left right n
  rw [forward_undo_fibonacci.iterate n ((u : ℤ), (v : ℤ))] at forward
  rw [Nat.fib_add_two (n := n + 1)]
  apply Int.ofNat_le.mp
  push_cast
  exact add_le_add forward.1 forward.2

private theorem inverse_offset_abs (n : ℕ) :
    |(undoFibonacci^[n + 2] (1, 1)).1| ≤ (Nat.fib (n + 1) : ℤ) ∧
      |(undoFibonacci^[n + 2] (1, 1)).2| ≤ (Nat.fib n : ℤ) := by
  induction n with
  | zero => norm_num [Nat.fib, Function.iterate_succ_apply', undoFibonacci]
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, Function.iterate_succ_apply']
    refine ⟨?_, ih.1⟩
    let s := undoFibonacci^[n + 2] ((1, 1) : ℤ × ℤ)
    change |s.2 - s.1| ≤ (Nat.fib (n + 2) : ℤ)
    have triangle : |s.2 - s.1| ≤ |s.2| + |s.1| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le s.2 (-s.1)
    rw [Nat.fib_add_two, Nat.cast_add]
    exact triangle.trans (add_le_add ih.2 ih.1)

private theorem inverse_offset_le {t : ℕ} (positive : 0 < t) :
    (undoFibonacci^[t] (1, 1)).1 ≤ (Nat.fib (t - 1) : ℤ) := by
  by_cases one : t = 1
  · subst t
    norm_num [Nat.fib, Function.iterate_succ_apply', undoFibonacci]
  · have bound := (inverse_offset_abs (t - 2)).1
    rw [show t - 2 + 2 = t by omega, show t - 2 + 1 = t - 1 by omega] at bound
    exact (le_abs_self _).trans bound

private theorem undo_scaled_seed (g u v : ℤ) (n : ℕ) :
    undoFibonacci^[n] (g * u + 1, g * v + 1) =
      let c := undoFibonacci^[n] (u, v)
      let d := undoFibonacci^[n] (1, 1)
      (g * c.1 + d.1, g * c.2 + d.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, undoFibonacci]
    exact Prod.ext (by ring) rfl

/-- If the terminal scale is larger than the sum of its primitive inputs,
a block of `k` unit steps requires a primitive sum of at least `F(k+1)`. -/
theorem unit_block_fib_bound_of_factored_terminal {a b start k g u v : ℕ}
    (units : ∀ i < k, orbitGcd a b (start + i) = 1) (uPos : 0 < u) (vPos : 0 < v)
    (largeScale : u + v < g) (terminal : st a b (start + k) = (g * u, g * v)) :
    Nat.fib (k + 1) ≤ u + v := by
  let back (j : ℕ) := undoFibonacci^[j] ((u : ℤ), (v : ℤ))
  have shiftedTerminal : shiftedState a b (start + k) = ((g : ℤ) * u + 1, (g : ℤ) * v + 1) := by
    simp only [shiftedState, terminal, Nat.cast_mul]
  have positiveAt (t : ℕ) (inside : t ≤ k) :
      0 < (g : ℤ) * (back t).1 + (undoFibonacci^[t] (1, 1)).1 := by
    have suffix (j : ℕ) (hj : j < t) : orbitGcd a b (start + (k - t) + j) = 1 := by
      simpa only [Nat.add_assoc] using units (k - t + j) (by omega)
    have value := undo_unit_block suffix
    rw [show start + (k - t) + t = start + k by omega, shiftedTerminal, undo_scaled_seed] at value
    have positive : 0 < (shiftedState a b (start + (k - t))).1 := by dsimp [shiftedState]; positivity
    rw [value] at positive
    exact positive
  have noNegative (j t : ℕ) (tPos : 0 < t) (inside : t ≤ k) (tBound : t ≤ j + 3)
      (sumBound : Nat.fib (j + 3) ≤ u + v) : 0 ≤ (back t).1 := by
    by_contra! negative
    have absValue : (undoFibonacci^[t] (1, 1)).1 ≤ ((u + v : ℕ) : ℤ) := by
      have fibLe := (Nat.fib_mono (show t - 1 ≤ j + 3 by omega)).trans sumBound
      exact (inverse_offset_le tPos).trans (by exact_mod_cast fibLe)
    have product : (g : ℤ) * (back t).1 ≤ -(g : ℤ) := by
      simpa only [mul_neg, mul_one] using
        mul_le_mul_of_nonneg_left (show (back t).1 ≤ -1 by omega) (by positivity : 0 ≤ (g : ℤ))
    have scale : ((u + v : ℕ) : ℤ) < g := by exact_mod_cast largeScale
    linarith only [positiveAt t inside, product, scale, absValue]
  have positiveBack (j : ℕ) (inside : j ≤ k - 2) : 0 < (back j).1 ∧ 0 < (back j).2 := by
    induction j with
    | zero => exact ⟨by dsimp [back]; exact_mod_cast uPos, by dsimp [back]; exact_mod_cast vPos⟩
    | succ j ih =>
      have previous := ih (by omega)
      have sumBound := undo_positive_sum_bound previous.1 previous.2
      have nonnegative := noNegative j (j + 1) (by omega) (by omega) (by omega) sumBound
      have right : (back (j + 1)).2 = (back j).1 := by simp [back, Function.iterate_succ_apply', undoFibonacci]
      refine ⟨?_, right.symm ▸ previous.1⟩
      by_contra! notPositive
      have zero : (back (j + 1)).1 = 0 := by omega
      have later := noNegative j (j + 3) (by omega) (by omega) (by omega) sumBound
      have twice : (back (j + 3)).1 = (back (j + 1)).1 - ((back (j + 1)).2 - (back (j + 1)).1) := by
        change (undoFibonacci^[((j + 1) + 1) + 1] ((u : ℤ), (v : ℤ))).1 = _
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rfl
      rw [twice, zero, right] at later
      omega
  by_cases h : 2 ≤ k
  · have bound := undo_positive_sum_bound (positiveBack (k - 2) le_rfl).1 (positiveBack (k - 2) le_rfl).2
    simpa only [show k - 2 + 3 = k + 1 by omega] using bound
  · interval_cases k <;> norm_num [Nat.fib] <;> omega

end A351871
