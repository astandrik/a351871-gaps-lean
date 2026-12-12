import Gaps.Recurrence

namespace A351871

open OMA.S_oeis_a351871

/-- When the gcd is one modulo `m`, shifting each term by one gives a Fibonacci step modulo `m`. -/
theorem gcd_step_shift_congruence {m x y : ℕ} (hg : x.gcd y ≡ 1 [MOD m]) :
    (x.gcd y + (x + y) / x.gcd y) + 1 ≡ (x + 1) + (y + 1) [MOD m] := by
  let d := x.gcd y
  let z := d + (x + y) / d
  change d ≡ 1 [MOD m] at hg
  change z + 1 ≡ (x + 1) + (y + 1) [MOD m]
  have hdvd : d ∣ x + y := Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
  have equation : d * (z + 1) = x + y + d * (d + 1) := by
    calc
      d * (z + 1) = (x + y) / d * d + d * (d + 1) := by dsimp [z]; ring
      _ = _ := by rw [Nat.div_mul_cancel hdvd]
  have first : d * (z + 1) ≡ z + 1 [MOD m] := by
    simpa only [one_mul] using hg.mul_right (z + 1)
  have second : x + y + d * (d + 1) ≡ (x + 1) + (y + 1) [MOD m] := by
    have scaled := (hg.mul (hg.add (Nat.ModEq.refl 1))).add_left (x + y)
    convert scaled using 1
    omega
  rw [← equation] at second
  exact first.symm.trans second

def shiftedResidues (x y i : ℕ) : ZMod 4 × ZMod 4 :=
  ((↑((st x y i).1 + 1) : ZMod 4), (↑((st x y i).2 + 1) : ZMod 4))

def fibonacciStep (state : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4 :=
  (state.2, state.1 + state.2)

theorem shiftedResidues_next {x y i : ℕ} (hg : (st x y i).1.gcd (st x y i).2 ≡ 1 [MOD 4]) :
    shiftedResidues x y (i + 1) = fibonacciStep (shiftedResidues x y i) := by
  refine Prod.ext rfl ?_
  have step := gcd_step_shift_congruence hg
  simpa only [shiftedResidues, fibonacciStep, st, Nat.cast_add] using
    (ZMod.natCast_eq_natCast_iff _ _ 4).mpr step

theorem shiftedResidues_iterate (x y steps : ℕ)
    (gcds : ∀ i < steps, (st x y i).1.gcd (st x y i).2 ≡ 1 [MOD 4]) :
    shiftedResidues x y steps = fibonacciStep^[steps] (shiftedResidues x y 0) := by
  induction steps with
  | zero => rfl
  | succ steps prev =>
    rw [shiftedResidues_next (gcds steps (Nat.lt_succ_self _)),
      prev (fun i hi ↦ gcds i (Nat.lt_succ_of_lt hi)), Function.iterate_succ_apply']

private theorem odd_shift_residues (n : ℕ) (hn : Odd n) :
    ((n + 1 : ℕ) : ZMod 4) = 0 ∨ ((n + 1 : ℕ) : ZMod 4) = 2 := by
  obtain ⟨k, hk⟩ := hn
  have h : (n + 1) % 4 = 0 ∨ (n + 1) % 4 = 2 := by omega
  rcases h with h | h
  · exact Or.inl (by simpa using (ZMod.natCast_eq_natCast_iff' (n + 1) 0 4).mpr h)
  · exact Or.inr (by simpa using (ZMod.natCast_eq_natCast_iff' (n + 1) 2 4).mpr h)

private theorem nonzero_even_state_period {r : ZMod 4 × ZMod 4}
    (hr : r = (0, 2) ∨ r = (2, 0) ∨ r = (2, 2)) {steps : ℕ}
    (returns : fibonacciStep^[steps] r = r) : 3 ∣ steps := by
  have cycle : fibonacciStep^[3] r = r := by
    rcases hr with rfl | rfl | rfl <;> decide
  have short : ∀ i : Fin 3, fibonacciStep^[i.val] r = r → i.val = 0 := by
    rcases hr with rfl | rfl | rfl <;> decide
  have blocks (k : ℕ) : fibonacciStep^[3 * k] r = r := by
    induction k with
    | zero => rfl
    | succ k prev => rw [Nat.mul_succ, Function.iterate_add_apply, cycle, prev]
  have split : steps % 3 + 3 * (steps / 3) = steps := Nat.mod_add_div steps 3
  have rest : fibonacciStep^[steps % 3] r = r := by
    calc
      fibonacciStep^[steps % 3] r = fibonacciStep^[steps % 3] (fibonacciStep^[3 * (steps / 3)] r) :=
        congrArg (fibonacciStep^[steps % 3]) (blocks (steps / 3)).symm
      _ = fibonacciStep^[steps] r := by rw [← Function.iterate_add_apply, split]
      _ = r := returns
  exact Nat.dvd_of_mod_eq_zero (short ⟨steps % 3, Nat.mod_lt _ (by decide)⟩ rest)

/-- A nonzero shifted residue pair can return only after a multiple of three steps if all gcds
along the proposed period are one modulo four. -/
theorem period_multiple_of_three {x y steps : ℕ} (hx : Odd x) (hy : Odd y)
    (nonzero : shiftedResidues x y 0 ≠ (0, 0))
    (gcds : ∀ i < steps, (st x y i).1.gcd (st x y i).2 ≡ 1 [MOD 4])
    (returns : st x y steps = st x y 0) : 3 ∣ steps := by
  have orbit : fibonacciStep^[steps] (shiftedResidues x y 0) = shiftedResidues x y 0 := by
    calc
      _ = shiftedResidues x y steps := (shiftedResidues_iterate x y steps gcds).symm
      _ = shiftedResidues x y 0 := by simp only [shiftedResidues, returns]
  refine nonzero_even_state_period ?_ orbit
  rcases odd_shift_residues x hx with hx0 | hx2 <;> rcases odd_shift_residues y hy with hy0 | hy2
  · exact (nonzero (Prod.ext hx0 hy0)).elim
  · exact Or.inl (Prod.ext hx0 hy2)
  · exact Or.inr (Or.inl (Prod.ext hx2 hy0))
  · exact Or.inr (Or.inr (Prod.ext hx2 hy2))

theorem odd_step {x y : ℕ} (hx : Odd x) (hy : Odd y) :
    Odd (x.gcd y + (x + y) / x.gcd y) := by
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left x y
  have hg := Nat.Odd.of_mul_left (show Odd (x.gcd y * k) from hk ▸ hx)
  have hq : Even ((x + y) / x.gcd y) := by
    apply Nat.not_odd_iff_even.mp
    intro ho
    have product := Nat.odd_mul.mpr ⟨ho, hg⟩
    rw [Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))] at product
    exact (Nat.not_odd_iff_even.mpr (hx.add_odd hy)) product
  exact hg.add_even hq

theorem odd_states {x y : ℕ} (hx : Odd x) (hy : Odd y) (i : ℕ) :
    Odd (st x y i).1 ∧ Odd (st x y i).2 := by
  induction i with
  | zero => exact ⟨hx, hy⟩
  | succ i previous => exact ⟨previous.2, odd_step previous.1 previous.2⟩

theorem restart (x y start offset : ℕ) :
    st x y (start + offset) = st (st x y start).1 (st x y start).2 offset := by
  induction offset with
  | zero => simp [st]
  | succ offset previous =>
    exact congrArg (fun state : ℕ × ℕ ↦
      (state.2, state.1.gcd state.2 + (state.1 + state.2) / state.1.gcd state.2)) previous

end A351871
