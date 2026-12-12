import Gaps.ModularCycles

namespace A351871

open OMA.S_oeis_a351871

/-- Recover the preceding pair when the gcd of that pair is prescribed. -/
def backwardStep (g : ℕ) (s : ℤ × ℤ) : ℤ × ℤ :=
  ((g : ℤ) * s.2 - s.1 - (g : ℤ) ^ 2, s.1)

def backward (gcds : List ℕ) (s : ℤ × ℤ) : ℤ × ℤ :=
  gcds.foldr backwardStep s

structure BackwardCoefficients where
  xx : ℤ
  xy : ℤ
  yx : ℤ
  yy : ℤ
  offsetX : ℤ
  offsetY : ℤ

/-- Coefficients of the backward map, with the input word in forward time order. -/
def backwardCoefficients : List ℕ → BackwardCoefficients
  | [] => ⟨1, 0, 0, 1, 0, 0⟩
  | g :: gs =>
    let c := backwardCoefficients gs
    ⟨(g : ℤ) * c.yx - c.xx, (g : ℤ) * c.yy - c.xy, c.xx, c.xy,
      (g : ℤ) * c.offsetY - c.offsetX - (g : ℤ) ^ 2, c.offsetX⟩

theorem backward_eq_affine (gs : List ℕ) (x y : ℤ) :
    backward gs (x, y) =
      let c := backwardCoefficients gs
      (c.xx * x + c.xy * y + c.offsetX, c.yx * x + c.yy * y + c.offsetY) := by
  induction gs with
  | nil => simp [backward, backwardCoefficients]
  | cons g gs previous =>
    change backwardStep g (backward gs (x, y)) = _
    rw [previous]
    apply Prod.ext
    · dsimp [backwardStep, backwardCoefficients]
      ring
    · rfl

private theorem backward_first_col_signs (gs : List ℕ) :
    let c := backwardCoefficients gs
    (0 < c.xx ∧ c.yx ≤ 0) ∨ (c.xx < 0 ∧ 0 ≤ c.yx) := by
  induction gs with
  | nil => simp [backwardCoefficients]
  | cons g gs previous =>
    rcases previous with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inr ⟨sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hy).trans_lt hx),
        hx.le⟩
    · have hmul := mul_nonneg (Int.natCast_nonneg g) hy
      exact Or.inl ⟨sub_pos.mpr (hx.trans_le hmul), hx.le⟩

theorem backward_first_coef_ne_zero (gs : List ℕ) : (backwardCoefficients gs).xx ≠ 0 := by
  rcases backward_first_col_signs gs with ⟨h, _⟩ | ⟨h, _⟩
  · exact h.ne'
  · exact h.ne

private theorem backwardStep_nonneg_imp (g : ℕ) (s : ℤ × ℤ) (hg : 0 < g)
    (hx : 0 ≤ (backwardStep g s).1) (hy : 0 ≤ (backwardStep g s).2) :
    0 ≤ s.1 ∧ 0 < s.2 := by
  change 0 ≤ s.1 at hy
  refine ⟨hy, ?_⟩
  by_contra! h
  have mul := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg g) h
  have square : (0 : ℤ) < (g : ℤ) ^ 2 := by positivity
  dsimp [backwardStep] at hx
  omega

private theorem backward_zero_not_nonneg (gs : List ℕ) (hne : gs ≠ [])
    (pos : ∀ g ∈ gs, 0 < g) :
    ¬ (0 ≤ (backward gs (0, 0)).1 ∧ 0 ≤ (backward gs (0, 0)).2) := by
  induction gs with
  | nil => exact (hne rfl).elim
  | cons g gs previous =>
    rintro ⟨hx, hy⟩
    have source := backwardStep_nonneg_imp g (backward gs (0, 0))
      (pos g (by simp)) hx hy
    by_cases empty : gs = []
    · subst gs
      exact (lt_irrefl (0 : ℤ)) source.2
    · exact previous empty (fun d hd ↦ pos d (by simp [hd])) ⟨source.1, source.2.le⟩

/-- The offset of a nonempty backward word of positive divisors has a
negative coordinate. -/
theorem backward_offsets_not_nonnegative (gs : List ℕ) (hne : gs ≠ [])
    (pos : ∀ g ∈ gs, 0 < g) :
    ¬ (0 ≤ (backwardCoefficients gs).offsetX ∧ 0 ≤ (backwardCoefficients gs).offsetY) := by
  have no := backward_zero_not_nonneg gs hne pos
  rw [backward_eq_affine] at no
  simpa only [mul_zero, add_zero, zero_add] using no

theorem backward_offset_negative_of_zero (gs : List ℕ) (hne : gs ≠ [])
    (pos : ∀ g ∈ gs, 0 < g) (zero : (backwardCoefficients gs).offsetX = 0) :
    (backwardCoefficients gs).offsetY < 0 := by
  have no := backward_zero_not_nonneg gs hne pos
  rw [backward_eq_affine] at no
  simpa [zero] using no

def orbitGcd (x y i : ℕ) : ℕ := (st x y i).1.gcd (st x y i).2

/-- The gcds used in a consecutive segment, listed in forward time order. -/
def orbitGcds (x y start : ℕ) : ℕ → List ℕ
  | 0 => []
  | length + 1 => orbitGcd x y start :: orbitGcds x y (start + 1) length

@[simp] theorem orbitGcds_length (x y start length : ℕ) :
    (orbitGcds x y start length).length = length := by
  induction length generalizing start with
  | zero => rfl
  | succ length prev => simp [orbitGcds, prev]

private def asIntegers (s : ℕ × ℕ) : ℤ × ℤ := (s.1, s.2)

private theorem backward_orbit_step (x y i : ℕ) :
    backwardStep (orbitGcd x y i) (asIntegers (st x y (i + 1))) =
      asIntegers (st x y i) := by
  let a := (st x y i).1
  let b := (st x y i).2
  let g := a.gcd b
  have divides : g ∣ a + b := Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  have integral : (↑((a + b) / g) : ℤ) * (g : ℤ) = (a : ℤ) + (b : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel divides
  refine Prod.ext ?_ rfl
  change (g : ℤ) * (↑(g + (a + b) / g) : ℤ) - (b : ℤ) - (g : ℤ) ^ 2 = (a : ℤ)
  rw [Nat.cast_add]
  linear_combination integral

private theorem backward_orbit_segment (x y start length : ℕ) :
    backward (orbitGcds x y start length) (asIntegers (st x y (start + length))) =
      asIntegers (st x y start) := by
  induction length generalizing start with
  | zero => rfl
  | succ length previous =>
    have index : start + (length + 1) = start + 1 + length := by omega
    rw [index]
    change backwardStep (orbitGcd x y start)
      (backward (orbitGcds x y (start + 1) length)
        (asIntegers (st x y (start + 1 + length)))) = _
    rw [previous]
    exact backward_orbit_step x y start

/-- The prescribed backward gcd word recovers any starting state
from the state at the end of the segment. -/
theorem backward_recovers_orbit_segment (x y start length : ℕ) :
    backward (orbitGcds x y start length)
      ((↑(st x y (start + length)).1 : ℤ), ↑(st x y (start + length)).2) =
        ((↑(st x y start).1 : ℤ), ↑(st x y start).2) :=
  backward_orbit_segment x y start length

/-- The backward map for an actual return fixes the initial pair. -/
theorem backward_fixes_start_of_return {x y p : ℕ} (h : st x y p = st x y 0) :
    backward (orbitGcds x y 0 p) ((x : ℤ), (y : ℤ)) = ((x : ℤ), (y : ℤ)) := by
  have segment := backward_orbit_segment x y 0 p
  simpa only [zero_add, h, asIntegers, st] using segment

/-- A returning cycle can be cut at its first gcd and reconstructed from the rest of the word. -/
theorem backward_of_return {x y length : ℕ} (h : st x y (length + 1) = st x y 0) :
    backward (orbitGcds x y 1 length) ((x : ℤ), (y : ℤ)) =
      (((y : ℤ)), (↑(x.gcd y + (x + y) / x.gcd y) : ℤ)) := by
  have segment := backward_orbit_segment x y 1 length
  rw [show 1 + length = length + 1 by omega, h] at segment
  exact segment

def missingGcdBound (rest : List ℕ) : ℕ :=
  let c := backwardCoefficients rest
  if c.offsetX = 0 then (1 - c.xy).natAbs + c.xx.natAbs + c.offsetY.natAbs
  else c.offsetX.natAbs

/-- The two affine closure equations after cutting a return at its first gcd. -/
theorem backward_return_equations {rest : List ℕ} {d u v : ℕ}
    (link : backward rest ((d : ℤ) * u, (d : ℤ) * v) = ((d : ℤ) * v, (d : ℤ) + u + v)) :
    let c := backwardCoefficients rest
    c.offsetX = (d : ℤ) * ((1 - c.xy) * v - c.xx * u) ∧
      (d : ℤ) * (c.yx * u + c.yy * v - 1) = (u : ℤ) + v - c.offsetY := by
  have pair := (backward_eq_affine rest ((d : ℤ) * u) ((d : ℤ) * v)).symm.trans link
  constructor
  · have first := congrArg Prod.fst pair
    dsimp only at first ⊢
    linear_combination first
  · have second := congrArg Prod.snd pair
    dsimp only at second ⊢
    linear_combination second

theorem missing_gcd_dvd_offset {rest : List ℕ} {d u v : ℕ}
    (link : backward rest ((d : ℤ) * u, (d : ℤ) * v) = ((d : ℤ) * v, (d : ℤ) + u + v)) :
    (d : ℤ) ∣ (backwardCoefficients rest).offsetX :=
  ⟨_, (backward_return_equations link).1⟩

private theorem coprime_linear_bounds {a b : ℤ} {u v : ℕ} (ha : a ≠ 0)
    (hu : 0 < u) (coprime : u.Coprime v) (eq : a * (u : ℤ) = b * (v : ℤ)) :
    u ≤ b.natAbs ∧ v ≤ a.natAbs := by
  have magnitudes := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at magnitudes
  have apos := Int.natAbs_pos.mpr ha
  have bpos : 0 < b.natAbs :=
    Nat.pos_of_mul_pos_right (magnitudes ▸ Nat.mul_pos apos hu)
  have uDiv : u ∣ b.natAbs := coprime.dvd_of_dvd_mul_right (by
    rw [← magnitudes]
    exact ⟨a.natAbs, Nat.mul_comm _ _⟩)
  have vDiv : v ∣ a.natAbs := coprime.symm.dvd_of_dvd_mul_right (by
    rw [magnitudes]
    exact ⟨b.natAbs, Nat.mul_comm _ _⟩)
  exact ⟨Nat.le_of_dvd bpos uDiv, Nat.le_of_dvd apos vDiv⟩

/-- A word of positive gcds determines a finite bound on the omitted gcd of any cycle. -/
theorem missing_gcd_le_of_backward {rest : List ℕ} {d u v : ℕ} (hne : rest ≠ [])
    (positive : ∀ g ∈ rest, 0 < g) (hd : 0 < d) (hu : 0 < u) (coprime : u.Coprime v)
    (link : backward rest ((d : ℤ) * u, (d : ℤ) * v) = ((d : ℤ) * v, (d : ℤ) + u + v)) :
    d ≤ missingGcdBound rest := by
  let c := backwardCoefficients rest
  change d ≤ (if c.offsetX = 0 then (1 - c.xy).natAbs + c.xx.natAbs + c.offsetY.natAbs
    else c.offsetX.natAbs)
  split_ifs with zero
  · obtain ⟨first, slopeEq⟩ := backward_return_equations link
    have scaled : (d : ℤ) * ((1 - c.xy) * v - c.xx * u) = 0 := first.symm.trans zero
    have homogeneous : c.xx * (u : ℤ) = (1 - c.xy) * (v : ℤ) :=
      (sub_eq_zero.mp ((mul_eq_zero.mp scaled).resolve_left (by positivity))).symm
    obtain ⟨ule, vle⟩ := coprime_linear_bounds (backward_first_coef_ne_zero rest) hu
      coprime homogeneous
    have offsetNeg := backward_offset_negative_of_zero rest hne positive zero
    change (d : ℤ) * (c.yx * u + c.yy * v - 1) = (u : ℤ) + v - c.offsetY at slopeEq
    have slopePos : 0 < c.yx * (u : ℤ) + c.yy * (v : ℤ) - 1 := by
      by_contra! h
      have bad := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg d) h
      rw [slopeEq] at bad
      have hsum : (0 : ℤ) ≤ (u : ℤ) + v := by positivity
      change c.offsetY < 0 at offsetNeg
      omega
    have cost : (d : ℤ) ≤ (u : ℤ) + v - c.offsetY := calc
      (d : ℤ) = (d : ℤ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg d)
      _ = _ := slopeEq
    have budget : d ≤ u + v + c.offsetY.natAbs := by
      change c.offsetY < 0 at offsetNeg
      omega
    exact budget.trans (Nat.add_le_add_right (Nat.add_le_add ule vle) _)
  · obtain ⟨k, hk⟩ := missing_gcd_dvd_offset link
    have magnitude := congrArg Int.natAbs hk
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at magnitude
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr zero) ⟨k.natAbs, magnitude⟩

private theorem orbitGcds_ne_empty (x y start length : ℕ) (h : 0 < length) :
    orbitGcds x y start length ≠ [] := by
  cases length with
  | zero => omega
  | succ length => simp [orbitGcds]

private theorem odd_orbit_gcds_positive {x y : ℕ} (hx : Odd x) (hy : Odd y)
    (start length : ℕ) : ∀ d ∈ orbitGcds x y start length, 0 < d := by
  induction length generalizing start with
  | zero => simp [orbitGcds]
  | succ length previous =>
    intro d mem
    rw [orbitGcds, List.mem_cons] at mem
    rcases mem with rfl | mem
    · apply Nat.gcd_pos_of_pos_left
      obtain ⟨_, eq⟩ := (odd_states hx hy start).1
      omega
    · exact previous (start + 1) d mem

/-- The first gcd of an actual odd return is bounded entirely by the subsequent gcds. -/
theorem missing_gcd_le_of_odd_return {x y length : ℕ} (hx : Odd x) (hy : Odd y)
    (nonempty : 0 < length) (returns : st x y (length + 1) = st x y 0) :
    x.gcd y ≤ missingGcdBound (orbitGcds x y 1 length) := by
  let d := x.gcd y
  let u := x / d
  let v := y / d
  have xpos : 0 < x := by obtain ⟨_, eq⟩ := hx; omega
  have dpos : 0 < d := Nat.gcd_pos_of_pos_left _ xpos
  have ux : d * u = x := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left x y))
  have vy : d * v = y := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel (Nat.gcd_dvd_right x y))
  have hu : 0 < u := Nat.div_pos (Nat.gcd_le_left y xpos) dpos
  have hxz : (d : ℤ) * u = (x : ℤ) := by exact_mod_cast ux
  have hyz : (d : ℤ) * v = (y : ℤ) := by exact_mod_cast vy
  have sum : (x + y) / d = u + v := Nat.add_div_of_dvd_left (Nat.gcd_dvd_right x y)
  apply missing_gcd_le_of_backward (orbitGcds_ne_empty x y 1 length nonempty)
    (odd_orbit_gcds_positive hx hy 1 length) dpos hu (Nat.coprime_div_gcd_div_gcd dpos)
  rw [hxz, hyz]
  have link := backward_of_return returns
  change backward (orbitGcds x y 1 length) ((x : ℤ), (y : ℤ)) =
    ((y : ℤ), (↑(d + (x + y) / d) : ℤ)) at link
  simpa only [sum, Nat.cast_add, add_assoc] using link

/-- At an unequal odd pair with nonunit gcd, the next term is at most `(x+y)/3 + 3`
as a rational inequality, irrespective of how large the gcd is. -/
theorem odd_unequal_nonunit_step_bound {x y : ℕ} (hx : Odd x) (hy : Odd y) (hne : x ≠ y)
    (hg : 3 ≤ x.gcd y) :
    3 * (x.gcd y + (x + y) / x.gcd y) ≤ x + y + 9 := by
  let d := x.gcd y
  change 3 ≤ d at hg
  change 3 * (d + (x + y) / d) ≤ x + y + 9
  obtain ⟨u, ux⟩ := Nat.gcd_dvd_left x y
  obtain ⟨v, vy⟩ := Nat.gcd_dvd_right x y
  change x = d * u at ux
  change y = d * v at vy
  have uOdd := Nat.Odd.of_mul_right (show Odd (d * u) from ux ▸ hx)
  have vOdd := Nat.Odd.of_mul_right (show Odd (d * v) from vy ▸ hy)
  have distinct : u ≠ v := by
    intro eq
    exact hne (ux.trans ((congrArg (d * ·) eq).trans vy.symm))
  have normalized : 3 ≤ u + v := by
    obtain ⟨_, uParity⟩ := uOdd
    obtain ⟨_, vParity⟩ := vOdd
    omega
  have sum : x + y = d * (u + v) := by
    rw [Nat.mul_add, ← ux, ← vy]
  have dpos : 0 < d := by omega
  have divide : (x + y) / d = u + v := by
    rw [sum, Nat.mul_comm d, Nat.mul_div_cancel _ dpos]
  have dLower : (3 : ℤ) ≤ d := by exact_mod_cast hg
  have normLower : (3 : ℤ) ≤ (u : ℤ) + v := by exact_mod_cast normalized
  have productZ := mul_nonneg (sub_nonneg.mpr dLower) (sub_nonneg.mpr normLower)
  have comparison : (3 : ℤ) * ((d : ℤ) + ((u : ℤ) + v)) ≤ (d : ℤ) * ((u : ℤ) + v) + 9 := by
    nlinarith only [productZ]
  rw [divide, sum]
  exact_mod_cast comparison

end A351871
