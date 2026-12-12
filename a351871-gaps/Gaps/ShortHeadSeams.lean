import Gaps.BackwardCycles

namespace A351871.LargeGcdRefinement

open OMA.S_oeis_a351871
set_option autoImplicit false

/-- The starting pair is congruent to the inverse segment's offset modulo the terminal gcd. -/
theorem segment_offset_congruences (a b i k : ℕ) :
    let c := backwardCoefficients (orbitGcds a b i k)
    let h := orbitGcd a b (i + k)
    (h : ℤ) ∣ ((st a b i).1 : ℤ) - c.offsetX ∧
      (h : ℤ) ∣ ((st a b i).2 : ℤ) - c.offsetY := by
  let c := backwardCoefficients (orbitGcds a b i k)
  let finish := st a b (i + k)
  let h := orbitGcd a b (i + k)
  have left : (h : ℤ) ∣ (finish.1 : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left finish.1 finish.2)
  have right : (h : ℤ) ∣ (finish.2 : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right finish.1 finish.2)
  have recovered := backward_recovers_orbit_segment a b i k
  have pair := (backward_eq_affine (orbitGcds a b i k) finish.1 finish.2).symm.trans
    recovered
  have first : c.xx * (finish.1 : ℤ) + c.xy * (finish.2 : ℤ) + c.offsetX =
      ((st a b i).1 : ℤ) := congrArg Prod.fst pair
  have second : c.yx * (finish.1 : ℤ) + c.yy * (finish.2 : ℤ) + c.offsetY =
      ((st a b i).2 : ℤ) := congrArg Prod.snd pair
  change (h : ℤ) ∣ ((st a b i).1 : ℤ) - c.offsetX ∧
    (h : ℤ) ∣ ((st a b i).2 : ℤ) - c.offsetY
  constructor
  · rw [← first, add_sub_cancel_right]
    exact dvd_add (dvd_mul_of_dvd_right left _) (dvd_mul_of_dvd_right right _)
  · rw [← second, add_sub_cancel_right]
    exact dvd_add (dvd_mul_of_dvd_right left _) (dvd_mul_of_dvd_right right _)

/-- The initial gcd constrains only the first coordinate of the state one step later.
Consequently the first offset depends on the intervening word and not on either endpoint gcd. -/
theorem common_head_divisor_dvd_tail_offset (a b i k : ℕ) {d : ℕ}
    (initial : d ∣ orbitGcd a b i) (terminal : d ∣ orbitGcd a b (i + 1 + k)) :
    (d : ℤ) ∣ (backwardCoefficients (orbitGcds a b (i + 1) k)).offsetX := by
  let y : ℤ := (st a b (i + 1)).1
  let offset := (backwardCoefficients (orbitGcds a b (i + 1) k)).offsetX
  have dividesY : (d : ℤ) ∣ y :=
    Int.natCast_dvd_natCast.mpr (initial.trans (Nat.gcd_dvd_right (st a b i).1 (st a b i).2))
  have dividesDiff : (d : ℤ) ∣ y - offset :=
    (Int.natCast_dvd_natCast.mpr terminal).trans (segment_offset_congruences a b (i + 1) k).1
  have divides := dvd_sub dividesY dividesDiff
  rwa [sub_sub_cancel] at divides

/-- The final gcd fixes the normalized sum plus the actual starting gcd modulo itself. -/
theorem terminal_gcd_dvd_head_sum_sub_offset (a b i k : ℕ) :
    let g := orbitGcd a b i
    let q := ((st a b i).1 + (st a b i).2) / g
    let h := orbitGcd a b (i + 1 + k)
    (h : ℤ) ∣ (g : ℤ) + (q : ℤ) - (backwardCoefficients (orbitGcds a b (i + 1) k)).offsetY := by
  simpa only [st, orbitGcd, Nat.cast_add] using (segment_offset_congruences a b (i + 1) k).2

private def smallBlocks : List (List ℕ) := [3, 5, 7, 9].flatMap (fun g ↦ [[g], [g, 1]])

/-- Optional initial unit and up to two blocks with small actual nonunit gcd. -/
def smallHeadTails : List (List ℕ) :=
  let after := [[]] ++ smallBlocks ++ smallBlocks.flatMap (fun head ↦ smallBlocks.map (head ++ ·))
  [[], [1]].flatMap (fun first ↦ after.map (first ++ ·))

theorem smallHeadTails_length : smallHeadTails.length = 146 := by decide +kernel

theorem unit_tail_offset_nonzero_and_bounded {word : List ℕ}
    (short : word ∈ smallHeadTails) (unit : 1 ∈ word) :
    let offset := (backwardCoefficients word).offsetX
    offset ≠ 0 ∧ offset.natAbs ≤ 969 := by
  have checked : smallHeadTails.all (fun tail ↦ decide (1 ∈ tail →
      (backwardCoefficients tail).offsetX ≠ 0 ∧
        (backwardCoefficients tail).offsetX.natAbs ≤ 969)) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp checked word short)) unit

/-- Either witness tail excludes a contact from a multiple of 13 to a multiple of 13. -/
theorem thirteen_seam_of_witness_word_impossible {a b i k : ℕ}
    (source : 13 ∣ orbitGcd a b i) (target : 13 ∣ orbitGcd a b (i + 1 + k))
    (tail : orbitGcds a b (i + 1) k = [3, 1, 7, 1] ∨
      orbitGcds a b (i + 1) k = [1, 5, 1, 3, 1]) : False := by
  have divides := common_head_divisor_dvd_tail_offset a b i k source target
  rcases tail with h | h <;> rw [h] at divides
  · exact (by decide +kernel : ¬ (13 : ℤ) ∣ -199) divides
  · exact (by decide +kernel : ¬ (13 : ℤ) ∣ 76) divides

end A351871.LargeGcdRefinement
