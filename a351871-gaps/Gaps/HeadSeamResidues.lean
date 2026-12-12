import Gaps.ShortHeadSeams

namespace A351871.LargeGcdRefinement

open OMA.S_oeis_a351871
set_option autoImplicit false

def pairCongruent (m : ℕ) (s t : ℤ × ℤ) : Prop :=
  (m : ℤ) ∣ s.1 - t.1 ∧ (m : ℤ) ∣ s.2 - t.2

theorem backward_congruent (m : ℕ) (word : List ℕ) {s t : ℤ × ℤ}
    (same : pairCongruent m s t) : pairCongruent m (backward word s) (backward word t) := by
  induction word with
  | nil => exact same
  | cons g word ih =>
    rcases ih with ⟨left, right⟩
    let a := backward word s
    let b := backward word t
    change (m : ℤ) ∣ a.1 - b.1 at left
    change (m : ℤ) ∣ a.2 - b.2 at right
    change pairCongruent m (backwardStep g a) (backwardStep g b)
    refine ⟨?_, left⟩
    change (m : ℤ) ∣ (g : ℤ) * a.2 - a.1 - (g : ℤ)^2 -
      ((g : ℤ) * b.2 - b.1 - (g : ℤ)^2)
    rw [show (g : ℤ) * a.2 - a.1 - (g : ℤ)^2 -
      ((g : ℤ) * b.2 - b.1 - (g : ℤ)^2) = (g : ℤ) * (a.2 - b.2) - (a.1 - b.1) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right right _) left

private theorem component_dvd_iff_of_congruent {m d : ℕ} {u : ℕ} {v : ℤ}
    (factor : d ∣ m) (congruent : (m : ℤ) ∣ (u : ℤ) - v) : d ∣ u ↔ d ∣ v.natAbs := by
  have dcast : (d : ℤ) ∣ (u : ℤ) - v := (Int.natCast_dvd_natCast.mpr factor).trans congruent
  have dv : d ∣ v.natAbs ↔ (d : ℤ) ∣ v := by
    simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs (a := (d : ℤ)) (b := v))
  rw [Int.natCast_dvd_natCast.symm, dv]
  constructor
  · intro du
    simpa only [sub_sub_cancel] using dvd_sub du dcast
  · intro dv
    simpa only [sub_add_cancel] using dvd_add dcast dv

theorem projected_pair_gcd {m : ℕ} {actual : ℕ × ℕ} {projected : ℤ × ℤ}
    (same : pairCongruent m (actual.1, actual.2) projected) :
    m.gcd (projected.1.natAbs.gcd projected.2.natAbs) = m.gcd (actual.1.gcd actual.2) := by
  have test (d : ℕ) (factor : d ∣ m) : d ∣ actual.1.gcd actual.2 ↔
      d ∣ projected.1.natAbs.gcd projected.2.natAbs := by
    rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff,
      component_dvd_iff_of_congruent factor same.1, component_dvd_iff_of_congruent factor same.2]
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((test _ (Nat.gcd_dvd_left _ _)).mpr ?_)
    exact Nat.gcd_dvd_right _ _
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((test _ (Nat.gcd_dvd_left _ _)).mp ?_)
    exact Nat.gcd_dvd_right _ _

/-- Check every prescribed gcd at its projected pair, reconstructed from the endpoint. -/
def segmentResidueCheck (m : ℕ) (endPair : ℤ × ℤ) : List ℕ → Bool
  | [] => true
  | g :: gs =>
    let p := backward (g :: gs) endPair
    decide (m.gcd (p.1.natAbs.gcd p.2.natAbs) = m.gcd g) && segmentResidueCheck m endPair gs

theorem actual_segment_passes_residue_check (m a b i length : ℕ) (endPair : ℤ × ℤ)
    (congruent : pairCongruent m ((st a b (i + length)).1, (st a b (i + length)).2) endPair) :
    segmentResidueCheck m endPair (orbitGcds a b i length) = true := by
  induction length generalizing i with
  | zero => rfl
  | succ k ih =>
    have same := backward_congruent m (orbitGcds a b i (k + 1)) congruent
    rw [backward_recovers_orbit_segment] at same
    have sameGcd := projected_pair_gcd same
    have continued := ih (i + 1) (by rwa [show i + 1 + k = i + (k + 1) by omega])
    simp only [orbitGcds, segmentResidueCheck, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨sameGcd, continued⟩

theorem segment_zero_endpoint_check {m a b i length : ℕ}
    (dividesEnd : m ∣ orbitGcd a b (i + length)) :
    segmentResidueCheck m (0, 0) (orbitGcds a b i length) = true := by
  apply actual_segment_passes_residue_check
  constructor <;> simp only [sub_zero] <;> apply Int.natCast_dvd_natCast.mpr
  · exact dividesEnd.trans (Nat.gcd_dvd_left _ _)
  · exact dividesEnd.trans (Nat.gcd_dvd_right _ _)

end A351871.LargeGcdRefinement
