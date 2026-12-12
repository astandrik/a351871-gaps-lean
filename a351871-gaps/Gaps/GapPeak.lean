import Gaps.GapExact

/-! The predecessor test collapses at two adjacent labels and exact peak congruences. -/
namespace A351871.GapPisano
open LargeGcdRefinement WordLift OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s h j a b i : ℕ}

variable {M c : ℕ}

theorem gcd_residue {x y : ℤ} (res : x≡y [ZMOD (h:ℤ)]) :
    h.gcd x.natAbs=h.gcd y.natAbs := by
  have one {u v : ℤ} (r : u≡v [ZMOD (h:ℤ)]) : h.gcd u.natAbs∣h.gcd v.natAbs := by
    have low := Nat.gcd_dvd_left h u.natAbs
    refine Nat.dvd_gcd low (Int.natCast_dvd.mp ?_)
    exact (r.of_dvd (Int.natCast_dvd_natCast.mpr low)).dvd_iff.mp
      (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
  exact Nat.dvd_antisymm (one res) (one res.symm)

theorem peak_first (hm : h∣M) (jm : j=M.gcd c) (res : (c:ℤ)≡u s [ZMOD (h:ℤ)]) :
    h.gcd (u s).natAbs=h.gcd j := by
  rw [← gcd_residue res,Int.natAbs_natCast,jm,← Nat.gcd_assoc,
    Nat.gcd_eq_left_iff_dvd.mpr hm]

theorem peak_three_id (same : h.gcd (u s).natAbs=h.gcd j) :
    h.gcd ((u s).natAbs.gcd (v s-(j:ℤ)).natAbs)=(h.gcd j).gcd (v s).natAbs := by
  rw [← Nat.gcd_assoc,same]
  apply gcd_residue
  rw [Int.modEq_iff_dvd,show v s-(v s-(j:ℤ))=(j:ℤ) by ring]
  exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)

theorem peak_no_extra (sp : 0 < s) (same : h.gcd (u s).natAbs=h.gcd j)
    (early : ∀ p : ℕ, Nat.Prime p → p∣h → NoEarly p s) :
    h.gcd ((u s).natAbs.gcd (v s-(j:ℤ)).natAbs)=1 := by
  rw [peak_three_id same]
  apply Nat.coprime_of_dvd
  intro q prime common vd
  have qh := common.trans (Nat.gcd_dvd_left _ _)
  rw [← same] at common
  have qu := common.trans (Nat.gcd_dvd_right _ _)
  exact lt_irrefl _ (early q prime qh s (period_iff_offsets.mpr
    ⟨sp,Int.natCast_dvd.mpr qu,Int.natCast_dvd.mpr vd⟩))

theorem peak_factors (oh : Odd h) (sp : 0 < s) (other : s ≠ 2)
    (same : h.gcd (u s).natAbs=h.gcd j)
    (early : ∀ p : ℕ, Nat.Prime p → p∣h → NoEarly p s) :
    h.gcd (ceiling s)=h.gcd j ∧
    (h/(h.gcd j)).Coprime ((u s).natAbs/(h.gcd j)) ∧
    (h/(h.gcd j)).Coprime (ceiling s/(h.gcd j)) := by
  have cv := (ceiling_iff sp other).mp (dvd_refl (ceiling s))
  have sub : ceiling s∣(u s).natAbs := Int.natCast_dvd.mp cv.2.1
  have cf : h.gcd (u s).natAbs∣ceiling s :=
    (ceiling_iff sp other).mpr
      ⟨oh.of_dvd_nat (Nat.gcd_dvd_left _ _),Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _),
       fun q prime d ↦ early q prime (d.trans (Nat.gcd_dvd_left _ _))⟩
  have id := Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left h (ceiling s)) ((Nat.gcd_dvd_right _ _).trans sub))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) cf)
  refine ⟨id.trans same,?_,?_⟩
  · rw [← same]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ oh.pos)
  rw [← same,← id]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ oh.pos)

end A351871.GapPisano
