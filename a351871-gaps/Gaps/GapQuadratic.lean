import Gaps.GapPeak

/-! Double-label closure forces a quadratic with a unit complementary factor. -/
namespace A351871.GapPisano
open LargeGcdRefinement WordLift OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s h j a b i : ℕ}

variable {M c e : ℕ}

def Quadratic (h s j : ℕ) :=
   (j:ℤ)*(v s-j) ≡ u s [ZMOD (h:ℤ)]

theorem closing_quadratic (hm : h∣M) (step : j*e=M+c+j^2)
    (left : (c:ℤ)≡u s [ZMOD (h:ℤ)]) (right : (e:ℤ)≡v s [ZMOD (h:ℤ)]) :
    Quadratic h s j := by
  have eq : (j:ℤ)*(e:ℤ)=(M:ℤ)+c+(j:ℤ)^2 := by exact_mod_cast step
  have jump : (c:ℤ)≡(j:ℤ)*(e-j:ℤ) [ZMOD (h:ℤ)] := by
    rw [Int.modEq_iff_dvd,show (j:ℤ)*(e-j:ℤ)-c=(M:ℤ) by linear_combination eq]
    exact Int.natCast_dvd_natCast.mpr hm
  exact ((right.symm.sub_right j).mul_left j).trans (jump.symm.trans left)

theorem quadratic_gcd (eq : Quadratic h s j) :
    h.gcd ((u s).natAbs.gcd (v s-(j:ℤ)).natAbs)=h.gcd (v s-(j:ℤ)).natAbs := by
  rw [← Nat.gcd_assoc,← gcd_residue eq,Int.natAbs_mul,Nat.gcd_assoc,
    Nat.gcd_eq_right_iff_dvd.mpr (dvd_mul_left _ _)]

theorem quadratic_unit (sp : 0 < s) (eq : Quadratic h s j)
    (early : ∀ p : ℕ, Nat.Prime p → p∣h → NoEarly p s) :
    h.gcd (u s).natAbs=h.gcd j ↔ h.Coprime (v s-(j:ℤ)).natAbs := by
  constructor
  · intro same
    have co := peak_no_extra sp same early
    rw [quadratic_gcd eq] at co
    exact co
  intro co
  rw [← gcd_residue eq,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_comm,
       co.symm.gcd_mul_right_cancel,Nat.gcd_comm]

theorem quadratic_equiv (sp : 0 < s) (eq : Quadratic h s j)
    (early : ∀ p : ℕ, Nat.Prime p → p∣h → NoEarly p s) :
    h.gcd ((u s).natAbs.gcd (v s-(j:ℤ)).natAbs)=1 ↔ h.gcd (u s).natAbs=h.gcd j := by
  rw [quadratic_gcd eq,quadratic_unit sp eq early]

theorem reduced_criteria (sp : 0 < s) (eq : Quadratic h s j) :
    Criteria j s h ↔
      (∀ p : ℕ, Nat.Prime p → p∣h → NoEarly p s) ∧
      h.gcd (u s).natAbs=h.gcd j ∧ (3∣j → ¬3∣h → s ≤ 6) := by
  constructor
  · rintro ⟨_,early,prim,four⟩
    exact ⟨early,(quadratic_equiv sp eq early).mp prim,four⟩
  rintro ⟨early,ident,four⟩
  refine ⟨?_,early,peak_no_extra sp ident early,four⟩
  rw [Int.natCast_dvd,Nat.gcd_comm j h,← ident]
  exact Nat.gcd_dvd_right _ _

end A351871.GapPisano
