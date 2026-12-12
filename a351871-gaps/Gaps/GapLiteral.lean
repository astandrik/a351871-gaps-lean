import Gaps.GapAttain

/-! Literal checks for the sharp endpoint theorem and its boundary cases. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

theorem literal (s d bound : ℕ) (sp : 0 < s) (other : s ≠ 2) :
    (∃ x y : ℕ, bound < x ∧ bound < y ∧ Odd x ∧ Odd y ∧
       1 < orbitGcd x y 0 ∧ (∀ t < s,orbitGcd x y (1+t)=1) ∧
       1 < orbitGcd x y (1+s) ∧ (orbitGcd x y 0).gcd (orbitGcd x y (1+s))=d)
      ↔ d∣ceiling s := exact_threshold sp other bound

theorem even_floor {s : ℕ} (long : 4 ≤ s) (ev : Even s) : ceiling s=1 := by
  obtain ⟨x,y,_,_,_,_,start,units,_,eq⟩ :=
    (exact_threshold (d:=ceiling s) (by omega : 0 < s) (by omega) 0).mpr (dvd_refl _)
  have cop := even_unit_block_coprime (a:=x) (b:=y) (i:=0) long ev (by omega) units
  exact eq.symm.trans cop.gcd_eq_one

theorem controls :
    ceiling 1=1 ∧ ceiling 3=1 ∧ ceiling 5=1 ∧ ceiling 7=9 ∧
    ceiling 9=11 ∧ ceiling 13=145 ∧ ceiling 19=235 ∧ ceiling 27=299 := by
  decide +kernel

theorem condition_three_control :
    u 9= -22 ∧ v 9=12 ∧ Nat.gcd 11 ((u 9).natAbs.gcd (v 9-23).natAbs)=11 := by
  decide +kernel

theorem preceding_block_impossible {x y i : ℕ} (hx : Odd x) (hy : Odd y)
    (first : orbitGcd x y i=23) (units : ∀ t < 9,orbitGcd x y (i+1+t)=1) :
    orbitGcd x y (i+1+9) ≠ 11 := by
  intro eq
  have h := condition_three hx hy (by decide : 0 < 9) units
  dsimp only at h
  rw [first,eq] at h
  exact (by decide : (11:ℕ) ≠ 1) (condition_three_control.2.2.symm.trans h)

end A351871.GapPisano
