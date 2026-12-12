import Gaps.GapLiteral

/-! The local contact criterion and its direct interpretation on the physical orbit. -/
namespace A351871.GapPisano
open LargeGcdRefinement WordLift OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s h j a b i : ℕ}

def contact (m s : ℕ) (x y : ℤ) := (m:ℤ)∣x-u s ∧ (m:ℤ)∣y-v s
def path (h s j : ℕ) := h::(List.replicate s 1++[j])

def Criteria (h s j : ℕ) :=
  ((h.gcd j:ℕ):ℤ)∣u s ∧
  (∀ p : ℕ, Nat.Prime p → p∣j → NoEarly p s) ∧
  j.gcd ((u s).natAbs.gcd (v s-(h:ℤ)).natAbs)=1 ∧
  (3∣h → ¬3∣j → s ≤ 6)

theorem undo_pair {z w : WordLift.Point} :
    pairCongruent m (backwardStep 1 z) (backwardStep 1 w) ↔ pairCongruent m z w := by
  constructor
  · rintro ⟨left,right⟩
    change (m:ℤ)∣(1:ℕ)*(z.2:ℤ)-z.1-((1:ℕ):ℤ)^2 -
        ((1:ℕ)*(w.2:ℤ)-w.1-((1:ℕ):ℤ)^2) at left
    change (m:ℤ)∣z.1-w.1 at right
    simp only [Nat.cast_one,one_mul] at left
    refine ⟨right,?_⟩
    rw [show z.2-w.2=(z.2-z.1-1^2-(w.2-w.1-1^2))+(z.1-w.1) by ring]
    exact dvd_add left right
  exact backward_congruent m [1]

theorem undo_all {z w : WordLift.Point} :
    pairCongruent m (backward (List.replicate s 1) z) (backward (List.replicate s 1) w)
      ↔ pairCongruent m z w := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [List.replicate_succ]
    exact undo_pair.trans ih

theorem terminal_iff {z : WordLift.Point} {x y : ℤ}
    (eq : backward (List.replicate s 1) z=(x,y)) :
    m∣content z ↔ contact m s x y := by
  change _ ↔ pairCongruent m (x,y) (u s,v s)
  rw [← eq,← zero_seed,undo_all]
  simp [content_dvd,pairCongruent]

theorem unit_labels (units : ∀ t < s,orbitGcd a b (i+t)=1) :
    orbitGcds a b i s=List.replicate s 1 := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    rw [orbitGcds,List.replicate_succ,show orbitGcd a b i=1 from units 0 (by omega)]
    refine congrArg (List.cons 1) (ih ?_)
    intro t ht
    rw [show i+1+t=i+(t+1) by omega]
    exact units _ (by omega)

theorem actual_contact (units : ∀ t < s,orbitGcd a b (i+t)=1) :
    m∣orbitGcd a b (i+s) ↔ contact m s ((st a b i).1:ℤ) ((st a b i).2:ℤ) := by
  have eq := backward_recovers_orbit_segment a b i s
  rw [unit_labels units] at eq
  have h := terminal_iff (m:=m) eq
  rw [content_dvd] at h
  simp only [Int.natCast_dvd_natCast] at h
  exact Nat.dvd_gcd_iff.trans h

theorem contact_mode {x y : ℤ} :
    contact m s x y ↔
      x ≡ u s [ZMOD (m:ℤ)] ∧ y ≡ v s [ZMOD (m:ℤ)] := by
  simp only [contact,← Int.modEq_iff_dvd]
  exact ⟨fun h ↦ ⟨h.1.symm,h.2.symm⟩,fun h ↦ ⟨h.1.symm,h.2.symm⟩⟩

end A351871.GapPisano
