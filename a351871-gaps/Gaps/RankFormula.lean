import Gaps.RankFactor

/-! The sharp bound is a product of two coprime primitive parts. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p e m n k r t s d : ℕ}

theorem rank_pair (len : 9 ≤ s) (odd : Odd s) :
    0 < rankAt (s+1) ∧ 0 < rankAt (2*(s-3)) ∧ rankAt (s+1) ≠ rankAt (2*(s-3)) := by
  obtain ⟨k,h⟩ := odd
  unfold rankAt
  split_ifs <;> omega

theorem power_factors (pr : p.Prime) (ep : 0 < e) (len : 9 ≤ s) (odd : Odd s) :
    p^e∣ceiling s ↔ p^e∣factor (rankAt (s+1)) ∨ p^e∣factor (rankAt (2*(s-3))) := by
  obtain ⟨np,kp,_⟩ := rank_pair len odd
  rw [factor_iff pr ep np,factor_iff pr ep kp,rank_candidate pr ep len odd]
  tauto

theorem formula (len : 9 ≤ s) (odd : Odd s) :
    ceiling s=factor (rankAt (s+1))*factor (rankAt (2*(s-3))) := by
  obtain ⟨np,kp,diff⟩ := rank_pair len odd
  apply Nat.dvd_antisymm
  · apply divisibility
    intro q r prime rp div
    rcases (power_factors prime rp len odd).mp div with h|h
    · exact h.mul_right _
    exact h.mul_left _
  apply (factor_coprime np kp diff).mul_dvd_of_dvd_of_dvd
  · apply divisibility
    exact fun q r prime rp div ↦ (power_factors prime rp len odd).mpr (Or.inl div)
  apply divisibility
  exact fun q r prime rp div ↦ (power_factors prime rp len odd).mpr (Or.inr div)

theorem literal_formula (s d bound : ℕ) (len : 9 ≤ s) (odd : Odd s) :
    (∃ x y : ℕ, bound < x ∧ bound < y ∧ Odd x ∧ Odd y ∧
       1 < orbitGcd x y 0 ∧ (∀ t < s,orbitGcd x y (1+t)=1) ∧
       1 < orbitGcd x y (1+s) ∧ (orbitGcd x y 0).gcd (orbitGcd x y (1+s))=d)
      ↔ d∣factor (rankAt (s+1))*factor (rankAt (2*(s-3))) := by
  rw [← formula len odd]
  exact literal _ _ _ (by omega) (by omega)

theorem maximum_formula (len : 9 ≤ s) (odd : Odd s) (bound : ℕ) :
    IsGreatest {d : ℕ | OccursAbove s d bound}
      (factor (rankAt (s+1))*factor (rankAt (2*(s-3)))) := by
  rw [← formula len odd]
  exact maximum (by omega) (by omega) _

end A351871.GapPisano
