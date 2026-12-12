import Gaps.RankSpectrum

/-! Two different lengths sharing a divisor force opposite residues of the actual entry coordinates. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s r h j a b i d : ℕ}

def Across (a b i s d : ℕ) :=
  d∣orbitGcd a b i ∧ (∀ t < s,orbitGcd a b (i+1+t)=1) ∧ d∣orbitGcd a b (i+1+s)

theorem Across.bound (oa : Odd a) (ob : Odd b) (low : 3 ≤ s) (hit : Across a b i s d) :
    d∣ceiling s :=
  (Nat.dvd_gcd hit.1 hit.2.2).trans (upper oa ob (by omega) (by omega) hit.2.1)

theorem part_coprime (near : 9 ≤ s) (odd : Odd s) :
    (factor (rankAt (s+1))).Coprime (factor (rankAt (2*(s-3)))) := by
  obtain ⟨lp,rp,diff⟩ := rank_pair near odd
  exact factor_coprime lp rp diff

theorem Across.negative (low : 9 ≤ s) (os : Odd s) (hit : Across a b i s d)
    (div : d∣factor (rankAt (2*(s-3)))) :
    (d:ℤ)∣((st a b (i+1)).2:ℤ)+2 := by
  let y := ((st a b (i+1)).2:ℤ)
  obtain ⟨prod,_,left,_⟩ := actual_split low os hit.2.1 hit.1 hit.2.2
  have cop := Nat.Coprime.of_dvd_left left (Nat.Coprime.of_dvd_right div (part_coprime low os))
  have one : firstPart d y=1 := cop.eq_one_of_dvd (Nat.gcd_dvd_left _ _)
  rw [one,one_mul] at prod
  exact Int.natCast_dvd.mpr (show d∣(y+2).natAbs from prod ▸
    (show secondPart d y∣(y+2).natAbs from Nat.gcd_dvd_right _ _))

theorem Across.positive (low : 9 ≤ s) (os : Odd s) (hit : Across a b i s d)
    (div : d∣factor (rankAt (s+1))) :
    (d:ℤ)∣((st a b (i+1)).2:ℤ)-1 := by
  let y := ((st a b (i+1)).2:ℤ)
  obtain ⟨prod,_,_,right⟩ := actual_split low os hit.2.1 hit.1 hit.2.2
  have cop := Nat.Coprime.of_dvd_left right
    (Nat.Coprime.of_dvd_right div (part_coprime low os).symm)
  have one : secondPart d y=1 := cop.eq_one_of_dvd (Nat.gcd_dvd_left _ _)
  rw [one,mul_one] at prod
  exact Int.natCast_dvd.mpr (show d∣(y-1).natAbs from prod ▸
    (show firstPart d y∣(y-1).natAbs from Nat.gcd_dvd_right _ _))

theorem two_different (oa : Odd a) (ob : Odd b) (low : 3 ≤ s) (lt : s < t) (large : 1 < d)
    (x : Across a b i s d) (y : Across a b k t d) :
    (11 ≤ s ∧ Odd s ∧ s ≠ 15 ∧ t+7=2*s) ∧ d∣factor (rankAt (t+1)) ∧
      (d:ℤ)∣((st a b (i+1)).2:ℤ)+2 ∧ (d:ℤ)∣((st a b (k+1)).2:ℤ)-1 := by
  obtain ⟨rel,dv⟩ := distinct_bound low lt large (x.bound oa ob low)
    (y.bound oa ob (by omega))
  obtain ⟨hi,odd,ne,eq⟩ := rel
  refine ⟨⟨hi,odd,ne,eq⟩,dv,x.negative (by omega) odd ?_,
    y.positive (by omega) (by rw [Nat.odd_iff];omega) dv⟩
  rw [show 2*(s-3)=t+1 by omega]
  exact dv

end A351871.GapPisano
