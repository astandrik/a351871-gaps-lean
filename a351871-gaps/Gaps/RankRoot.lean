import Gaps.RankProfile

/-! Recover the full modulus of a shared pair from its two possible periods. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p e m n k r t s d : ℕ}

theorem offset_first {z : Point m} (close : (qstep m)^[s] z=seed m) (x : z.1=1) :
    (m:ℤ)∣u s := by
  have eq := (injective m).iterate s ((entry_return m s).trans close.symm)
  rw [entries] at eq
  have eq' : (u s:ZMod m)+1=1 := (congrArg Prod.fst eq).trans x
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (add_eq_right.mp eq')

theorem positive_offset (per : s+1∈fibonacciPairPeriods m) : (m:ℤ)∣u s := by
  have hit := (period_iff.mp per).2
  rw [Function.iterate_succ_apply] at hit
  exact offset_first hit rfl

theorem negative_offset (low : 3 ≤ s)
    (half : (qstep m)^[s-3] (seed m)= -seed m) : (m:ℤ)∣u s := by
  let z : Point m := (1,-1)
  have step : (qstep m)^[3] z= -seed m := by
    simp [qstep,z,seed,Function.iterate_succ_apply']
  refine offset_first (z:=z) ?_ rfl
  rw [show s=s-3+3 by omega,Function.iterate_add_apply,step,step_neg,half,neg_neg]

theorem rank_candidate (pr : p.Prime) (ep : 0 < e) (len : 9 ≤ s) (odd : Odd s) :
    p^e∣ceiling s ↔ 5 ≤ p ∧
      ((Rank p (rankAt (s+1)) ∧ p^e∣Nat.fib (rankAt (s+1))) ∨
      (Rank p (rankAt (2*(s-3))) ∧ p^e∣Nat.fib (rankAt (2*(s-3))))) := by
  have ev : Even (s+1) := by
    obtain ⟨k,h⟩ := odd
    exact ⟨k+1,by omega⟩
  have ev' : Even (2*(s-3)) := ⟨s-3,by omega⟩
  have four : (2*(s-3))%4=0 := by
    obtain ⟨k,h⟩ := odd
    omega
  rw [ceiling_iff (by omega : 0 < s) (by omega)]
  constructor
  · intro ok
    obtain ⟨a,b,k,_,ray⟩ := on_ray_literal ok (by omega)
    obtain ⟨_,_,h,units,j⟩ := ray 0
    have d := power_period (i:=0) pr ep (by omega : 8 ≤ s) odd units
      (dvd_of_eq h.symm) (dvd_of_eq j.symm)
    refine ⟨d.1,?_⟩
    have gt : 2 < p := by have := d.1; omega
    rcases d.2 with z|z
    · exact Or.inl ((rank_power_iff pr gt ep ev).mpr z.2)
    exact Or.inr ((rank_power_iff pr gt ep ev').mpr z.2)
  rintro ⟨big,alt⟩
  have gt : 2 < p := by omega
  have nd : ((p^e:ℕ):ℤ)∣u s ∧ NoEarly p s := by
    rcases alt with a|b
    · obtain ⟨l,r⟩ := (rank_power_iff pr gt ep ev).mp a
      exact ⟨positive_offset r.1,fun t ht ↦ l.2 ht⟩
    obtain ⟨l,r⟩ := (rank_power_iff pr gt ep ev').mp b
    have hi := negative_half pr gt ep r four
    rw [show 2*(s-3)/2=s-3 by omega] at hi
    refine ⟨negative_offset (by omega) hi,?_⟩
    intro t ht
    have lo := l.2 ht
    omega
  refine ⟨(pr.odd_of_ne_two (by omega)).pow,nd.1,?_⟩
  intro q prime dvd
  rw [(Nat.prime_dvd_prime_iff_eq prime pr).mp (prime.dvd_of_dvd_pow dvd)]
  exact nd.2

end A351871.GapPisano
