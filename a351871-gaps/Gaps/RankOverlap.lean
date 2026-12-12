import Gaps.RankSplit
import Gaps.GapAll

/-! The common primitive rank is forced by the length of the two gaps. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s r h j a b i d : ℕ}

theorem different_ranks {x y : ℕ} (a : Even x) (b : Even y) (ne : x ≠ y) :
    rankAt x ≠ rankAt y := by
  intro eq
  have xh := forward a
  have yh := forward b
  rw [eq,yh] at xh
  exact ne xh.symm

theorem overlap_long (low : 9 ≤ s) (lt : s < t) (os : Odd s) (ot : Odd t) :
    (ceiling s).gcd (ceiling t)=
      if t+7=2*s then factor (rankAt (t+1)) else 1 := by
  have ev1 : Even (s+1) := by
    obtain ⟨k,h⟩ := os
    exact ⟨k+1,by omega⟩
  have ev2 : Even (t+1) := by
    obtain ⟨k,h⟩ := ot
    exact ⟨k+1,by omega⟩
  have ev3 : Even (2*(s-3)) := ⟨s-3,by omega⟩
  have ev4 : Even (2*(t-3)) := ⟨t-3,by omega⟩
  have high : 9 ≤ t := by omega
  obtain ⟨x,y,_⟩ := rank_pair low os
  obtain ⟨u,v,_⟩ := rank_pair high ot
  have xu := factor_coprime x u (different_ranks ev1 ev2 (by omega))
  have xv := factor_coprime x v (different_ranks ev1 ev4 (by omega))
  have yv := factor_coprime y v (different_ranks ev3 ev4 (by omega))
  rw [formula low os,formula high ot,(xu.mul_right xv).gcd_mul_left_cancel,
    Nat.gcd_comm,yv.symm.gcd_mul_right_cancel]
  split
  · rw [show 2*(s-3)=t+1 by omega,Nat.gcd_self]
  exact (factor_coprime u y (different_ranks ev2 ev3 (by omega))).gcd_eq_one

theorem small_ceiling (low : 3 ≤ s) (lt : s < 9) :
    ceiling s=1 ∨ (s=7 ∧ ceiling s=9) := by
  have c := controls.2
  rcases (show s=3 ∨ s=5 ∨ s=7 ∨ (4 ≤ s ∧ Even s) by
    rw [Nat.even_iff];omega) with rfl|rfl|rfl|⟨le,ev⟩
  · exact Or.inl c.1
  · exact Or.inl c.2.1
  · exact Or.inr ⟨rfl,c.2.2.1⟩
  exact Or.inl (even_floor le ev)

theorem no_three (low : 8 ≤ s) : (ceiling s).Coprime 3 := by
  have c := (ceiling_iff (by omega : 0 < s) (by omega)).mp (dvd_refl _)
  apply Nat.Coprime.symm
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro dv
  have h := terminal_large Nat.prime_three low (c.2.2 _ Nat.prime_three dv)
  omega

end A351871.GapPisano
