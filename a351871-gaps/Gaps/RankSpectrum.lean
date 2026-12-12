import Gaps.RankOverlap

/-! An exact arithmetic overlap test at every pair of unequal lengths at least three. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s r h j a b i d : ℕ}

def Related (s t : ℕ) := 11 ≤ s ∧ Odd s ∧ s ≠ 15 ∧ t+7=2*s

theorem overlap_controls :
    factor (rankAt 12)=1 ∧ factor (rankAt 16)=7 ∧
      factor (rankAt 20)=5 ∧ factor (rankAt 24)=1 := by
  decide +kernel

theorem overlap_small (low : 3 ≤ s) (lt : s < t) (small : s < 9) :
    (ceiling s).gcd (ceiling t)=1 := by
  rcases small_ceiling low small with hi|⟨rfl,z⟩
  · rw [hi,Nat.gcd_one_left]
  rw [z,show (9:ℕ)=3^2 by decide]
  exact ((no_three (by omega : 8 ≤ t)).symm.pow_left 2).gcd_eq_one

theorem overlap_iff (low : 3 ≤ s) (lt : s < t) :
    (ceiling s).gcd (ceiling t)=
      if 11 ≤ s ∧ Odd s ∧ s ≠ 15 ∧ t+7=2*s then factor (rankAt (t+1)) else 1 := by
  by_cases small : s < 9
  · rw [overlap_small low lt small,if_neg (by omega)]
  rcases Nat.even_or_odd s with even|odd
  · have no : ¬Odd s := by
      rw [Nat.even_iff] at even
      rw [Nat.odd_iff]
      omega
    rw [even_floor (by omega) even,Nat.gcd_one_left,if_neg (fun h ↦ no h.2.1)]
  rcases Nat.even_or_odd t with even|other
  · have diff : t+7 ≠ 2*s := by rw [Nat.even_iff] at even;omega
    rw [even_floor (by omega) even,Nat.gcd_one_right,if_neg (by omega)]
  rw [overlap_long (by omega) lt odd other]
  by_cases rel : t+7=2*s
  · rw [if_pos rel]
    by_cases nine : s=9
    · rw [if_neg (by omega),show t+1=12 by omega]
      exact overlap_controls.1
    by_cases fifteen : s=15
    · rw [if_neg (by omega),show t+1=24 by omega]
      exact overlap_controls.2.2.2
    have le : 11 ≤ s := by rw [Nat.odd_iff] at odd;omega
    rw [if_pos ⟨le,odd,fifteen,rel⟩]
  rw [if_neg rel,if_neg (by omega)]

theorem distinct_bound (low : 3 ≤ s) (lt : s < t) (large : 1 < d)
    (left : d∣ceiling s) (right : d∣ceiling t) :
    Related s t ∧ d∣factor (rankAt (t+1)) := by
  have div := Nat.dvd_gcd left right
  rw [overlap_iff low lt] at div
  split at div
  · rename_i h
    exact ⟨h,div⟩
  have := Nat.dvd_one.mp div
  omega

theorem at_most_two (low : 3 ≤ s) (first : s < t) (second : t < r)
    (a : d∣ceiling s) (b : d∣ceiling t) (c : d∣ceiling r) : d=1 := by
  have pos := ((ceiling_iff (by omega : 0 < s) (by omega)).mp a).1.pos
  by_contra neq
  have one := (distinct_bound low first (by omega : 1 < d) a b).1.2.2.2
  have two := (distinct_bound low (first.trans second) (by omega : 1 < d) a c).1.2.2.2
  omega

end A351871.GapPisano
