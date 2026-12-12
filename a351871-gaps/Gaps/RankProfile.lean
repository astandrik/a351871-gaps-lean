import Gaps.RankHalf

/-! The exact period formula for every odd prime power. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p e m n k r t s d : ℕ}

theorem power_gt (pr : p.Prime) (gt : 2 < p) (ep : 0 < e) : 2 < p^e :=
  lt_of_lt_of_le gt (Nat.le_of_dvd (pow_pos pr.pos e) (dvd_pow_self p ep.ne'))

theorem Rank.profile (pr : p.Prime) (gt : 2 < p) (ep : 0 < e) (first : Rank (p^e) n) :
    IsLeast (fibonacciPairPeriods (p^e)) (periodAt n) ∧
    ((periodAt n)%4=0 →
      (qstep (p^e))^[(periodAt n)/2] (seed (p^e))= -seed (p^e)) := by
  have large := power_gt pr gt ep
  rcases Nat.even_or_odd n with even|odd
  · obtain ⟨r,rfl⟩ := even
    rw [← two_mul] at first ⊢
    have hit := even_sign pr gt first
    rcases Nat.even_or_odd r with even|odd
    · have eq : periodAt (2*r)=2*(2*r) := by
        obtain ⟨k,h⟩ := even
        unfold periodAt
        split_ifs <;> omega
      rw [even.neg_one_pow] at hit
      change (qstep (p^e))^[2*r] (seed (p^e))= -seed (p^e) at hit
      rw [eq,show 2*(2*r)/2=2*r by omega]
      exact ⟨first.neg_period large hit,fun _ ↦ hit⟩
    have eq : periodAt (2*r)=2*r ∧ (2*r)%4 ≠ 0 := by
      obtain ⟨k,h⟩ := odd
      unfold periodAt
      split_ifs <;> omega
    rw [odd.neg_one_pow,neg_neg] at hit
    rw [eq.1]
    exact ⟨⟨period_iff.mpr ⟨first.1,hit⟩,fun _ h ↦ first.minimum h⟩,
      fun h ↦ False.elim (eq.2 h)⟩
  have eq : periodAt n=2*(2*n) := by
    rw [periodAt,if_pos (Nat.odd_iff.mp odd)]
    omega
  rw [eq,show 2*(2*n)/2=2*n by omega]
  have res := first.odd_period large odd
  exact ⟨res.1,fun _ ↦ res.2⟩

theorem rank_of_period (pr : p.Prime) (gt : 2 < p) (ep : 0 < e)
    (per : IsLeast (fibonacciPairPeriods (p^e)) t) :
    Rank (p^e) (rankAt t) := by
  obtain ⟨n,first⟩ := has_rank per.1
  have eq := per.unique (first.profile pr gt ep).1
  rw [eq,inverse]
  exact first

theorem rank_iff_period (pr : p.Prime) (gt : 2 < p) (ep : 0 < e) (ev : Even t) :
    Rank (p^e) (rankAt t) ↔ IsLeast (fibonacciPairPeriods (p^e)) t := by
  refine ⟨fun h ↦ ?_,rank_of_period pr gt ep⟩
  have proof := (h.profile pr gt ep).1
  rw [forward ev] at proof
  exact proof

theorem rank_iff_prime_period (pr : p.Prime) (gt : 2 < p) (ev : Even t) :
    Rank p (rankAt t) ↔ IsLeast (fibonacciPairPeriods p) t := by
  simpa only [pow_one] using rank_iff_period pr gt (by decide : 0 < 1) ev

theorem negative_half (pr : p.Prime) (gt : 2 < p) (ep : 0 < e)
    (per : IsLeast (fibonacciPairPeriods (p^e)) t) (four : t%4=0) :
    (qstep (p^e))^[t/2] (seed (p^e))= -seed (p^e) := by
  obtain ⟨n,first⟩ := has_rank per.1
  obtain ⟨r,half⟩ := first.profile pr gt ep
  have eq := r.unique per
  rw [eq] at half
  exact half four

theorem rank_power_iff (pr : p.Prime) (gt : 2 < p) (ep : 0 < e) (ev : Even t) :
    (Rank p (rankAt t) ∧ p^e∣Nat.fib (rankAt t)) ↔
      (IsLeast (fibonacciPairPeriods p) t ∧ IsLeast (fibonacciPairPeriods (p^e)) t) := by
  rw [← rank_iff_period pr gt ep ev,← rank_iff_prime_period pr gt ev]
  exact ⟨fun h ↦ ⟨h.1,h.1.lift ep h.2⟩,fun h ↦ ⟨h.1,h.2.2.1⟩⟩

end A351871.GapPisano
