import Gaps.RankCore

/-! For an odd prime power the even rank lands at a determined sign. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p e m n k r t s d : ℕ}

theorem power_lucas (pr : p.Prime) (gt : 2 < p) (first : Rank (p^e) (2*r)) :
    p^e∣2*Nat.fib (r+1)-Nat.fib r := by
  have large := first.1
  have lower : Nat.fib r ≤ 2*Nat.fib (r+1) := by
    have := Nat.fib_le_fib_succ (n:=r)
    omega
  have div := first.2.1
  rw [Nat.fib_two_mul] at div
  by_cases fp : p∣Nat.fib r
  · have nt : p∣2*Nat.fib (r+1)-Nat.fib r := by
      by_contra nf
      have small := ((pr.coprime_iff_not_dvd.mpr nf).pow_left e).dvd_of_dvd_mul_right div
      have := first.2.2 _ (by omega) small
      omega
    have both : p∣2*Nat.fib (r+1) :=
      by simpa only [Nat.sub_add_cancel lower] using dvd_add nt fp
    rcases pr.dvd_mul.mp both with d|d
    · have := Nat.le_of_dvd (by decide : 0 < 2) d
      omega
    have one := (Nat.Coprime.of_dvd_left fp (Nat.fib_coprime_fib_succ r)).eq_one_of_dvd d
    omega
  exact ((pr.coprime_iff_not_dvd.mpr fp).pow_left e).dvd_of_dvd_mul_left div

theorem even_sign (pr : p.Prime) (gt : 2 < p) (first : Rank (p^e) (2*r)) :
    (qstep (p^e))^[2*r] (seed (p^e))=
      (-((-1:ZMod (p^e))^r),-((-1:ZMod (p^e))^r)) := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr (power_lucas pr gt first)
  have lower : Nat.fib r ≤ 2*Nat.fib (r+1) := by
    have := Nat.fib_le_fib_succ (n:=r)
    omega
  rw [Nat.cast_sub lower,Nat.cast_mul,Nat.cast_ofNat] at z
  have eq : (Nat.fib (2*r+1):ZMod (p^e))= -((-1:ZMod (p^e))^r) := by
    rw [Nat.fib_two_mul_add_one,Nat.cast_add,Nat.cast_pow,Nat.cast_pow]
    linear_combination (Nat.fib (r+1):ZMod (p^e)) * z - cassini (p^e) r
  rw [seed_fib first.2.1,eq]

theorem seed_ne_neg (gt : 2 < m) : seed m ≠ -seed m := by
  intro h
  have eq : (1:ZMod m) = -1 := congrArg Prod.fst h
  have two : ((2:ℕ):ZMod m)=0 := by
    rw [Nat.cast_ofNat]
    linear_combination eq
  have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp two)
  omega

theorem Rank.minimum (first : Rank m n) (per : t∈fibonacciPairPeriods m) : n ≤ t :=
  first.2.2 t (period_iff.mp per).1 (fi_mod_of_period per)

theorem Rank.odd_period (gt : 2 < m) (first : Rank m n) (odd : Odd n) :
    IsLeast (fibonacciPairPeriods m) (2*(2*n)) ∧
      (qstep m)^[2*n] (seed m)= -seed m := by
  have hit := seed_fib_double first.2.1
  rw [odd.neg_one_pow] at hit
  change (qstep m)^[2*n] (seed m)= -seed m at hit
  have npos := first.1
  refine ⟨first_negative (by omega) hit ?_,hit⟩
  intro t per
  have h := (period_iff.mp per).2
  have tp := (period_iff.mp per).1
  by_contra! hi
  rcases hi.eq_or_lt with eq|lt
  · rw [eq,hit] at h
    exact seed_ne_neg gt h.symm
  have eq := Nat.eq_of_dvd_of_lt_two_mul tp.ne' (first.divides (fi_mod_of_period per)) lt
  rw [eq] at h
  rw [two_mul,Function.iterate_add_apply,h,h] at hit
  exact seed_ne_neg gt hit

theorem Rank.neg_period (gt : 2 < m) (first : Rank m n)
    (hit : (qstep m)^[n] (seed m)= -seed m) :
    IsLeast (fibonacciPairPeriods m) (2*n) := by
  apply first_negative first.1 hit
  intro t per
  refine lt_of_le_of_ne (first.minimum per) ?_
  intro eq
  subst t
  exact seed_ne_neg gt ((period_iff.mp per).2.symm.trans hit)

end A351871.GapPisano
