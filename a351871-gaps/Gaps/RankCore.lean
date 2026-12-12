import Gaps.GapLiteral

/-! Ranks of apparition and exact Fibonacci periods on the seed. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p e m n k r t s d : ℕ}

def Rank (m n : ℕ) := 0 < n ∧ m∣Nat.fib n ∧ ∀ t : ℕ, 0 < t → m∣Nat.fib t → n ≤ t

def periodAt (n : ℕ) := if n%2=1 then 4*n else if n%4=0 then 2*n else n

def rankAt (t : ℕ) := if t%4=2 then t else if t%8=4 then t/4 else t/2

theorem inverse (n : ℕ) : rankAt (periodAt n)=n := by
  unfold rankAt periodAt
  split_ifs <;> omega

theorem forward (ev : Even t) : periodAt (rankAt t)=t := by
  unfold rankAt periodAt
  obtain ⟨k,kp⟩ := ev
  split_ifs <;> omega

theorem Rank.unique (a : Rank m n) (b : Rank m k) : n=k :=
  le_antisymm (a.2.2 _ b.1 b.2.1) (b.2.2 _ a.1 a.2.1)

theorem Rank.lift (first : Rank p n) (ep : 0 < e) (d : p^e∣Nat.fib n) :
    Rank (p^e) n :=
  ⟨first.1,d,fun k h div ↦ first.2.2 k h ((dvd_pow_self p ep.ne').trans div)⟩

theorem Rank.divides (first : Rank m n) (dv : m∣Nat.fib t) : n∣t := by
  have lg : n ≤ n.gcd t := first.2.2 _ (Nat.gcd_pos_of_pos_left _ first.1)
    (by rw [Nat.fib_gcd];exact Nat.dvd_gcd first.2.1 dv)
  exact Nat.gcd_eq_left_iff_dvd.mp (le_antisymm (Nat.le_of_dvd first.1
    (Nat.gcd_dvd_left n t)) lg)

theorem fi_mod_of_period (per : t∈fibonacciPairPeriods m) : m∣Nat.fib t := by
  obtain ⟨_,x,y⟩ := per
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.fib_add_two,Nat.cast_add,x] at y
  exact add_eq_right.mp y

theorem has_rank (per : t∈fibonacciPairPeriods m) : ∃ n, Rank m n := by
  have ex : ∃ t, 0 < t ∧ m∣Nat.fib t :=
    ⟨t,(period_iff.mp per).1,fi_mod_of_period per⟩
  have spec := Nat.find_spec ex
  exact ⟨Nat.find ex,spec.1,spec.2,fun j pos div ↦ Nat.find_min' ex ⟨pos,div⟩⟩

theorem cassini (m n : ℕ) :
    (Nat.fib (n+1):ZMod m)^2 - (Nat.fib n:ZMod m)*Nat.fib (n+1)
      - (Nat.fib n:ZMod m)^2=(-1:ZMod m)^n := by
  induction n with
  | zero => simp [Nat.fib]
  | succ n ih =>
    rw [Nat.fib_add_two, Nat.cast_add, pow_succ]
    linear_combination -ih

theorem seed_fib (zero : m∣Nat.fib n) :
    (qstep m)^[n] (seed m)=((Nat.fib (n+1):ZMod m),(Nat.fib (n+1):ZMod m)) := by
  rw [seed_evaluation,Nat.fib_add_two,Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).mpr zero,zero_add]

theorem seed_fib_double (zero : m∣Nat.fib n) :
    (qstep m)^[2*n] (seed m)=((-1:ZMod m)^n,(-1:ZMod m)^n) := by
  have c := cassini m n
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr zero
  rw [z,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero,sub_zero] at c
  rw [seed_fib (show m∣Nat.fib (2*n) by rw [Nat.fib_two_mul];exact zero.mul_right _),
    Nat.fib_two_mul_add_one,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,z,
    zero_pow (by decide : 2 ≠ 0),add_zero,c]

end A351871.GapPisano
