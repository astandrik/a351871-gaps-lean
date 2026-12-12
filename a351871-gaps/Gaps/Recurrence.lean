import Mathlib

/-!
# OEIS A351871: a(n) = gcd(a(n-1), a(n-2)) + (a(n-1) + a(n-2))/gcd(a(n-1), a(n-2))

Source: https://oeis.org/A351871
Credit: Sudharsan Rajendiran

This extract keeps the state and term definitions only.
The conjecture is not assumed.
-/

namespace OMA.S_oeis_a351871

/-- The pair of consecutive terms `(a(k+1), a(k+2))` for initial terms `x, y`. -/
def st (x y : ℕ) : ℕ → ℕ × ℕ
  | 0 => (x, y)
  | k + 1 =>
    ((st x y k).2,
      Nat.gcd (st x y k).1 (st x y k).2 + ((st x y k).1 + (st x y k).2) / Nat.gcd (st x y k).1 (st x y k).2)

/-- `term x y k = a(k+1)`. -/
def term (x y k : ℕ) : ℕ := (st x y k).1

end OMA.S_oeis_a351871
