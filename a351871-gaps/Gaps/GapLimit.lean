import Gaps.GapShape

/-! A computable sharp common-divisor bound, without a prime search.
The exception s=2 is unbounded, and does not use this definition. -/
namespace A351871.GapPisano
open WordLift OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

/-- All forbidden primes, with arbitrary positive multiplicities. -/
def banned : ℕ → ℕ
  | 0 => 2
  | k+1 => banned k * (u (k+1)).natAbs.gcd (v (k+1)).natAbs

def strip (a b : ℕ) := a / a.gcd (b^(a.log2+1))
def ceiling (s : ℕ) := strip (u s).natAbs (banned s)

variable {a b d p s i : ℕ}

theorem banned_iff (pr : p.Prime) (s : ℕ) :
    p∣banned s ↔ p=2 ∨ ∃ t∈fibonacciPairPeriods p, t ≤ s := by
  induction s with
  | zero =>
    rw [banned,Nat.prime_dvd_prime_iff_eq pr Nat.prime_two]
    refine ⟨Or.inl,?_⟩
    rintro (eq|⟨t,hit,lo⟩)
    · exact eq
    have := (period_iff.mp hit).1
    omega
  | succ s ih =>
    rw [banned,pr.dvd_mul,ih,Nat.dvd_gcd_iff,← Int.natCast_dvd,← Int.natCast_dvd]
    constructor
    · rintro ((eq|⟨t,hit,lt⟩)|⟨l,r⟩)
      · exact Or.inl eq
      · exact Or.inr ⟨t,hit,by omega⟩
      exact Or.inr ⟨s+1,period_iff_offsets.mpr ⟨by omega,l,r⟩,le_rfl⟩
    rintro (eq|⟨t,hit,lt⟩)
    · exact Or.inl (Or.inl eq)
    rcases lt.eq_or_lt with same|short
    · subst t
      exact Or.inr (period_iff_offsets.mp hit).2
    exact Or.inl (Or.inr ⟨t,hit,by omega⟩)

theorem clean_iff :
    d.Coprime (banned s) ↔ Odd d ∧ ∀ p : ℕ, Nat.Prime p → p∣d → NoEarly p s := by
  constructor
  · intro cop
    have avoid (q : ℕ) (pr : q.Prime) (div : q∣d) : ¬q∣banned s :=
      pr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left div cop)
    constructor
    · have h : ¬2∣d := fun dvd ↦ avoid 2 Nat.prime_two dvd
        ((banned_iff Nat.prime_two s).mpr (Or.inl rfl))
      exact Nat.odd_iff.mpr (by omega)
    intro q pr dv t hit
    by_contra! h
    exact avoid q pr dv ((banned_iff pr s).mpr (Or.inr ⟨t,hit,h⟩))
  rintro ⟨odd,h⟩
  apply Nat.coprime_of_dvd
  intro q pr dv blocked
  rcases (banned_iff pr s).mp blocked with rfl|⟨t,hit,le⟩
  · have := Nat.odd_iff.mp odd
    omega
  exact le.not_gt (h q pr dv t hit)

/-- The exponent is one more than the bit length minus one, so even
the prime 2 has powers above a. -/
theorem strip_iff (ap : 0 < a) :
    d∣strip a b ↔ d∣a ∧ d.Coprime b := by
  let k := a.log2+1
  let g := a.gcd (b^k)
  let x := a/g
  let y := b^k/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ ap
  have ga : g∣a := Nat.gcd_dvd_left _ _
  have gb : g∣b^k := Nat.gcd_dvd_right _ _
  have xa : g*x=a := Nat.mul_div_cancel' ga
  have yb : g*y=b^k := Nat.mul_div_cancel' gb
  have co : x.Coprime y := Nat.coprime_div_gcd_div_gcd gp
  have clean : x.Coprime b := by
    apply Nat.coprime_of_dvd
    intro q pr div bad
    have left := (Nat.Coprime.of_dvd_left div co).pow_left k
    have power : q^k∣g*y := by rw [yb]; exact pow_dvd_pow_of_dvd bad _
    have bound := Nat.le_of_dvd ap ((left.dvd_of_dvd_mul_right power).trans ga)
    have big : a < 2^k := Nat.lt_log2_self
    exact big.not_ge ((Nat.pow_le_pow_left pr.two_le k).trans bound)
  change d∣x ↔ _
  constructor
  · intro dvd
    exact ⟨dvd.trans (show x∣a from ⟨g,by rw [Nat.mul_comm,xa]⟩),Nat.Coprime.of_dvd_left dvd clean⟩
  rintro ⟨dvd,ok⟩
  exact (Nat.Coprime.of_dvd_right gb (ok.pow_right k)).dvd_of_dvd_mul_left
    (show d∣g*x by rw [xa];exact dvd)

theorem off_nonzero (sp : 0 < s) (other : s ≠ 2) : u s ≠ 0 := by
  by_cases one : s=1
  · subst s;decide +kernel
  by_cases three : s=3
  · subst s;decide +kernel
  have high : 2 ≤ Nat.fib (s-1) := by
    have h := Nat.fib_mono (show 3 ≤ s-1 by omega)
    exact le_trans (show 2 ≤ Nat.fib 3 by decide +kernel) h
  unfold u
  rw [show 1-(s:ℤ)= -((s-1:ℕ):ℤ) by omega,Int.fib_neg_natCast]
  rcases Nat.even_or_odd (s-1+1) with e|e
  · rw [e.neg_one_pow];omega
  rw [e.neg_one_pow];omega

theorem ceiling_iff (sp : 0 < s) (other : s ≠ 2) : d∣ceiling s ↔ Good s d := by
  unfold ceiling Good
  rw [strip_iff (Int.natAbs_pos.mpr (off_nonzero sp other)),clean_iff,Int.natCast_dvd]
  tauto

theorem upper (ha : Odd a) (hb : Odd b) (sp : 0 < s) (other : s ≠ 2)
    (units : ∀ t < s,orbitGcd a b (i+1+t)=1) :
    (orbitGcd a b i).gcd (orbitGcd a b (i+1+s)) ∣ ceiling s :=
  (ceiling_iff sp other).mpr (shared_good ha hb units)

theorem sharp (sp : 0 < s) (other : s ≠ 2) :
    (Shared s d ↔ d∣ceiling s) ∧ (Realizable (word d s) ↔ d∣ceiling s) ∧
    OnRay (word (ceiling s) s) 1 1 := by
  have lim : Good s (ceiling s) := (ceiling_iff sp other).mp (dvd_refl _)
  exact ⟨(shared_iff sp).trans (ceiling_iff sp other).symm,
    (equal_iff sp).trans (ceiling_iff sp other).symm,attain lim sp⟩

end A351871.GapPisano
