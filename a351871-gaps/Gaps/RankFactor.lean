import Gaps.RankRoot

/-! Primitive Fibonacci factors with the full multiplicity of each prime at its first rank. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p e m n k r t s d : ℕ}

def prior : ℕ → ℕ
  | 0 => 6
  | n+1 => prior n * Nat.fib (n+1)

def factor (n : ℕ) := strip (Nat.fib n) (prior (n-1))

theorem prime_six (pr : p.Prime) : p∣6 ↔ p < 5 := by
  rw [show (6:ℕ)=2*3 by decide,pr.dvd_mul,Nat.prime_dvd_prime_iff_eq pr Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq pr Nat.prime_three]
  have low := pr.two_le
  have n4 : p ≠ 4 := fun eq ↦ (by decide : ¬Nat.Prime 4) (eq ▸ pr)
  omega

theorem prior_iff (pr : p.Prime) (n : ℕ) :
    p∣prior n ↔ p < 5 ∨ ∃ k,0 < k ∧ k ≤ n ∧ p∣Nat.fib k := by
  induction n with
  | zero =>
    rw [prior,prime_six pr]
    exact ⟨Or.inl,by rintro (z|⟨k,_,_,_⟩) <;> omega⟩
  | succ n ih =>
    rw [prior,pr.dvd_mul,ih]
    constructor
    · rintro ((z|⟨k,kp,b,dv⟩)|dv)
      · exact Or.inl z
      · exact Or.inr ⟨k,kp,by omega,dv⟩
      exact Or.inr ⟨n+1,by omega,le_rfl,dv⟩
    rintro (z|⟨k,kp,b,dv⟩)
    · exact Or.inl (Or.inl z)
    rcases b.eq_or_lt with rfl|lt
    · exact Or.inr dv
    exact Or.inl (Or.inr ⟨k,kp,by omega,dv⟩)

theorem factor_iff (pr : p.Prime) (ep : 0 < e) (np : 0 < n) :
    p^e∣factor n ↔ 5 ≤ p ∧ Rank p n ∧ p^e∣Nat.fib n := by
  rw [factor,strip_iff (Nat.fib_pos.mpr np)]
  constructor
  · rintro ⟨d,c⟩
    have low := dvd_pow_self p ep.ne'
    have h := pr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left low c)
    rw [prior_iff pr] at h
    refine ⟨le_of_not_gt (fun z ↦ h (Or.inl z)),⟨np,low.trans d,?_⟩,d⟩
    intro k kp kd
    by_contra! hlt
    exact h (Or.inr ⟨k,kp,by omega,kd⟩)
  rintro ⟨large,first,dv⟩
  refine ⟨dv,Nat.Coprime.pow_left e (pr.coprime_iff_not_dvd.mpr ?_)⟩
  rw [prior_iff pr]
  rintro (lt|⟨k,kp,small,kk⟩)
  · omega
  have := first.2.2 k kp kk
  omega

theorem factor_coprime (np : 0 < n) (kp : 0 < k) (ne : n ≠ k) :
    (factor n).Coprime (factor k) := by
  apply Nat.coprime_of_dvd
  intro q prime left right
  have l := (factor_iff prime (by decide : 0 < 1) np).mp (by rwa [pow_one])
  have r := (factor_iff prime (by decide : 0 < 1) kp).mp (by rwa [pow_one])
  exact ne (l.2.1.unique r.2.1)

theorem divisibility (f g : ℕ)
    (test : ∀ p e : ℕ, Nat.Prime p → 0 < e → p^e∣f → p^e∣g) :
    f∣g := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q exponent prime div
  cases exponent with
  | zero => rw [pow_zero];exact one_dvd _
  | succ e => exact test q _ prime (by omega) div

end A351871.GapPisano
