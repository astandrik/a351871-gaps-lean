import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

namespace A351871.WordLift

set_option autoImplicit false

theorem skip_forbidden {n count : ℕ} (more : n < count)
    (bad : Fin n → Fin count → Prop)
    (unique : ∀ i j k, bad i j → bad i k → j = k) :
    ∃ j, ∀ i, ¬bad i j := by
  classical
  by_contra! h
  choose witness hw using h
  have inj : Function.Injective witness := by
    intro x y same
    have right := hw y
    rw [← same] at right
    exact unique _ x y (hw x) right
  have sizes := Fintype.card_le_of_injective witness inj
  simp only [Fintype.card_fin] at sizes
  omega

theorem crt_powers (primes : Finset ℕ) (isPrime : ∀ p ∈ primes, Nat.Prime p)
    (e : ℕ → ℕ) (r : ℕ → ℕ) :
    ∃ a : ℕ, ∀ p ∈ primes, a ≡ r p [MOD p^e p] := by
  have positive (p : ℕ) (mem : p ∈ primes) : p^e p ≠ 0 :=
    pow_ne_zero _ (isPrime p mem).ne_zero
  have cop : (primes : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun p ↦ p^e p)) := by
    intro p hp q hq neq
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (isPrime p hp) (isPrime q hq)).mpr neq)
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset r (fun p ↦ p^e p) primes positive cop
  exact ⟨k, hk⟩

theorem crt_large (primes : Finset ℕ) (isPrime : ∀ p ∈ primes, Nat.Prime p)
    (r : ℕ → ℕ) (minimum : ℕ) :
    ∃ t : ℕ, minimum ≤ t ∧ ∀ p ∈ primes, t ≡ r p [MOD p] := by
  obtain ⟨t, valid⟩ := crt_powers primes isPrime (fun _ ↦ 1) r
  let step := ∏ p ∈ primes, p
  have positive : 0 < step := Finset.prod_pos (fun p h ↦ (isPrime p h).pos)
  refine ⟨t+minimum*step, le_trans (Nat.le_mul_of_pos_right _ positive) (Nat.le_add_left _ _),?_⟩
  intro p hp
  have every : t ≡ r p [MOD p] := by simpa only [pow_one] using valid p hp
  have div : p ∣ step := Finset.dvd_prod_of_mem id hp
  have same : t+minimum*step ≡ t [MOD p] := by
    obtain ⟨k,e⟩ := div
    rw [e, ← Nat.mul_assoc, Nat.mul_comm minimum p, Nat.mul_assoc]
    exact Nat.add_mul_mod_self_left _ _ _
  exact same.trans every

end A351871.WordLift
