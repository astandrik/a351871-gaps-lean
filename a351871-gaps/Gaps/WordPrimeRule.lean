import Gaps.WordLiftAudit

namespace A351871.WordLift

open LargeGcdRefinement OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem clipped {p d k e : ℕ} (prime : Nat.Prime p) (room : e < k) :
    (p^k).gcd d = p^e ↔ p^e ∣ d ∧ ¬p^(e+1) ∣ d := by
  constructor
  · intro eq
    refine ⟨eq ▸ Nat.gcd_dvd_right (p^k) d,?_⟩
    intro div
    have bigger := Nat.dvd_gcd (Nat.pow_dvd_pow p room) div
    rw [eq] at bigger
    have bound := Nat.le_of_dvd (show 0 < p^e from pow_pos prime.pos _) bigger
    rw [pow_succ] at bound
    exact (lt_mul_of_one_lt_right (pow_pos prime.pos _) prime.one_lt).not_ge bound
  · rintro ⟨low,high⟩
    have le := Nat.dvd_gcd (Nat.pow_dvd_pow p room.le) low
    refine Nat.dvd_antisymm ?_ le
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow prime).mp (Nat.gcd_dvd_left (p^k) d)
    have back : p^j ∣ d := hj ▸ Nat.gcd_dvd_right (p^k) d
    have small : j ≤ e := le_of_not_gt fun lt ↦ high ((Nat.pow_dvd_pow p lt).trans back)
    rw [hj]
    exact Nat.pow_dvd_pow p small

private theorem step_content (m g : ℕ) (s : Point) :
    m ∣ content (backwardStep g s) ↔
      (m : ℤ) ∣ s.1 ∧ (m : ℤ) ∣ (g : ℤ)*(s.2-g) := by
  rw [content_dvd]
  change ((m:ℤ) ∣ (g:ℤ)*s.2 - s.1 - (g:ℤ)^2 ∧ (m:ℤ) ∣ s.1) ↔ _
  rw [show (g:ℤ)*s.2-s.1-(g:ℤ)^2=(g:ℤ)*(s.2-g)-s.1 by ring]
  constructor
  · rintro ⟨x,y⟩
    exact ⟨y,by simpa only [sub_add_cancel] using dvd_add x y⟩
  · rintro ⟨y,prod⟩
    exact ⟨dvd_sub prod y,y⟩

/-- Literal primitive-pair test at the prime power in note 2392298. -/
theorem local_step_iff {p g k : ℕ} (prime : Nat.Prime p) (ng : g ≠ 0)
    (room : g.factorization p < k) (s : Point) :
    let d := p^(g.factorization p)
    (p^k).gcd (content (backwardStep g s)) = (p^k).gcd g ↔
      (d:ℤ) ∣ s.1 ∧ ¬ (((p*d:ℕ):ℤ) ∣ s.1 ∧ (p:ℤ) ∣ s.2-g) := by
  let e := g.factorization p
  let d := p^e
  have div : d ∣ g := (prime.pow_dvd_iff_le_factorization ng).mpr le_rfl
  have no : ¬p^(e+1) ∣ g := fun h ↦
    (Nat.not_succ_le_self e) ((prime.pow_dvd_iff_le_factorization ng).mp h)
  have fixed : (p^k).gcd g = p^e := (clipped prime room).mpr ⟨div,no⟩
  obtain ⟨a,ga⟩ := div
  have low : (d:ℤ) ∣ (g:ℤ)*(s.2-g) :=
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (show d ∣ g from ⟨a,ga⟩)) _
  have avoid : ¬ (p:ℤ) ∣ (a:ℤ) := by
    intro h
    apply no
    rw [pow_succ]
    conv => rhs; rw [ga]
    exact Nat.mul_dvd_mul (dvd_refl _) (Int.natCast_dvd_natCast.mp h)
  have high : (((d*p:ℕ):ℤ) ∣ (g:ℤ)*(s.2-g)) ↔ (p:ℤ) ∣ s.2-g := by
    have dpos : 0 < d := pow_pos prime.pos _
    have cast : (g:ℤ) = (d:ℤ)*a := by exact_mod_cast ga
    rw [Nat.cast_mul]
    conv => lhs; rhs; lhs; rw [cast]
    rw [mul_assoc, mul_dvd_mul_iff_left (by exact_mod_cast dpos.ne' : (d:ℤ) ≠ 0)]
    exact ⟨fun h ↦ ((Nat.prime_iff_prime_int.mp prime).dvd_or_dvd h).resolve_left avoid,
      fun h ↦ dvd_mul_of_dvd_right h _⟩
  change _ ↔ (d:ℤ) ∣ s.1 ∧ ¬ (((p*d:ℕ):ℤ) ∣ s.1 ∧ (p:ℤ) ∣ s.2-g)
  rw [fixed,clipped prime room,pow_succ,step_content,step_content]
  change ((d:ℤ) ∣ s.1 ∧ (d:ℤ) ∣ (g:ℤ)*(s.2-g)) ∧
    ¬ (((d*p:ℕ):ℤ) ∣ s.1 ∧ ((d*p:ℕ):ℤ) ∣ (g:ℤ)*(s.2-g)) ↔ _
  rw [high,Nat.mul_comm p d]
  simp only [low, and_true]

end A351871.WordLift
