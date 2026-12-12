import Gaps.WordDirections

namespace A351871.WordLift

open LargeGcdRefinement
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- A modulus includes every small prime and one spare power of each prime
above its exponent in every prescribed label. -/
structure Covers (m : ℕ) (w : List ℕ) : Prop where
  positive : 0 < m
  even : 2 ∣ m
  small : ∀ p : ℕ, Nat.Prime p → p ≤ w.length → p ∣ m
  labels : ∀ g ∈ w, g ∣ m
  spare : ∀ g ∈ w, ∀ p : ℕ, Nat.Prime p → p ∣ m → g*p ∣ m

theorem content_dvd_cross {p : ℕ} {v h : Point} {k : ℤ}
    (shared : p ∣ content (translate v h k)) : (p : ℤ) ∣ cross v h := by
  obtain ⟨a,b⟩ := content_dvd.mp shared
  have det : (p:ℤ) ∣ cross (translate v h k) h :=
    dvd_sub (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)
  rw [cross_translate,show cross h h = 0 by unfold cross; ring, mul_zero,add_zero] at det
  exact det

theorem divisible_gap {p m t u : ℕ} (prime : Nat.Prime p) (outside : ¬p ∣ m) {v h : Point}
    (primitive : ¬p ∣ content h)
    (first : p ∣ content (translate v h ((m:ℤ)*t)))
    (second : p ∣ content (translate v h ((m:ℤ)*u))) : u ≡ t [MOD p] := by
  obtain ⟨a,b⟩ := content_dvd.mp first
  obtain ⟨c,d⟩ := content_dvd.mp second
  have dx : (p:ℤ) ∣ ((m:ℤ)*((t:ℤ)-u))*h.1 := by
    rw [show (m:ℤ)*((t:ℤ)-u)*h.1 =
      (translate v h ((m:ℤ)*t)).1 - (translate v h ((m:ℤ)*u)).1 by simp only [translate]; ring]
    exact dvd_sub a c
  have dy : (p:ℤ) ∣ ((m:ℤ)*((t:ℤ)-u))*h.2 := by
    rw [show (m:ℤ)*((t:ℤ)-u)*h.2 =
      (translate v h ((m:ℤ)*t)).2 - (translate v h ((m:ℤ)*u)).2 by simp only [translate]; ring]
    exact dvd_sub b d
  have pp := Nat.prime_iff_prime_int.mp prime
  rw [Nat.modEq_iff_dvd]
  by_contra absent
  have notProduct : ¬(p:ℤ) ∣ (m:ℤ)*((t:ℤ)-u) := by
    intro div
    rcases pp.dvd_or_dvd div with left|right
    · exact outside (Int.natCast_dvd_natCast.mp left)
    · exact absent right
  exact primitive (content_dvd.mpr ⟨(pp.dvd_or_dvd dx).resolve_left notProduct,
                                     (pp.dvd_or_dvd dy).resolve_left notProduct⟩)

theorem shared_congruent {p m t u : ℕ} {v h : Point}
    (eq : t ≡ u [MOD p]) (shared : p ∣ content (translate v h ((m:ℤ)*t))) :
    p ∣ content (translate v h ((m:ℤ)*u)) := by
  obtain ⟨a,b⟩ := content_dvd.mp shared
  have delta := dvd_mul_of_dvd_right (Nat.modEq_iff_dvd.mp eq) (m:ℤ)
  apply content_dvd.mpr
  constructor
  · rw [show (translate v h ((m:ℤ)*u)).1 =
      (translate v h ((m:ℤ)*t)).1 + ((m:ℤ)*((u:ℤ)-t))*h.1 by simp only [translate]; ring]
    exact dvd_add a (dvd_mul_of_dvd_left delta h.1)
  · rw [show (translate v h ((m:ℤ)*u)).2 =
      (translate v h ((m:ℤ)*t)).2 + ((m:ℤ)*((u:ℤ)-t))*h.2 by simp only [translate]; ring]
    exact dvd_add b (dvd_mul_of_dvd_left delta h.2)

private theorem avoid_one_prime {m n p : ℕ} (prime : Nat.Prime p)
    (outside : ¬p ∣ m) (large : n < p) (v h : Fin n → Point)
    (primitive : ∀ i, ¬p ∣ content (h i)) :
    ∃ j : ℕ, ∀ i, ¬p ∣ content (translate (v i) (h i) ((m:ℤ)*j)) := by
  let bad (i : Fin n) (j : Fin p) := p ∣ content (translate (v i) (h i) ((m:ℤ)*j.val))
  have unique (i : Fin n) (j k : Fin p) (left : bad i j) (right : bad i k) : j = k :=
    Fin.ext ((divisible_gap prime outside (primitive i) right left).eq_of_lt_of_lt j.isLt k.isLt)
  obtain ⟨r,good⟩ := skip_forbidden large bad unique
  exact ⟨r.val,good⟩

/-- For each exterior prime there are at most n excluded residues. Only
prime divisors of the n nonzero determinants need CRT constraints. -/
theorem avoid_exterior (m n : ℕ) (v h : Fin n → Point)
    (small : ∀ p : ℕ, Nat.Prime p → p ≤ n → p ∣ m)
    (primitive : ∀ p : ℕ, Nat.Prime p → ¬p ∣ m → ∀ i, ¬p ∣ content (h i))
    (nz : ∀ i, cross (v i) (h i) ≠ 0) (minimum : ℕ) :
    ∃ t : ℕ, minimum ≤ t ∧ ∀ i, ∀ p : ℕ, Nat.Prime p →
      p ∣ content (translate (v i) (h i) ((m:ℤ)*t)) → p ∣ m := by
  classical
  let D := ∏ i, (cross (v i) (h i)).natAbs
  have pos : 0 < D := Finset.prod_pos fun i _ ↦ Int.natAbs_pos.mpr (nz i)
  let primes := D.primeFactors.filter (fun p ↦ ¬p ∣ m)
  have specs (p : ℕ) (mem : p ∈ primes) : Nat.Prime p ∧ ¬p ∣ m := by
    obtain ⟨inside,outside⟩ := Finset.mem_filter.mp mem
    exact ⟨Nat.prime_of_mem_primeFactors inside,outside⟩
  have existsGood (p : ℕ) (mem : p ∈ primes) :
      ∃ j : ℕ, ∀ i, ¬p ∣ content (translate (v i) (h i) ((m:ℤ)*j)) := by
    obtain ⟨prime,outside⟩ := specs p mem
    have large : n < p := lt_of_not_ge (fun le ↦ outside (small p prime le))
    exact avoid_one_prime prime outside large v h (primitive p prime outside)
  choose! adjust good using existsGood
  obtain ⟨t,high,plan⟩ := crt_large primes (fun p h ↦ (specs p h).1) adjust minimum
  refine ⟨t,high,?_⟩
  intro i p prime divides
  by_contra outside
  have det := content_dvd_cross divides
  have nat : p ∣ (cross (v i) (h i)).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr det
  have product : p ∣ D := nat.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have mem : p ∈ primes := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨prime,product,pos.ne'⟩,outside⟩
  exact good p mem i (shared_congruent (plan p mem) divides)

theorem exact_content {m w} (cover : Covers m w) {g d : ℕ} (mem : g ∈ w)
    (info : m.gcd d = m.gcd g)
    (all : ∀ p : ℕ, Nat.Prime p → p ∣ d → p ∣ m) : d = g := by
  have gm := cover.labels _ mem
  rw [Nat.gcd_eq_right gm] at info
  have gd : g ∣ d := info ▸ Nat.gcd_dvd_right m d
  have gp : 0 < g := Nat.pos_of_dvd_of_pos gm cover.positive
  by_cases one : d/g = 1
  · exact (Nat.mul_div_cancel' gd).symm.trans (by rw [one,mul_one])
  obtain ⟨p,prime,div⟩ := Nat.exists_prime_and_dvd one
  have pd := (Nat.dvd_div_iff_mul_dvd gd).mp div
  have pm := all p prime ((dvd_mul_left p g).trans pd)
  have common := Nat.dvd_gcd (cover.spare g mem p prime pm) pd
  rw [info] at common
  have impossible := Nat.le_of_dvd gp common
  exact False.elim ((lt_mul_of_one_lt_right gp prime.one_lt).not_ge impossible)

end A351871.WordLift
