import Gaps.WordLifting

/-! Exact prime-by-prime criterion for finite odd words. Only primes at most
max(n,2) and prime divisors of the word enter. A common starting pair is not
assumed for these local checks. -/

namespace A351871.WordLift

open LargeGcdRefinement OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 1500000

def base (w : List ℕ) := 2*w.length.factorial*w.prod
def testPrimes (w : List ℕ) := (base w).primeFactors
def depth (w : List ℕ) (p : ℕ) := w.toFinset.sup (fun g ↦ g.factorization p) + 1
def modulus (w : List ℕ) (p : ℕ) := p^depth w p

def LocalTests (w : List ℕ) : Prop :=
  ∀ p ∈ testPrimes w, ∃ x y : ℕ, (p = 2 → Odd x ∧ Odd y) ∧
    Signs (modulus w p) w (x,y)

theorem base_pos {w : List ℕ} (labels : OddLabels w) : 0 < base w := by
  have positive : 0 < w.prod := by
    induction w with
    | nil => decide
    | cons h t ih =>
      rw [List.prod_cons]
      exact Nat.mul_pos (labels h (by simp)).pos (ih (fun g mem ↦ labels g (by simp [mem])))
  exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos _)) positive

theorem mem_testPrimes {w : List ℕ} (labels : OddLabels w) (p : ℕ) :
    p ∈ testPrimes w ↔ Nat.Prime p ∧ (p ≤ max w.length 2 ∨ p ∣ w.prod) := by
  rw [testPrimes, Nat.mem_primeFactors]
  have good := base_pos labels
  constructor
  · rintro ⟨prime,div,_⟩
    refine ⟨prime,?_⟩
    unfold base at div
    rw [prime.dvd_mul,prime.dvd_mul,prime.dvd_factorial,
      Nat.prime_dvd_prime_iff_eq prime Nat.prime_two] at div
    omega
  · rintro ⟨prime,which⟩
    refine ⟨prime,?_,good.ne'⟩
    unfold base
    rw [prime.dvd_mul,prime.dvd_mul,prime.dvd_factorial,
      Nat.prime_dvd_prime_iff_eq prime Nat.prime_two]
    have := prime.two_le
    omega

theorem base_covers {w : List ℕ} (labels : OddLabels w) : Covers (base w * base w) w := by
  have pos := base_pos labels
  have inside (g : ℕ) (mem : g ∈ w) : g ∣ base w :=
    dvd_mul_of_dvd_right (List.dvd_prod mem) _
  refine ⟨Nat.mul_pos pos pos, ?_, ?_, fun g h ↦ dvd_mul_of_dvd_left (inside _ h) _, ?_⟩
  · have two : 2 ∣ base w := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact dvd_mul_of_dvd_left two _
  · intro p prime under
    have div : p ∣ base w :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (prime.dvd_factorial.mpr under) _) _
    exact dvd_mul_of_dvd_left div _
  · intro g mem p prime div
    exact Nat.mul_dvd_mul (inside g mem) ((prime.dvd_mul.mp div).elim id id)

theorem depth_above {w : List ℕ} {g : ℕ} (mem : g ∈ w) (p : ℕ) :
    g.factorization p < depth w p :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun a : ℕ ↦ a.factorization p) (List.mem_toFinset.mpr mem))

theorem prime_depth_dvd {w : List ℕ} {p : ℕ} (_prime : Nat.Prime p) : p ∣ modulus w p := by
  unfold modulus depth
  exact dvd_pow_self p (Nat.succ_ne_zero _)

theorem read_exponent {p e d g : ℕ} (prime : Nat.Prime p) (gp : g ≠ 0)
    (room : g.factorization p < e) (same : (p^e).gcd d = (p^e).gcd g) :
    d ≠ 0 ∧ d.factorization p = g.factorization p := by
  have pp := pow_ne_zero e prime.ne_zero
  have notzero : d ≠ 0 := by
    intro zero
    rw [zero,Nat.gcd_zero_right] at same
    have div : p^e ∣ g := same.symm ▸ Nat.gcd_dvd_right (p^e) g
    exact room.not_ge ((prime.pow_dvd_iff_le_factorization gp).mp div)
  have ex := congrArg (fun z : ℕ ↦ z.factorization p) same
  simp only [Nat.factorization_gcd pp gp, Nat.factorization_gcd pp notzero,
    Finsupp.inf_apply, prime.factorization_pow, Finsupp.single_eq_same] at ex
  change min e (d.factorization p) = min e (g.factorization p) at ex
  exact ⟨notzero,by omega⟩

theorem from_powers {w : List ℕ} (labels : OddLabels w) {s : Point}
    (good : ∀ p ∈ testPrimes w, Signs (modulus w p) w s) :
    Signs (base w*base w) w s := by
  intro i
  let m := base w*base w
  let g := w[i.val]
  let d := content (backward (w.drop i.val) s)
  have cover := base_covers labels
  have mem : g ∈ w := List.getElem_mem i.isLt
  have gp := (labels g mem).pos
  have mp : 0 < m := cover.positive
  have test (p : ℕ) (inside : p ∈ testPrimes w) : d ≠ 0 ∧ d.factorization p = g.factorization p :=
    read_exponent (Nat.prime_of_mem_primeFactors inside) gp.ne' (depth_above mem p) (good p inside i)
  have two : 2 ∈ testPrimes w := (mem_testPrimes labels 2).mpr ⟨Nat.prime_two,Or.inl (le_max_right ..)⟩
  have dp := (test 2 two).1
  change m.gcd d = m.gcd g
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ mp).ne'
    (Nat.gcd_pos_of_pos_left _ mp).ne'
  intro p
  by_cases inside : p ∈ testPrimes w
  · rw [Nat.factorization_gcd mp.ne' dp, Nat.factorization_gcd mp.ne' gp.ne',
      Finsupp.inf_apply, Finsupp.inf_apply,(test p inside).2]
  by_cases prime : Nat.Prime p
  · have missing : ¬p ∣ m := by
      intro div
      have baseDiv : p ∣ base w := (prime.dvd_mul.mp div).elim id id
      exact inside (Nat.mem_primeFactors.mpr ⟨prime,baseDiv,(base_pos labels).ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ m.gcd d from fun div ↦
          missing (div.trans (Nat.gcd_dvd_left _ _))),
        Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ m.gcd g from fun div ↦
          missing (div.trans (Nat.gcd_dvd_left _ _)))]
  · rw [Nat.factorization_eq_zero_of_not_prime _ prime, Nat.factorization_eq_zero_of_not_prime _ prime]

theorem combine_local {w : List ℕ} (labels : OddLabels w) (localTests : LocalTests w) :
    ∃ z, OddPoint z ∧ Signs (base w*base w) w z := by
  classical
  choose! x y parity valid using localTests
  have primes (p : ℕ) (mem : p ∈ testPrimes w) : Nat.Prime p := Nat.prime_of_mem_primeFactors mem
  obtain ⟨a,rx⟩ := crt_powers (testPrimes w) primes (depth w) x
  obtain ⟨b,ry⟩ := crt_powers (testPrimes w) primes (depth w) y
  have near (p : ℕ) (mem : p ∈ testPrimes w) :
      pairCongruent (modulus w p) (a,b) (x p,y p) :=
    ⟨Nat.modEq_iff_dvd.mp (rx p mem).symm, Nat.modEq_iff_dvd.mp (ry p mem).symm⟩
  refine ⟨((a:ℤ),(b:ℤ)),?_,from_powers labels (fun p mem ↦ signs_transport (near p mem) (valid p mem))⟩
  have two := (mem_testPrimes labels 2).mpr ⟨Nat.prime_two,Or.inl (le_max_right ..)⟩
  obtain ⟨⟨_,u⟩,⟨_,v⟩⟩ := parity 2 two rfl
  apply mod_two_odd (prime_depth_dvd Nat.prime_two) (near 2 two)
  change (x 2 : ℤ)%2=1 ∧ (y 2 : ℤ)%2=1
  omega

theorem local_to_ray {w : List ℕ} (labels : OddLabels w) (tests : LocalTests w)
    {u v : ℕ} (up : 0 < u) (vp : 0 < v) (co : u.Coprime v) : OnRay w u v := by
  obtain ⟨_,odd,passed⟩ := combine_local labels tests
  exact on_ray labels (base_covers labels) odd passed up vp co

theorem realizable_iff_prime_tests {w : List ℕ} (labels : OddLabels w) :
    Realizable w ↔ LocalTests w := by
  constructor
  · rintro ⟨x,y,hx,hy,word⟩ p _
    exact ⟨(st x y w.length).1,(st x y w.length).2,fun _ ↦ odd_states hx hy _,actual_signs word _⟩
  · intro tests
    exact (realizable_iff_signs labels (base_covers labels)).mpr (combine_local labels tests)

end A351871.WordLift
