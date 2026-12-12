import Gaps.PrimeWords

namespace A351871.WordLift

open LargeGcdRefinement OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

def boundedLocal (w : List ℕ) (p : ℕ) : Bool :=
  let m := modulus w p
  (List.range m).any fun x ↦ (List.range m).any fun y ↦
    decide (p = 2 → Odd x ∧ Odd y) && segmentResidueCheck m (x,y) w

def finiteWordTest (w : List ℕ) : Bool := (base w).primeFactorsList.dedup.all (boundedLocal w)

theorem reduce_terminal {m x y : ℕ} (w : List ℕ) (valid : Signs m w (x,y)) :
    Signs m w (↑(x%m),↑(y%m)) := by
  apply signs_transport _ valid
  exact ⟨Nat.modEq_iff_dvd.mp (Nat.mod_modEq x m).symm,
    Nat.modEq_iff_dvd.mp (Nat.mod_modEq y m).symm⟩

theorem finite_test_iff (w : List ℕ) :
    finiteWordTest w = true ↔ LocalTests w := by
  rw [finiteWordTest,List.all_eq_true]
  constructor
  · intro test p hp
    have result := test p (by simpa only [testPrimes, Nat.primeFactors, List.mem_toFinset,
      List.mem_dedup] using hp)
    simp only [boundedLocal,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at result
    obtain ⟨x,_,y,_,parity,pass⟩ := result
    exact ⟨x,y,parity,signs_iff.mpr pass⟩
  · intro localTests p onList
    have mem : p ∈ testPrimes w := by
      simpa only [testPrimes, Nat.primeFactors, List.mem_toFinset, List.mem_dedup] using onList
    have prime := Nat.prime_of_mem_primeFactors mem
    have pos : 0 < modulus w p := pow_pos prime.pos _
    obtain ⟨x,y,parity,valid⟩ := localTests p mem
    simp only [boundedLocal,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨_,Nat.mod_lt x pos,_,Nat.mod_lt y pos,?_,signs_iff.mp (reduce_terminal w valid)⟩
    intro two
    obtain ⟨ox,oy⟩ := parity two
    have even : 2 ∣ modulus w p := two ▸ prime_depth_dvd prime
    rw [Nat.odd_iff,Nat.odd_iff,Nat.mod_mod_of_dvd _ even,Nat.mod_mod_of_dvd _ even]
    exact ⟨Nat.odd_iff.mp ox,Nat.odd_iff.mp oy⟩

theorem finite_gcd_word_iff (w : List ℕ) (labels : OddLabels w) :
    (∃ x y : ℕ, Odd x ∧ Odd y ∧ orbitGcds x y 0 w.length = w) ↔
      finiteWordTest w = true :=
  (realizable_iff_prime_tests labels).trans (finite_test_iff w).symm

theorem arbitrarily_high_on_ray {w : List ℕ} (labels : OddLabels w)
    (test : finiteWordTest w = true) {u v : ℕ} (uPos : 0 < u) (vPos : 0 < v) (co : u.Coprime v) :
    ∃ x y k : ℕ, 0 < k ∧ ∀ j : ℕ, Odd (x+j*k*u) ∧ Odd (y+j*k*v) ∧
      orbitGcds (x+j*k*u) (y+j*k*v) 0 w.length = w :=
  local_to_ray labels ((finite_test_iff w).mp test) uPos vPos co

theorem three_one_five : finiteWordTest [3,1,5] = true := by decide +kernel
theorem three_one_three : finiteWordTest [3,1,3] = false := by decide +kernel

end A351871.WordLift
