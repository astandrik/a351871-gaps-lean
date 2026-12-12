import Gaps.GapOthers

/-! The four conditions are necessary and sufficient on the real orbit at every positive gap. -/
namespace A351871.GapPisano
open LargeGcdRefinement WordLift OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s h j a b i : ℕ}

theorem real_path_iff (oh : Odd h) (oj : Odd j) (sp : 0 < s) :
    Realizable (path h s j) ↔ Criteria h s j :=
  ⟨required sp,fun c ↦ (realizable_iff_prime_tests (path_labels oh oj s)).mpr
    (four_tests oh oj c)⟩

theorem path_line (oh : Odd h) (oj : Odd j) (c : Criteria h s j) :
    ∃ a b k : ℕ, 0 < k ∧ ∀ n : ℕ,
      let x := a+n*k
      let y := b+n*k
      Odd x ∧ Odd y ∧ orbitGcd x y 0=h ∧
        (∀ t < s,orbitGcd x y (1+t)=1) ∧ orbitGcd x y (1+s)=j := by
  obtain ⟨a,b,k,pos,ray⟩ := path_ray oh oj c
  refine ⟨a,b,k,pos,?_⟩
  intro n
  obtain ⟨x,y,z⟩ := ray n
  simp only [Nat.mul_one] at x y z
  exact ⟨x,y,read_path z⟩

def Happens (h s j bound : ℕ) :=
  ∃ x y : ℕ, bound < x ∧ bound < y ∧ Odd x ∧ Odd y ∧ orbitGcd x y 0=h ∧
    (∀ t < s,orbitGcd x y (1+t)=1) ∧ orbitGcd x y (1+s)=j

theorem happens_iff (oh : Odd h) (oj : Odd j) (sp : 0 < s) (bound : ℕ) :
    Happens h s j bound ↔ Criteria h s j := by
  constructor
  · rintro ⟨x,y,_,_,ox,oy,start,units,last⟩
    rw [← start,← last]
    exact necessary (i:=0) ox oy sp units
  intro c
  obtain ⟨a,b,k,kp,spec⟩ := path_line oh oj c
  have large := Nat.le_mul_of_pos_right (bound+1) kp
  exact ⟨a+(bound+1)*k,b+(bound+1)*k,by omega,by omega,spec (bound+1)⟩

theorem four_iff (h s j bound : ℕ) (oh : Odd h) (oj : Odd j) (sp : 0 < s) :
    (∃ x y : ℕ, bound < x ∧ bound < y ∧ Odd x ∧ Odd y ∧ orbitGcd x y 0=h ∧
      (∀ t < s,orbitGcd x y (1+t)=1) ∧ orbitGcd x y (1+s)=j) ↔
    ((h.gcd j:ℕ):ℤ)∣u s ∧
    (∀ p : ℕ, Nat.Prime p → p∣j → ∀ t∈fibonacciPairPeriods p, s < t) ∧
    j.gcd ((u s).natAbs.gcd (v s-(h:ℤ)).natAbs)=1 ∧
    (3∣h → ¬3∣j → s ≤ 6) := happens_iff oh oj sp bound

theorem control_four : ¬Happens 3 7 11 0 := by
  intro hit
  have bad := (happens_iff (by decide : Odd 3) (by decide : Odd 11)
    (by decide : 0 < 7) 0).mp hit
  have := bad.2.2.2 (by decide) (by decide)
  omega

theorem control_three : ¬Happens 23 9 11 0 := by
  intro hit
  have bad := (happens_iff (by decide : Odd 23) (by decide : Odd 11)
    (by decide : 0 < 9) 0).mp hit
  exact (by decide : (11:ℕ) ≠ 1) (condition_three_control.2.2.symm.trans bad.2.2.1)

end A351871.GapPisano
