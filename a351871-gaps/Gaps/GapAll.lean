import Gaps.GapAdjacent

/-! Arbitrary end labels for every length, with the extra physical closure gates stated separately. -/
namespace A351871.GapPisano
open LargeGcdRefinement WordLift OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s h j a b i : ℕ}

def Compatible (h s j : ℕ) :=
   if s=0 then h.Coprime (j/(h.gcd j)) else Criteria h s j

theorem prescribed (oh : Odd h) (oj : Odd j) :
    Realizable (path h s j) ↔ Compatible h s j := by
  rw [Compatible]
  split
  · rename_i eq
    subst s
    refine ⟨?_,adjacent_example oh oj⟩
    rintro ⟨a,b,oa,ob,w⟩
    obtain ⟨h0,_,j1⟩ := read_path w
    rw [← h0,← j1]
    exact adjacent_necessary oa ob 0
  exact real_path_iff oh oj (by omega)

theorem prescribed_line (oh : Odd h) (oj : Odd j) (ok : Compatible h s j) :
    ∃ a b k : ℕ, 0 < k ∧ ∀ n : ℕ,
      let x := a+n*k
      let y := b+n*k
      Odd x ∧ Odd y ∧ orbitGcd x y 0=h ∧
        (∀ t < s,orbitGcd x y (1+t)=1) ∧ orbitGcd x y (1+s)=j := by
  have lab := path_labels oh oj s
  have tests := (realizable_iff_prime_tests lab).mp ((prescribed oh oj).mpr ok)
  have ray : OnRay (path h s j) 1 1 := local_to_ray lab tests
    (by decide) (by decide) (by decide)
  obtain ⟨a,b,k,pos,line⟩ := ray
  refine ⟨a,b,k,pos,?_⟩
  intro n
  obtain ⟨x,y,z⟩ := line n
  simp only [Nat.mul_one] at x y z
  exact ⟨x,y,read_path z⟩

theorem all_endpoints (h s j bound : ℕ) (oh : Odd h) (oj : Odd j) :
    Happens h s j bound ↔
      if s=0 then h.Coprime (j/(h.gcd j)) else Criteria h s j := by
  change _ ↔ Compatible h s j
  constructor
  · intro pass
    by_cases zero : s=0
    · subst s
      obtain ⟨x,y,_,_,ox,oy,start,_,last⟩ := pass
      rw [Compatible,if_pos rfl,← start,← last]
      exact adjacent_necessary ox oy 0
    rw [Compatible,if_neg zero]
    exact (happens_iff oh oj (by omega : 0 < s) _).mp pass
  intro ok
  obtain ⟨a,b,k,kp,spec⟩ := prescribed_line oh oj ok
  have large := Nat.le_mul_of_pos_right (bound+1) kp
  exact ⟨a+(bound+1)*k,b+(bound+1)*k,by omega,by omega,spec (bound+1)⟩

theorem closure_gates {c e : ℕ} (oc : Odd c) (oe : Odd e) (sp : 0 < s)
    (units : ∀ t < s,orbitGcd c e t=1) (ret : st c e (s+2)=(c,e)) :
    let h := orbitGcd c e s
    let j := orbitGcd c e (s+1)
    let d := h.gcd j
    h.Coprime (j/d) ∧
    (h:ℤ)∣(j:ℤ)*(v s-(j:ℤ))-u s ∧ h.gcd (u s).natAbs=d ∧
    h.Coprime (v s-(j:ℤ)).natAbs ∧
    (∀ p : ℕ, Nat.Prime p → p∣h → NoEarly p s) ∧
    (3∣j → ¬3∣h → s ≤ 6) := by
  obtain ⟨quad,ident,unit,crit⟩ := two_label_return sp units ret
  exact ⟨adjacent_necessary oc oe s,Int.modEq_iff_dvd.mp (Int.ModEq.symm quad),ident,unit,
    crit.2.1,crit.2.2.2⟩

end A351871.GapPisano
