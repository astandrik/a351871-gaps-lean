import Gaps.RankFormula

/-! Arbitrary common odd labels are realizable also for two adjacent nonunits. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p e m n k r t s d : ℕ}

open WordLift

theorem zero_pair (od : Odd d) : Realizable (word d 0) := by
  let k := 2*(d-1)+1
  let x := d*k
  have kp : Odd k := ⟨d-1,rfl⟩
  have low := od.pos
  have g : x.gcd d=d := Nat.gcd_eq_right_iff_dvd.mpr (Nat.dvd_mul_right _ _)
  have f : orbitGcd x d 0=d := g
  have s : orbitGcd x d 1=d := by
    change d.gcd (x.gcd d+(x+d)/x.gcd d)=d
    rw [g,show x+d=d*(k+1) by unfold x;ring,Nat.mul_div_cancel_left _ low,
        show k+1=d*2 by unfold k;omega]
    exact Nat.gcd_eq_left_iff_dvd.mpr (dvd_add (dvd_refl _) (dvd_mul_right _ _))
  refine ⟨x,d,od.mul kp,od,?_⟩
  change [orbitGcd x d 0,orbitGcd x d 1]=[d,d]
  rw [f,s]

theorem zero_unbounded (od : Odd d) (bound : ℕ) : OccursAbove 0 d bound := by
  by_cases one : d=1
  · rw [one];exact coprime_ends _ _
  have ok := (realizable_iff_prime_tests (labels od 0)).mp (zero_pair od)
  have ray : OnRay (word d 0) 1 1 :=
    local_to_ray (labels od 0) ok (by decide) (by decide) (by decide)
  obtain ⟨a,b,k,kp,spec⟩ := ray
  obtain ⟨oa,ob,z⟩ := spec (bound+1)
  simp only [Nat.mul_one] at oa ob z
  obtain ⟨h,units,j⟩ := read_word z
  have pos := od.pos
  have large := Nat.le_mul_of_pos_right (bound+1) kp
  refine ⟨_,_,by omega,by omega,oa,ob,?_,units,?_,?_⟩
  · rw [h];omega
  · rw [j];omega
  rw [h,j,Nat.gcd_self]

theorem all_lengths (s d bound : ℕ) :
    OccursAbove s d bound ↔ if s=0 ∨ s=2 then Odd d else d∣ceiling s := by
  split
  · rename_i special
    constructor
    · rintro ⟨a,b,_,_,oa,ob,_,units,_,eq⟩
      rw [← eq]
      exact (shared_good (i:=0) oa ob units).1
    intro od
    rcases special with rfl|rfl
    · exact zero_unbounded od bound
    exact length_two od bound
  exact exact_threshold (by omega) (by omega) _

end A351871.GapPisano
