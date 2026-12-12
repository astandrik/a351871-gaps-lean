import Gaps.GapOutside

/-! Exact characterization of attainable common labels on open odd blocks.
Equal endpoint labels suffice. -/
namespace A351871.GapPisano
open WordLift OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

def Shared (s d : ℕ) := ∃ a b i, Odd a ∧ Odd b ∧
  (∀ t < s,orbitGcd a b (i+1+t)=1) ∧ (orbitGcd a b i).gcd (orbitGcd a b (i+1+s))=d

variable {a b i s d : ℕ}

theorem shared_good (ha : Odd a) (hb : Odd b)
    (units : ∀ t < s,orbitGcd a b (i+1+t)=1) :
    Good s ((orbitGcd a b i).gcd (orbitGcd a b (i+1+s))) := by
  have div : (orbitGcd a b i).gcd (orbitGcd a b (i+1+s)) ∣ (st a b i).1 :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  refine ⟨(odd_states ha hb i).1.of_dvd_nat div,gcd_across_unit_block_dvd units,?_⟩
  intro p pr pd
  exact no_early pr.one_lt units (pd.trans (Nat.gcd_dvd_right _ _))

theorem units_last (eq : orbitGcds a b i (s+1)=List.replicate s 1++[d]) :
    (∀ t < s,orbitGcd a b (i+t)=1) ∧ orbitGcd a b (i+s)=d := by
  induction s generalizing i with
  | zero =>
    simp [orbitGcds] at eq
    exact ⟨by intro t h;omega,eq⟩
  | succ s ih =>
    rw [orbitGcds,List.replicate_succ,List.cons_append,List.cons.injEq] at eq
    obtain ⟨tail,last⟩ := ih eq.2
    refine ⟨?_,by rw [show i+s.succ=i+1+s by omega];exact last⟩
    intro t h
    cases t with
    | zero => exact eq.1
    | succ t =>
      rw [show i+t.succ=i+1+t by omega]
      exact tail t (by omega)

theorem read_word (eq : orbitGcds a b i (word d s).length=word d s) :
    orbitGcd a b i=d ∧ (∀ t < s,orbitGcd a b (i+1+t)=1) ∧ orbitGcd a b (i+1+s)=d := by
  rw [show (word d s).length=s+1+1 by simp [word],orbitGcds,word,List.cons.injEq] at eq
  exact ⟨eq.1,units_last eq.2⟩

theorem on_ray_literal (ok : Good s d) (sp : 0 < s) :
    ∃ a b k : ℕ, 0 < k ∧ ∀ n : ℕ,
      let x := a+n*k
      let y := b+n*k
      Odd x ∧ Odd y ∧ orbitGcd x y 0=d ∧
        (∀ t < s,orbitGcd x y (1+t)=1) ∧ orbitGcd x y (1+s)=d := by
  obtain ⟨a,b,k,pos,ray⟩ := attain ok sp
  refine ⟨a,b,k,pos,?_⟩
  intro n
  obtain ⟨x,y,z⟩ := ray n
  simp only [Nat.mul_one] at x y z
  exact ⟨x,y,read_word z⟩

theorem realizable_shared (ok : Realizable (word d s)) : Shared s d := by
  obtain ⟨a,b,x,y,w⟩ := ok
  obtain ⟨start,units,last⟩ := read_word w
  exact ⟨a,b,0,x,y,units,by rw [start,last,Nat.gcd_self]⟩

theorem shared_iff (sp : 0 < s) :
    Shared s d ↔ Good s d := by
  constructor
  · rintro ⟨a,b,i,x,y,units,eq⟩
    rw [← eq]
    exact shared_good x y units
  intro ok
  exact realizable_shared ((realizable_iff_prime_tests (labels ok.1 _)).mpr (local_tests ok sp))

theorem equal_iff (sp : 0 < s) :
    Realizable (word d s) ↔ Good s d := by
  exact ⟨fun p ↦ (shared_iff sp).mp (realizable_shared p),
    fun ok ↦ (realizable_iff_prime_tests (labels ok.1 _)).mpr (local_tests ok sp)⟩

theorem two_any (odd : Odd d) : Good 2 d := by
  refine ⟨odd,by rw [show u 2=0 by decide +kernel]; exact dvd_zero _,?_⟩
  intro p pr _ k hk
  by_contra! h
  obtain ⟨pos,low,high⟩ := period_iff_offsets.mp hk
  have small : ¬(p:ℤ)∣(-1:ℤ) := by
    intro div
    have := Int.le_of_dvd (show (0:ℤ) < 1 by decide) (dvd_neg.mp div)
    have := pr.one_lt
    omega
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
  · rw [show u 1= -1 by decide +kernel] at low
    exact small low
  rw [show v 2= -1 by decide +kernel] at high
  exact small high

end A351871.GapPisano
