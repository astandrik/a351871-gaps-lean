import Gaps.GapQuadratic

/-! Literal application to two adjacent nonunits and the complementary s unit steps. -/
namespace A351871
open OMA.S_oeis_a351871

theorem scaled_step (a b i : ℕ) :
    orbitGcd a b i * (st a b (i + 1)).2 =
      (st a b i).1 + (st a b i).2 + (orbitGcd a b i) ^ 2 := by
  let x := (st a b i).1
  let y := (st a b i).2
  let g := x.gcd y
  change g * (g + (x + y) / g) = x + y + g ^ 2
  rw [Nat.mul_add, Nat.mul_comm g ((x + y) / g),
    Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))]
  ring

end A351871

namespace A351871.GapPisano
open LargeGcdRefinement WordLift OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s h j a b i : ℕ}

variable {c e : ℕ}

theorem close_cut (units : ∀ t < s,orbitGcd c e t=1)
    (ret : st c e (s+2)=(c,e)) :
    let h := orbitGcd c e s
    let j := orbitGcd c e (s+1)
    let M := (st c e s).2
    contact h s c e ∧ h∣M ∧ j=M.gcd c ∧ j*e=M+c+j^2 ∧
      (∀ t < s,orbitGcd c e (s+1+1+t)=1) ∧ orbitGcd c e (s+1+1+s)=h := by
  intro h j M
  have last : orbitGcd c e (0+s)=h := by rw [zero_add]
  have z := (actual_contact (a:=c) (b:=e) (m:=h) (i:=0)
    (s:=s) (by simpa only [zero_add] using units)).mp (dvd_of_eq last.symm)
  have xc : (st c e (s+1)).2=c := congrArg Prod.fst ret
  have ye : (st c e (s+1+1)).2=e := congrArg Prod.snd ret
  have step := scaled_step c e (s+1)
  rw [xc,ye] at step
  have rotation (t : ℕ) : orbitGcd c e (s+1+1+t)=orbitGcd c e t := by
    unfold orbitGcd
    rw [restart,show s+1+1=s+2 by omega,ret]
  refine ⟨z,Nat.gcd_dvd_right _ _,?_,step,?_,rotation s⟩
  · change M.gcd (st c e (s+1)).2=M.gcd c
    rw [xc]
  intro t ht
  rw [rotation,units _ ht]

theorem two_label_return (sp : 0 < s) (units : ∀ t < s,orbitGcd c e t=1)
    (ret : st c e (s+2)=(c,e)) :
    let h := orbitGcd c e s
    let j := orbitGcd c e (s+1)
    Quadratic h s j ∧ h.gcd (u s).natAbs=h.gcd j ∧
    h.Coprime (v s-(j:ℤ)).natAbs ∧ Criteria j s h := by
  intro h j
  obtain ⟨contact,hm,jm,step,loop,last⟩ := close_cut units ret
  obtain ⟨x,y⟩ := contact_mode.mp contact
  have quad := closing_quadratic hm step x y
  have exactD := peak_first hm jm x
  have early : ∀ p : ℕ, Nat.Prime p → p∣h → NoEarly p s := by
    intro q pr div
    apply no_early pr.one_lt loop
    rw [last]
    exact div
  refine ⟨quad,exactD,(quadratic_unit sp quad early).mp exactD,
    (reduced_criteria sp quad).mpr ⟨early,exactD,?_⟩⟩
  rw [← last]
  exact condition_four loop

theorem two_label_bound (oc : Odd c) (oe : Odd e) (sp : 0 < s) (other : s ≠ 2)
    (units : ∀ t < s,orbitGcd c e t=1) (ret : st c e (s+2)=(c,e)) :
    let h := orbitGcd c e s
    let j := orbitGcd c e (s+1)
    let d := h.gcd j
    h.gcd (ceiling s)=d ∧ (h/d).Coprime ((u s).natAbs/d) ∧
      (h/d).Coprime (ceiling s/d) := by
  intro h j d
  have oh : Odd h := (odd_states oc oe s).1.of_dvd_nat (Nat.gcd_dvd_left _ _)
  obtain ⟨_,same,_,crit⟩ := two_label_return sp units ret
  exact peak_factors oh sp other same crit.2.1

theorem two_label_short (units : ∀ t < 2,orbitGcd c e t=1)
    (ret : st c e (2+2)=(c,e)) :
    orbitGcd c e 2∣orbitGcd c e (2+1) := by
  have same := (two_label_return (by decide : 0 < 2) units ret).2.1
  rw [show (u 2).natAbs=0 by decide +kernel,Nat.gcd_zero_right] at same
  exact Nat.gcd_eq_left_iff_dvd.mp same.symm

end A351871.GapPisano
