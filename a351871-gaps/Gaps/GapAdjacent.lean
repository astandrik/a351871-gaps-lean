import Gaps.GapReturn

/-! Exact criterion for adjacent labels, including unequal labels at zero length. -/
namespace A351871.GapPisano
open LargeGcdRefinement WordLift OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s h j a b i : ℕ}

theorem adjacent_necessary (oa : Odd a) (ob : Odd b) (i : ℕ) :
    let h := orbitGcd a b i
    let j := orbitGcd a b (i+1)
    h.Coprime (j/(h.gcd j)) := by
  intro h j
  let d := h.gcd j
  let U := (st a b i).1/h
  let V := (st a b i).2/h
  let W := (st a b (i+1)).2
  let H := h/d
  let J := j/d
  have hp : 0 < h := Nat.gcd_pos_of_pos_left _ (odd_states oa ob i).1.pos
  have dp : 0 < d := Nat.gcd_pos_of_pos_left _ hp
  have dh : d*H=h := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have dj : d*J=j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have bv : h*V=(st a b i).2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have jv : j∣(st a b i).2 := Nat.gcd_dvd_left _ _
  have jw : j∣W := Nat.gcd_dvd_right _ _
  have div : d*J∣d*(H*V) := by
    rw [dj,← Nat.mul_assoc,dh,bv]
    exact jv
  have cop : U.Coprime V := Nat.coprime_div_gcd_div_gcd hp
  have c2 : H.Coprime J := Nat.coprime_div_gcd_div_gcd dp
  have jV : J∣V := c2.symm.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left dp).mp div)
  have jW : J∣W := (show J∣j by rw [← dj]; exact dvd_mul_left _ _).trans jw
  have eq : W=h+(U+V) := by
    change h+((st a b i).1+(st a b i).2)/h=h+((st a b i).1/h+(st a b i).2/h)
    exact congrArg (h+·) (Nat.add_div_of_dvd_left (Nat.gcd_dvd_right _ _))
  apply Nat.coprime_of_dvd
  intro q prime qh qJ
  have qv := qJ.trans jV
  have qw := qJ.trans jW
  rw [eq] at qw
  have qu := (Nat.dvd_add_iff_left qv).mpr ((Nat.dvd_add_iff_right qh).mpr qw)
  exact prime.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left qu cop) qv

theorem adjacent_example (oh : Odd h) (oj : Odd j)
    (ok : h.Coprime (j/(h.gcd j))) : Realizable (path h 0 j) := by
  let d := h.gcd j
  let H := h/d
  let J := j/d
  have dh : d*H=h := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have dj : d*J=j := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have oH : Odd H := oh.of_dvd_nat (show H∣h from ⟨d,by rw [Nat.mul_comm,dh]⟩)
  have oJ : Odd J := oj.of_dvd_nat (show J∣j from ⟨d,by rw [Nat.mul_comm,dj]⟩)
  let K := 2*(h+J)*H+1
  let y := j*K
  let L := y-(h+J)
  have kg : h+J < K := by
    have := Nat.le_mul_of_pos_right (2*(h+J)) oH.pos
    unfold K
    omega
  have high : h+J < y := lt_of_lt_of_le kg (Nat.le_mul_of_pos_left K oj.pos)
  have sum : h+J+L=y := Nat.add_sub_of_le high.le
  have oK : Odd K := ⟨(h+J)*H,by unfold K;ring⟩
  have oy : Odd y := oj.mul oK
  have oL : Odd L := by
    rw [Nat.odd_iff] at oh oJ oy ⊢
    omega
  have prim : L.Coprime J := by
    have div : J∣y := (show J∣j from ⟨d,by rw [Nat.mul_comm,dj]⟩).trans (dvd_mul_right j K)
    apply Nat.coprime_of_dvd
    intro q prime ql qj
    have qy := qj.trans div
    rw [← sum] at qy
    have qh := (Nat.dvd_add_iff_left qj).mpr ((Nat.dvd_add_iff_left ql).mpr qy)
    exact prime.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left qh ok) qj
  have prim2 : H.Coprime K := by
    apply Nat.coprime_of_dvd
    intro q prime qh qk
    have dv : q∣2*(h+J)*H := qh.mul_left _
    exact prime.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right dv).mpr qk))
  have g : (h*L).gcd (h*J)=h := by rw [Nat.gcd_mul_left,prim.gcd_eq_one,Nat.mul_one]
  have f : orbitGcd (h*L) (h*J) 0=h := g
  have last : orbitGcd (h*L) (h*J) 1=j := by
    change (h*J).gcd ((h*L).gcd (h*J)+(h*L+h*J)/((h*L).gcd (h*J)))=j
    rw [g,← Nat.mul_add,Nat.mul_div_cancel_left _ oh.pos,show h+(L+J)=y by omega,
      show h*J=j*H by rw [← dh,← dj];ring]
    change (j*H).gcd (j*K)=j
    rw [Nat.gcd_mul_left,prim2.gcd_eq_one,Nat.mul_one]
  refine ⟨h*L,h*J,oh.mul oL,oh.mul oJ,?_⟩
  change [orbitGcd (h*L) (h*J) 0,orbitGcd (h*L) (h*J) 1]=[h,j]
  rw [f,last]

end A351871.GapPisano
