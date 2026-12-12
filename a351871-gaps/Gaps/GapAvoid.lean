import Gaps.GapDivide

/-! Avoiding every simultaneous zero outside the terminal prime support. -/
namespace A351871.GapPisano
open LargeGcdRefinement WordLift OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s h j a b i : ℕ}

theorem norm_contact {x y : ℤ} (hit : contact p t x y) :
    (x+1)^2+(x+1)*(y+1)-(y+1)^2 ≡ (-1:ℤ)^t [ZMOD (p:ℤ)] := by
  obtain ⟨lx,ly⟩ := contact_mode.mp hit
  rw [← offset_norm t]
  have u := lx.add_right 1
  have v := ly.add_right 1
  exact ((u.pow 2).add (u.mul v)).sub (v.pow 2)

theorem avoid_shift (pr : p.Prime) (t : ℕ) : ¬contact p t (-1) (-1) := by
  intro hit
  have n := norm_contact hit
  have dv := n.dvd_iff.mp (by ring_nf;exact dvd_zero _)
  have := pr.one_lt
  rcases Nat.even_or_odd t with ev|od
  · rw [ev.neg_one_pow] at dv
    have := Int.le_of_dvd (by decide : (0:ℤ) < 1) dv
    omega
  rw [od.neg_one_pow] at dv
  have := Int.le_of_dvd (by decide : (0:ℤ) < 1) (dvd_neg.mp dv)
  omega

theorem avoid_two (pr : p.Prime) (gt : 3 < p) (t : ℕ) : ¬contact p t 0 2 := by
  intro hit
  have n := Int.modEq_iff_dvd.mp (norm_contact hit)
  rw [show (0+1:ℤ)^2+(0+1)*(2+1)-(2+1)^2= -5 by decide] at n
  rcases Nat.even_or_odd t with ev|od
  · rw [ev.neg_one_pow,show (1:ℤ)- -5=6 by decide] at n
    have d : p∣6 := Int.natCast_dvd_natCast.mp n
    rcases pr.dvd_mul.mp (show p∣2*3 from d) with small|small
    · have := Nat.le_of_dvd (by decide : 0 < 2) small
      omega
    have := Nat.le_of_dvd (by decide : 0 < 3) small
    omega
  rw [od.neg_one_pow,show (-1:ℤ)- -5=4 by decide] at n
  have d : p∣4 := Int.natCast_dvd_natCast.mp n
  have small := (or_self_iff.mp (pr.dvd_mul.mp (show p∣2*2 from d)))
  have := Nat.le_of_dvd (by decide : 0 < 2) small
  omega

theorem avoid_one (small : t ≤ 6) : ¬contact 3 t 0 1 := by
  have check : ∀ i : Fin 7, ¬contact 3 i.val 0 1 := by
    unfold contact
    decide +kernel
  exact check ⟨t,by omega⟩

theorem choose_away (pr : p.Prime) (gt : 2 < p) (pj : ¬p∣j)
    (ph : p∣h) (c : Criteria h s j) :
    ∃ r : ℤ, ¬(p:ℤ)∣r ∧ ∀ t ≤ s, ¬contact p t 0 r := by
  by_cases three : p=3
  · subst p
    have short := c.2.2.2 ph pj
    exact ⟨1,by decide,fun t ht ↦ avoid_one (by omega)⟩
  refine ⟨2,?_,fun t _ ↦ avoid_two pr (by omega) t⟩
  intro d
  have := Int.le_of_dvd (by decide : (0:ℤ) < 2) d
  omega

theorem transfer_contact {x y r z : ℤ}
    (xl : x≡r [ZMOD (p:ℤ)]) (yl : y≡z [ZMOD (p:ℤ)]) (h : contact p t x y) :
    contact p t r z := by
  rw [contact_mode] at h ⊢
  exact ⟨xl.symm.trans h.1,yl.symm.trans h.2⟩

theorem dual_target (pr : p.Prime) (pj : ¬p∣j) (r z : ℤ) :
    ∃ x : ℤ, x≡r [ZMOD (p:ℤ)] ∧ (j:ℤ)∣x-z := by
  have one : ((p.gcd j:ℕ):ℤ)∣z-r := by
    rw [(pr.coprime_iff_not_dvd.mpr pj).gcd_eq_one,Nat.cast_one]
    exact one_dvd _
  obtain ⟨u,pu,ju⟩ := bezout_point one
  refine ⟨u+r,?_,?_⟩
  · apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,add_sub_cancel_right]
    exact pu
  rw [show u+r-z=u-(z-r) by ring]
  exact ju

end A351871.GapPisano
