import Gaps.JoinField
import Gaps.JoinLocal

/-! Transfer the finite-field construction to the local test for integer words. -/
namespace A351871.GapPisano.Join
open A351871.WordLift A351871.LargeGcdRefinement OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p s t d k : ℕ}

def red (p : ℕ) (z : WordLift.Point) : ZMod p × ZMod p := (z.1,z.2)

theorem red_units (p n : ℕ) (z : WordLift.Point) :
    red p (backward (List.replicate n 1) z) = down^[n] (red p z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,Function.iterate_succ_apply',← ih]
    change red p (backwardStep 1 _) = _
    simp [red,backwardStep,down,backward]

theorem clear_down {z : ZMod p × ZMod p} (ok : clear z.1 z.2) :
    clear (down z).1 (down z).2 := by
  have neg : form (down z).1 (down z).2 = -form z.1 z.2 := by
    unfold down form
    dsimp
    ring
  unfold clear
  rw [neg]
  exact ⟨fun h ↦ ok.2 (neg_eq_iff_eq_neg.mp h),fun h ↦ ok.1 (neg_inj.mp h)⟩

theorem clear_units (n : ℕ) (z : ZMod p × ZMod p) (ok : clear z.1 z.2) :
    clear (down^[n] z).1 (down^[n] z).2 := by
  induction n with
  | zero => exact ok
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact clear_down ih

theorem clear_avoids {x y : ℤ} (ok : clear (x : ZMod p) (y : ZMod p)) (n : ℕ) :
    ¬contact p n x y := by
  intro hit
  have cast := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (norm_contact hit)
  push_cast at cast
  change form (x : ZMod p) (y : ZMod p) = (-1:ZMod p)^n at cast
  rcases Nat.even_or_odd n with ev|od
  · rw [ev.neg_one_pow] at cast
    exact ok.1 cast
  rw [od.neg_one_pow] at cast
  exact ok.2 cast

theorem away_step {g : ℕ} (pr : p.Prime) (pg : ¬p ∣ g) (room : g.factorization p < k)
    (z : WordLift.Point) (avoid : red p z ≠ (0,(g : ZMod p))) :
    (p^k).gcd (content (backwardStep g z)) = (p^k).gcd g := by
  have nz : g ≠ 0 := fun h ↦ pg (h.symm ▸ dvd_zero p)
  apply (local_step_iff pr nz room z).mpr
  have zero : g.factorization p = 0 := by
    by_contra bad
    exact pg ((dvd_pow_self p bad).trans ((pr.pow_dvd_iff_le_factorization nz).mpr le_rfl))
  rw [zero,pow_zero,Nat.cast_one,mul_one]
  refine ⟨one_dvd _,?_⟩
  rintro ⟨a,b⟩
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr b
  push_cast at h
  exact avoid (Prod.ext ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr a) (sub_eq_zero.mp h))

theorem away_pre {x y : ℤ} (pr : p.Prime) (pd : ¬p ∣ d)
    (room : d.factorization p < k) (room2 : (d^2).factorization p < k)
    (ok : Safe s (d:ZMod p) ((d:ZMod p)^2) x y) :
    Signs (p^k) (pre d s) (x,y) := by
  let c := backwardStep (d^2) (x,y)
  let a := backward (List.replicate s 1) c
  have cm : red p c = (center ((d:ZMod p)^2) x y,(x:ZMod p)) := by
    simp [c,red,center,backwardStep]
  have am : red p a =
      down^[s] (center ((d:ZMod p)^2) x y,(x:ZMod p)) := by
    rw [← cm]
    exact red_units p s c
  have good : clear (red p a).1 (red p a).2 := by
    rw [am]
    exact clear_units _ _ ok.2.2.1
  rw [pre_iff]
  refine ⟨away_step pr pd room a (fun h ↦ ok.2.2.2 (am.symm.trans h)),?_,?_⟩
  · exact unit_signs pr (show backward (List.replicate s 1) c = (a.1,a.2) from rfl)
      (fun i _ ↦ clear_avoids (x:=a.1) (y:=a.2) good i) k
  exact away_step pr (fun h ↦ pd (pr.dvd_of_dvd_pow h)) room2 (x,y)
    (fun h ↦ ok.1 (congrArg Prod.fst h))

theorem away_lift (pr : p.Prime) (pd : ¬p ∣ d) (r : ZMod p) (off : ℤ) :
    ∃ x : ℤ, (x:ZMod p) = r ∧ (d:ℤ) ∣ x-off := by
  let : NeZero p := ⟨pr.ne_zero⟩
  obtain ⟨x,hx,h⟩ := dual_target pr pd (r.val : ℤ) off
  have e := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hx
  rw [Int.cast_natCast,ZMod.natCast_zmod_val] at e
  exact ⟨x,e,h⟩

theorem away (pr : p.Prime) (pd : ¬p ∣ d) (gt : 2 < p) (odd : Odd s) (t : ℕ) :
    ∃ a b : ℕ, Signs (modulus (joint d s t) p) (joint d s t) (a,b) := by
  have nz : (d:ZMod p) ≠ 0 := by
    intro h
    apply pd
    exact Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (d:ℤ) p).mp
      (by rw [Int.cast_natCast,h]))
  obtain ⟨r,z,safe⟩ := exists_safe pr gt odd nz
  obtain ⟨x,xr,xd⟩ := away_lift pr pd r (u t)
  obtain ⟨y,yz,yd⟩ := away_lift pr pd z (v t)
  rw [← xr,← yz] at safe
  have room : d.factorization p < depth (joint d s t) p :=
    depth_above (show d ∈ joint d s t by simp [joint,threePath]) _
  have room2 : (d^2).factorization p < depth (joint d s t) p :=
    depth_above (show d^2 ∈ joint d s t by simp [joint,threePath,path]) _
  apply join_at pr (away_pre pr pd room room2 safe) ⟨xd,yd⟩
    (fun i _ ↦ clear_avoids (x:=x) (y:=y) safe.2.1 i)
  intro m div h
  rw [absence_exact pr (clear_avoids (x:=x) (y:=y) safe.2.1 t) div h]
  exact one_dvd _

end A351871.GapPisano.Join
