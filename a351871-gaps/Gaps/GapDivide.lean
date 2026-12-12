import Gaps.GapBuilding

/-! Primes dividing the terminal label. The second displacement is exactly j. -/
namespace A351871.GapPisano
open LargeGcdRefinement WordLift OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s h j a b i : ℕ}

theorem bezout_point {z : ℤ} (dvd : ((h.gcd j:ℕ):ℤ)∣z) :
    ∃ x : ℤ, (h:ℤ)∣x ∧ (j:ℤ)∣x-z := by
  obtain ⟨k,rfl⟩ := dvd
  refine ⟨(h:ℤ)*(Nat.gcdA h j*k),dvd_mul_right _ _, -Nat.gcdB h j*k,?_⟩
  rw [Nat.gcd_eq_gcd_ab]
  ring

theorem avoid_early {x y : ℤ} (hit : contact m s x y)
    (early : NoEarly m s) : ∀ t < s, ¬contact m t x y := by
  intro t lt front
  have same : pairCongruent m (u s,v s) (u t,v t) := by
    refine ⟨?_,?_⟩
    · change (m:ℤ)∣u s-u t
      simpa only [sub_sub_sub_cancel_left] using dvd_sub front.1 hit.1
    change (m:ℤ)∣v s-v t
    simpa only [sub_sub_sub_cancel_left] using dvd_sub front.2 hit.2
  rw [← zero_seed,← zero_seed,show s=t+(s-t) by omega,List.replicate_add] at same
  simp only [backward,List.foldr_append] at same
  have core : pairCongruent m (backward (List.replicate (s-t) 1) (0,0)) (0,0) :=
    (undo_all (s:=t)).mp same
  rw [zero_seed] at core
  simp only [pairCongruent,sub_zero] at core
  have := early (s-t) (period_iff_offsets.mpr ⟨by omega,core⟩)
  omega

theorem divisible_end (pr : p.Prime) (hp : 0 < h)
    (c : Criteria h s j) (pj : p∣j) :
    ∃ a b : ℕ, Signs (modulus (path h s j) p) (path h s j) (a,b) := by
  obtain ⟨x,hx,jx⟩ := bezout_point c.1
  let y := v s+(j:ℤ)
  have dy : y-v s=(j:ℤ) := by unfold y; ring
  have hit : contact j s x y := ⟨jx,by rw [dy]⟩
  have weak := Int.natCast_dvd_natCast.mpr pj
  have ph : contact p s x y := ⟨weak.trans hit.1,weak.trans hit.2⟩
  have d := (pr.pow_dvd_iff_le_factorization hp.ne').mpr le_rfl
  refine signs_of_point pr hp hit ((Int.natCast_dvd_natCast.mpr d).trans hx) ?_
    (avoid_early ph (c.2.1 _ pr pj)) ?_
  · rintro ⟨px,py⟩
    obtain ⟨xx,yy⟩ := contact_mode.mp ph
    have d1 := Int.natCast_dvd.mp (xx.dvd_iff.mp px)
    have d2 := Int.natCast_dvd.mp ((yy.sub_right h).dvd_iff.mp py)
    have z := Nat.dvd_gcd pj (Nat.dvd_gcd d1 d2)
    rw [c.2.2.1] at z
    exact pr.ne_one (Nat.dvd_one.mp z)
  intro m _ div
  exact Int.natCast_dvd_natCast.mp (dy ▸ div.2 : (m:ℤ)∣(j:ℤ))

end A351871.GapPisano
