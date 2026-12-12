import Gaps.Comparison

/-! Composition at the middle step, and the primes dividing the shared label. -/
namespace A351871.GapPisano.Join
open A351871.WordLift A351871.LargeGcdRefinement OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p s t d k : ℕ}

def pre (d s : ℕ) := d :: (List.replicate s 1 ++ [d^2])
def post (d t : ℕ) := List.replicate t 1 ++ [d]
def joint (d s t : ℕ) := threePath d s (d^2) t d

theorem separate (d s t : ℕ) : joint d s t = pre d s ++ post d t := by
  simp [joint,threePath,path,pre,post]

theorem pre_iff (m d s : ℕ) (z : WordLift.Point) :
    Signs m (pre d s) z ↔
      let c := backwardStep (d^2) z
      let l := List.replicate s 1
      m.gcd (content (backwardStep d (backward l c))) = m.gcd d ∧
        Signs m l c ∧ m.gcd (content c) = m.gcd (d^2) := by
  rw [pre,signs_cons,signs_append,signs_cons]
  simp only [backward,List.foldr_append,List.foldr_cons,List.foldr_nil]
  have ok : Signs m [] z := by simp [Signs]
  simp only [ok,and_true]

/-- Supply a prefix ending with the middle label, then lift the second gap
and force the exact valuation at the last label. -/
theorem join_at {x y : ℤ} (pr : p.Prime)
    (prefixOk : Signs (modulus (joint d s t) p) (pre d s) (x,y))
    (target : contact d t x y) (clean : ∀ i < t, ¬contact p i x y)
    (last : ∀ m : ℕ, m ∣ modulus (joint d s t) p → contact m t x y → m ∣ d) :
    ∃ a b : ℕ, Signs (modulus (joint d s t) p) (joint d s t) (a,b) := by
  obtain ⟨z,eq⟩ := backward_surj t x y
  have div := (terminal_iff eq).mpr target
  obtain ⟨w,back⟩ := final_surj div
  let m := modulus (joint d s t) p
  have e : backward (post d t) w = (x,y) := by
    rw [post,show backward (List.replicate t 1 ++ [d]) w =
      backward (List.replicate t 1) (backward [d] w) by simp only [backward,List.foldr_append]]
    rw [back,eq]
  have all : Signs m (joint d s t) w := by
    rw [separate,signs_append,e,post,signs_append,back]
    refine ⟨prefixOk, unit_signs pr eq clean _, ?_⟩
    rw [signs_cons]
    refine ⟨?_,by simp [Signs]⟩
    change m.gcd (content (backward [d] w)) = m.gcd d
    rw [back]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (last _ (Nat.gcd_dvd_left _ _)
        ((terminal_iff eq).mp (Nat.gcd_dvd_right _ _)))
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans div)
  obtain ⟨a,b,near⟩ := reduce_point (show 0 < m from pow_pos pr.pos _) w
  exact ⟨a,b,signs_transport near all⟩

/-- The state after the middle step has first coordinate exactly d². -/
theorem mid_content (d : ℕ) (y : ℤ) :
    content (backwardStep (d^2) ((↑(d^2 : ℕ) : ℤ),y)) = d^2 := by
  apply Nat.dvd_antisymm
  · have dvd := Nat.gcd_dvd_right
      (backwardStep (d^2) ((↑(d^2 : ℕ) : ℤ),y)).1.natAbs
      (backwardStep (d^2) ((↑(d^2 : ℕ) : ℤ),y)).2.natAbs
    exact dvd.trans (by simp [backwardStep])
  rw [content_dvd]
  change ((d^2 : ℕ):ℤ) ∣ ((d^2 : ℕ):ℤ) * y - ((d^2 : ℕ):ℤ) - ((d^2 : ℕ):ℤ)^2 ∧ _
  exact ⟨dvd_sub (dvd_sub (dvd_mul_right _ _) (dvd_refl _))
    (dvd_pow_self _ (by decide : 2 ≠ 0)),dvd_refl _⟩

theorem dividing_pre (left : Good s d) (sp : 0 < s) (pr : p.Prime) (pd : p ∣ d)
    (room : d.factorization p < k) (y : ℤ) :
    Signs (p^k) (pre d s) ((↑(d^2 : ℕ) : ℤ),y) := by
  let c := backwardStep (d^2) ((↑(d^2 : ℕ) : ℤ),y)
  let l := List.replicate s 1
  let z := backward l c
  have mid : content c = d^2 := mid_content d y
  have dc : d ∣ content c := mid.symm ▸ (dvd_pow_self d (by decide : 2 ≠ 0))
  have same : pairCongruent d c (0,0) := by
    simpa [pairCongruent] using (content_dvd.mp dc)
  have first : pairCongruent d z (u s,v s) := by
    rw [← zero_seed]
    exact backward_congruent d l same
  have div : (d:ℤ) ∣ z.1 := by
    have low : (d:ℤ) ∣ z.1-u s := first.1
    simpa only [sub_add_cancel] using dvd_add low left.2.1
  have early := left.2.2 p pr pd
  have dem := Int.natCast_dvd_natCast.mpr pd
  have no : ¬(p:ℤ) ∣ z.2-d := by
    intro h
    have dy : (p:ℤ) ∣ z.2 := by simpa only [sub_add_cancel] using dvd_add h dem
    have dv : (p:ℤ) ∣ v s := by
      have diff : (p:ℤ) ∣ z.2-v s := dem.trans first.2
      simpa only [sub_sub_cancel] using dvd_sub dy diff
    exact lt_irrefl _ (early s (period_iff_offsets.mpr ⟨sp,dem.trans left.2.1,dv⟩))
  have power : p^(d.factorization p) ∣ d :=
    (pr.pow_dvd_iff_le_factorization left.1.pos.ne').mpr le_rfl
  rw [pre_iff]
  refine ⟨(local_step_iff pr left.1.pos.ne' room z).mpr
    ⟨(Int.natCast_dvd_natCast.mpr power).trans div,fun h ↦ no h.2⟩,?_,?_⟩
  · apply unit_model_to_power pr (signs_transport (congruent_weaken pd same) (in_units pr early))
    intro g mem
    rw [(List.mem_replicate.mp mem).2]
    exact fun h ↦ pr.ne_one (Nat.dvd_one.mp h)
  exact congrArg (Nat.gcd (p^k)) mid

theorem dividing (left : Good s d) (right : Good t d) (sp : 0 < s)
    (pr : p.Prime) (pd : p ∣ d) :
    ∃ a b : ℕ, Signs (modulus (joint d s t) p) (joint d s t) (a,b) := by
  let x : ℤ := ↑(d^2 : ℕ)
  let y := v t + (d:ℤ)
  have dy : y-v t=(d:ℤ) := by unfold y; ring
  have dx : (d:ℤ) ∣ x := Int.natCast_dvd_natCast.mpr (dvd_pow_self d (by decide : 2 ≠ 0))
  have hit : contact d t x y := ⟨dvd_sub dx right.2.1,by rw [dy]⟩
  have weak := Int.natCast_dvd_natCast.mpr pd
  have ph : contact p t x y := ⟨weak.trans hit.1,weak.trans hit.2⟩
  have room : d.factorization p < depth (joint d s t) p :=
    depth_above (show d ∈ joint d s t by simp [joint,threePath]) _
  apply join_at pr (dividing_pre left sp pr pd room y) hit
    (avoid_early ph (right.2.2 _ pr pd))
  intro m _ div
  exact Int.natCast_dvd_natCast.mp (dy ▸ div.2 : (m:ℤ) ∣ (d:ℤ))

end A351871.GapPisano.Join
