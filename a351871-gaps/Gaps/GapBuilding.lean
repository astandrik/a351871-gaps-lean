import Gaps.GapNecessary

/-! Constructing local integer witnesses, including all terminal multiplicities. -/
namespace A351871.GapPisano
open LargeGcdRefinement WordLift OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s h j a b i : ℕ}

variable {x y : ℤ}

theorem backward_surj (s : ℕ) (x y : ℤ) :
    ∃ z : WordLift.Point, backward (List.replicate s 1) z=(x,y) := by
  induction s generalizing x y with
  | zero => exact ⟨(x,y),rfl⟩
  | succ s ih =>
    obtain ⟨z,h⟩ := ih y (x+y+1)
    refine ⟨z,?_⟩
    rw [List.replicate_succ]
    change backwardStep 1 (backward (List.replicate s 1) z)=(x,y)
    rw [h]
    simp [backwardStep]
    ring

theorem final_surj {z : WordLift.Point} (div : j∣content z) :
    ∃ w : WordLift.Point, backward [j] w=z := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := content_dvd.mp div
  refine ⟨(z.2,(j:ℤ)+a+b),Prod.ext ?_ rfl⟩
  change (j:ℤ)*(j+a+b)-z.2-(j:ℤ)^2=z.1
  rw [ha,hb]
  ring

theorem unit_signs (pr : p.Prime) {z : WordLift.Point}
    (eq : backward (List.replicate s 1) z=(x,y))
    (clean : ∀ t < s, ¬contact p t x y) (k : ℕ) :
    Signs (p^k) (List.replicate s 1) z := by
  apply unit_model_to_power pr _ _ k
  · intro l
    have low : l.val < s := by simpa only [List.length_replicate] using l.isLt
    have sub := eq
    rw [show s=l.val+(s-l.val) by omega,List.replicate_add] at sub
    simp only [backward,List.foldr_append] at sub
    change backward (List.replicate l.val 1)
      (backward (List.replicate (s-l.val) 1) z)=(x,y) at sub
    rw [List.drop_replicate,List.getElem_replicate,Nat.gcd_one_right]
    apply pr.coprime_iff_not_dvd.mpr
    exact fun bad ↦ clean _ low ((terminal_iff sub).mp bad)
  intro g mem
  rw [(List.mem_replicate.mp mem).2]
  exact fun d ↦ pr.ne_one (Nat.dvd_one.mp d)

theorem reduce_point (mp : 0 < m) (z : WordLift.Point) :
    ∃ x y : ℕ, pairCongruent m ((x:ℤ),(y:ℤ)) z := by
  have one (u : ℤ) : (m:ℤ)∣((u%(m:ℤ)).toNat:ℤ)-u := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Int.dvd_emod_sub_self
  exact ⟨_,_,one z.1,one z.2⟩

theorem signs_of_point (pr : p.Prime) (hp : 0 < h)
    (compatible : contact j s x y)
    (head : ((p^h.factorization p:ℕ):ℤ)∣x)
    (first : ¬((p:ℤ)∣x ∧ (p:ℤ)∣y-h))
    (clean : ∀ t < s, ¬contact p t x y)
    (exactEnd : ∀ m : ℕ, m∣p^(depth (path h s j) p) → contact m s x y → m∣j) :
    ∃ a b : ℕ, Signs (modulus (path h s j) p) (path h s j) (a,b) := by
  obtain ⟨z,eq⟩ := backward_surj s x y
  have hit := (terminal_iff eq).mpr compatible
  obtain ⟨w,endp⟩ := final_surj hit
  let k := depth (path h s j) p
  have room : h.factorization p < k := depth_above (show h∈path h s j by simp [path]) _
  have ok : Signs (p^k) (path h s j) w := by
    rw [path,signs_cons,signs_append,endp]
    refine ⟨?_,unit_signs pr eq clean k,?_⟩
    · have entr : backward (List.replicate s 1++[j]) w=(x,y) := by
        rw [show backward (List.replicate s 1++[j]) w=
          backward (List.replicate s 1) (backward [j] w) by simp only [backward,List.foldr_append]]
        rw [endp,eq]
      rw [entr]
      apply (local_step_iff pr hp.ne' room _).mpr
      refine ⟨head,fun bad ↦ first ⟨?_,bad.2⟩⟩
      exact (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)).trans bad.1
    rw [signs_cons]
    refine ⟨?_,by simp [Signs]⟩
    change (p^k).gcd (content (backward [j] w))=(p^k).gcd j
    rw [endp]
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (exactEnd _ (Nat.gcd_dvd_left _ _)
        ((terminal_iff eq).mp (Nat.gcd_dvd_right _ _)))
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hit)
  obtain ⟨a,b,near⟩ := reduce_point (pow_pos pr.pos k) w
  exact ⟨a,b,signs_transport near ok⟩

end A351871.GapPisano
