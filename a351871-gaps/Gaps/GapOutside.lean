import Gaps.GapLocal

/-! Local residues outside d. The shifted zero pair is fixed by all
unit steps. One terminal congruence realizes that preimage on demand. -/
namespace A351871.GapPisano
open LargeGcdRefinement WordLift
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p d s : ℕ}

private theorem first_coord {z : WordLift.Point} (pr : p.Prime) (avoid : ¬p∣d)
    (low : (p:ℤ) ∣ z.1-(-1)) :
    p.gcd (content (backwardStep d z))=p.gcd d := by
  have cop : p.Coprime (content (backwardStep d z)) := by
    apply pr.coprime_iff_not_dvd.mpr
    intro bad
    have right : (p:ℤ)∣z.1 := (content_dvd.mp bad).2
    have one := dvd_sub low right
    rw [show z.1- -1-z.1=1 by ring] at one
    have := Int.le_of_dvd (by decide : (0:ℤ) < 1) one
    have := pr.one_lt
    omega
  rw [cop.gcd_eq_one,(pr.coprime_iff_not_dvd.mpr avoid).gcd_eq_one]

private theorem preimage (pr : p.Prime) (avoid : ¬p∣d) :
    ∃ x y : ℕ, pairCongruent p (backward [d] (x,y)) (-1,-1) := by
  let r := -2*Nat.gcdA d p
  let k := (r%(p:ℤ)).toNat
  have pos := pr.one_lt
  have km : (k:ℤ)=r%(p:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have mod : (k:ℤ)≡r [ZMOD (p:ℤ)] := by
    rw [km]
    exact Int.emod_emod _ _
  have g : d.gcd p=1 := (pr.coprime_iff_not_dvd.mpr avoid).symm.gcd_eq_one
  have bez := Nat.gcd_eq_gcd_ab d p
  rw [g,Nat.cast_one] at bez
  have step : (p:ℤ) ∣ (d:ℤ)*r+2 := by
    refine ⟨2*Nat.gcdB d p,?_⟩
    unfold r
    linear_combination 2*bez
  have diff : (p:ℤ) ∣ (d:ℤ)*k+2 := ((mod.mul_left d).add_right 2).dvd_iff.mpr step
  refine ⟨p-1,d+k,?_,?_⟩
  · change (p:ℤ)∣ (d:ℤ)*((d+k:ℕ):ℤ)-((p-1:ℕ):ℤ)-(d:ℤ)^2-(-1)
    rw [Nat.cast_add, Nat.cast_sub (show 1 ≤ p by omega),Nat.cast_one]
    rw [show (d:ℤ)*(d+(k:ℤ))-(p-1)-(d:ℤ)^2-(-1)=(d:ℤ)*k+2-p by ring]
    exact dvd_sub diff (dvd_refl (p:ℤ))
  change (p:ℤ)∣((p-1:ℕ):ℤ)-(-1)
  rw [show ((p-1:ℕ):ℤ)-(-1)=(p:ℤ) by omega]

theorem outside (pr : p.Prime) (avoid : ¬p∣d) (s k : ℕ) :
    ∃ x y : ℕ, Signs (p^k) (word d s) (x,y) := by
  obtain ⟨x,y,h⟩ := preimage pr avoid
  let z : WordLift.Point := (x,y)
  let w := List.replicate s 1
  have unit : ∀ l∈w, l≡1 [MOD p] := by
    intro l mem
    rw [(List.mem_replicate.mp mem).2]
  obtain ⟨init,model⟩ := all_one_witness pr unit
  have near : pairCongruent p (backward (w++[d]) z) (-1,-1) := by
    rw [show backward (w++[d]) z=backward w (backward [d] z) by simp only [backward,List.foldr_append]]
    exact congruent_trans (backward_congruent p w h) init
  have notdiv : ∀ l∈word d s, ¬p∣l := by
    intro l mem
    rcases mem_word mem with rfl|rfl
    · exact avoid
    exact fun h ↦ pr.ne_one (Nat.dvd_one.mp h)
  refine ⟨x,y,unit_model_to_power pr ?_ notdiv k⟩
  change Signs p (d::(w++[d])) z
  rw [signs_cons,signs_append,signs_cons]
  refine ⟨first_coord pr avoid near.1,signs_transport h model,?_,by simp [Signs]⟩
  have same := same_content h
  rw [show content (-1,-1)=1 by decide,Nat.gcd_one_right] at same
  exact same.trans (pr.coprime_iff_not_dvd.mpr avoid).gcd_eq_one.symm

theorem local_tests (ok : Good s d) (sp : 0 < s) : LocalTests (word d s) := by
  intro p mem
  have pr := ((mem_testPrimes (labels ok.1 s) p).mp mem).1
  by_cases two : p=2
  · refine small_prime_witness pr ?_ _
    intro g hg
    have odd := labels ok.1 s g hg
    rw [two]
    exact Nat.odd_iff.mp odd
  by_cases pd : p∣d
  · exact ⟨d,d+2,fun h ↦ (two h).elim,inside ok sp pr pd⟩
  obtain ⟨x,y,pass⟩ := outside pr pd s (depth (word d s) p)
  exact ⟨x,y,fun h ↦ (two h).elim,pass⟩

theorem attain (ok : Good s d) (sp : 0 < s) : OnRay (word d s) 1 1 :=
  local_to_ray (labels ok.1 s) (local_tests ok sp) (by decide) (by decide) (by decide)

end A351871.GapPisano
