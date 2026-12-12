import Gaps.GapPower
import Gaps.WordWitness
import Gaps.WordPrimeRule

/-! Local residues for d, s units, d. The full powers tested in
WordLift.LocalTests are retained at both nonunit positions. -/
namespace A351871.GapPisano
open LargeGcdRefinement WordLift
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

def word (d s : ℕ) := d::(List.replicate s 1++[d])
def Good (s d : ℕ) := Odd d ∧ (d:ℤ)∣u s ∧ ∀ p : ℕ, Nat.Prime p → p∣d → NoEarly p s

variable {p d s k : ℕ}

theorem mem_word {x : ℕ} (mem : x∈word d s) : x=d ∨ x=1 := by
  simp only [word,List.mem_cons,List.mem_append,List.mem_replicate] at mem
  tauto

theorem labels (odd : Odd d) (s : ℕ) : OddLabels (word d s) := by
  intro x mem
  rcases mem_word mem with rfl|rfl
  · exact odd
  decide

theorem zero_seed (s : ℕ) : backward (List.replicate s 1) (0,0)=(u s,v s) := by
  induction s with
  | zero => decide +kernel
  | succ s ih =>
    rw [List.replicate_succ]
    change backwardStep 1 (backward (List.replicate s 1) (0,0))=_
    rw [ih,(offsets_succ s).1,(offsets_succ s).2]
    simp [backwardStep]

theorem in_units (pr : p.Prime) (early : NoEarly p s) :
    Signs p (List.replicate s 1) (0,0) := by
  induction s with
  | zero => simp [Signs]
  | succ s ih =>
    rw [List.replicate_succ,signs_cons]
    refine ⟨?_,ih (fun t h ↦ lt_trans (Nat.lt_succ_self s) (early t h))⟩
    change p.gcd (content (backward (1::List.replicate s 1) (0,0)))=p.gcd 1
    rw [← List.replicate_succ, zero_seed,Nat.gcd_one_right]
    apply (pr.coprime_iff_not_dvd).mpr
    intro hit
    obtain ⟨a,b⟩ := content_dvd.mp hit
    exact (lt_irrefl _) (early _ (period_iff_offsets.mpr ⟨Nat.succ_pos _,a,b⟩))

private theorem end_step (d : ℕ) :
    backwardStep d ((d:ℤ),((d+2:ℕ):ℤ))=((d:ℤ),(d:ℤ)) := by
  refine Prod.ext ?_ rfl
  change (d:ℤ)*(↑(d+2:ℕ):ℤ)-d-(d:ℤ)^2=d
  push_cast
  ring

theorem inside (ok : Good s d) (sp : 0 < s) (pr : p.Prime) (pd : p∣d) :
    Signs (modulus (word d s) p) (word d s) ((d:ℤ),((d+2:ℕ):ℤ)) := by
  let z : WordLift.Point := ((d:ℤ),((d+2:ℕ):ℤ))
  let w := List.replicate s 1
  let x := backward (w++[d]) z
  have early := ok.2.2 p pr pd
  have same : pairCongruent d (backward [d] z) (0,0) := by
    change pairCongruent d (backwardStep d ((d:ℤ),((d+2:ℕ):ℤ))) (0,0)
    rw [end_step]
    simp [pairCongruent]
  have first : pairCongruent d x (u s,v s) := by
    rw [← zero_seed]
    have eq : x=backward w (backward [d] z) := by simp only [x,backward,List.foldr_append]
    rw [eq]
    exact backward_congruent d w same
  have div : (d:ℤ)∣x.1 := by
    have low : (d:ℤ)∣x.1-u s := first.1
    simpa only [sub_add_cancel] using dvd_add low ok.2.1
  have dem : (p:ℤ)∣(d:ℤ) := Int.natCast_dvd_natCast.mpr pd
  have no : ¬(p:ℤ)∣x.2-d := by
    intro h
    have dy : (p:ℤ)∣x.2 := by simpa only [sub_add_cancel] using dvd_add h dem
    have dv : (p:ℤ)∣v s := by
      have diff : (p:ℤ)∣x.2-v s := dem.trans first.2
      simpa only [sub_sub_cancel] using dvd_sub dy diff
    exact lt_irrefl _ (early s (period_iff_offsets.mpr ⟨sp,dem.trans ok.2.1,dv⟩))
  let e := depth (word d s) p
  have room : d.factorization p < e := depth_above (show d∈word d s by simp [word]) _
  have dp := ok.1.pos
  have power : p^(d.factorization p) ∣ d := (pr.pow_dvd_iff_le_factorization dp.ne').mpr le_rfl
  change Signs (p^e) (d::(w++[d])) z
  rw [signs_cons,signs_append,signs_cons]
  refine ⟨?_,?_,?_,by simp [Signs]⟩
  · apply (local_step_iff pr dp.ne' room x).mpr
    exact ⟨(Int.natCast_dvd_natCast.mpr power).trans div,fun h ↦ no h.2⟩
  · apply unit_model_to_power pr (signs_transport (congruent_weaken pd same) (in_units pr early))
    intro g mem
    have eq := List.mem_replicate.mp mem
    rw [eq.2]
    exact fun h ↦ pr.ne_one (Nat.dvd_one.mp h)
  change (p^e).gcd (content (backwardStep d ((d:ℤ),((d+2:ℕ):ℤ))))=_
  rw [end_step]
  simp [content]

end A351871.GapPisano
