import Gaps.GapContact

/-! The four explicit conditions are necessary for the literal gcd word. -/
namespace A351871.GapPisano
open LargeGcdRefinement WordLift OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s h j a b i : ℕ}

theorem three_contacts (x y : ℤ) (dx : ((3:ℕ):ℤ)∣x) :
    contact 3 0 x y ∨ contact 3 2 x y ∨ contact 3 7 x y := by
  have sm : u 0=0 ∧ v 0=0 ∧ u 2=0 ∧ v 2= -1 ∧ u 7= -9 ∧ v 7=4 := by
    decide +kernel
  obtain ⟨eq1,eq2,eq3,eq4,eq5,eq6⟩ := sm
  unfold contact
  rw [eq1,eq2,eq3,eq4,eq5,eq6]
  omega

theorem condition_four (units : ∀ t < s,orbitGcd a b (i+1+t)=1)
    (left : 3∣orbitGcd a b i) (right : ¬3∣orbitGcd a b (i+1+s)) : s ≤ 6 := by
  have dx : 3∣(st a b (i+1)).1 := left.trans (Nat.gcd_dvd_right _ _)
  have miss (k : ℕ) (small : k ≤ s) :
      ¬contact 3 k ((st a b (i+1)).1:ℤ) ((st a b (i+1)).2:ℤ) := by
    intro hit
    have d := (actual_contact (s:=k) (i:=i+1) (a:=a) (b:=b)
      (fun t h ↦ units t (lt_of_lt_of_le h small))).mpr hit
    rcases small.eq_or_lt with rfl|lt
    · exact right d
    rw [units k lt] at d
    exact (by decide : ¬(3:ℕ)∣1) d
  by_contra! long
  rcases three_contacts _ ((st a b (i+1)).2:ℤ) (Int.natCast_dvd_natCast.mpr dx) with h|h|h
  · exact miss _ (by omega) h
  · exact miss _ (by omega) h
  exact miss _ (by omega) h

theorem necessary (ha : Odd a) (hb : Odd b) (sp : 0 < s)
    (units : ∀ t < s,orbitGcd a b (i+1+t)=1) :
    Criteria (orbitGcd a b i) s (orbitGcd a b (i+1+s)) :=
  ⟨gcd_across_unit_block_dvd units,fun _ pr last ↦ no_early pr.one_lt units last,
    condition_three ha hb sp units,condition_four units⟩

theorem path_labels (oh : Odd h) (oj : Odd j) (s : ℕ) : OddLabels (path h s j) := by
  intro g mem
  simp only [path,List.mem_cons,List.mem_append,List.mem_replicate,List.not_mem_nil,
    or_false] at mem
  rcases mem with rfl|⟨_,rfl⟩|rfl
  · exact oh
  · decide
  exact oj

theorem read_path (eq : orbitGcds a b i (path h s j).length=path h s j) :
    orbitGcd a b i=h ∧ (∀ t < s,orbitGcd a b (i+1+t)=1) ∧ orbitGcd a b (i+1+s)=j := by
  rw [show (path h s j).length=s+1+1 by simp [path],orbitGcds,path,List.cons.injEq] at eq
  exact ⟨eq.1,units_last eq.2⟩

theorem required (sp : 0 < s) (yes : Realizable (path h s j)) : Criteria h s j := by
  obtain ⟨a,b,oa,ob,w⟩ := yes
  obtain ⟨f,units,l⟩ := read_path w
  rw [← f,← l]
  exact necessary oa ob sp units

end A351871.GapPisano
