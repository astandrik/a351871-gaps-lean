import Gaps.RankExamples

/-!
The general word test follows mrkombat, Left to Solve 2392298.  This file
connects its executable Lean form to the closed test for a single gap.
-/
namespace A351871.GapPisano
open WordLift
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

/-- Eliminate the terminal residue search for the word h, 1^s, j. -/
theorem finite_iff_compatible (h s j : ℕ) (oh : Odd h) (oj : Odd j) :
    finiteWordTest (path h s j) = true ↔
      if s = 0 then h.Coprime (j / h.gcd j) else Criteria h s j :=
  (finite_gcd_word_iff (path h s j) (path_labels oh oj s)).symm.trans (prescribed oh oj)

/-- A positive control for the two coprime-endpoint examples in the paper. -/
theorem thirteen_nine_eleven :
    orbitGcds 845 143 0 11 = path 13 9 11 := by
  decide +kernel

/-- Same gap and terminal label, with coprime endpoints in each case. -/
theorem contrasting_words :
    Realizable (path 13 9 11) ∧ ¬Realizable (path 23 9 11) := by
  refine ⟨⟨845, 143, by decide, by decide, thirteen_nine_eleven⟩, ?_⟩
  rintro ⟨a, b, oa, ob, w⟩
  obtain ⟨left, middle, right⟩ := read_path w
  exact control_three ⟨a, b, oa.pos, ob.pos, oa, ob, left, middle, right⟩

end A351871.GapPisano
