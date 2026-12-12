import Gaps.RankConsecutive

/-! Kernel checks for unequal lengths, including the smallest possible pair. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s r h j a b i d : ℕ}

open WordLift

def threePath (h s j t d : ℕ) := h::(List.replicate s 1++path j t d)

theorem shortest :
    orbitGcds 1127 35 0 29=threePath 7 11 7 15 7 ∧
    st 1127 35 1=(35,173) ∧ st 1127 35 13=(28259,6539) := by
  decide +kernel

theorem shortest_rev :
    orbitGcds 4277 287 0 29=threePath 7 15 7 11 7 := by
  decide +kernel

theorem five_change :
    orbitGcds 235 3305 0 35=threePath 5 13 25 19 5 ∧
    st 235 3305 1=(3305,713) ∧ st 235 3305 15=(1039475,67301) := by
  decide +kernel

theorem five_rev :
    orbitGcds 1915 1415 0 35=threePath 5 19 25 13 5 := by
  decide +kernel

theorem examples :
    Realizable (threePath 7 11 7 15 7) ∧ Realizable (threePath 7 15 7 11 7) ∧
    Realizable (threePath 5 13 25 19 5) ∧ Realizable (threePath 5 19 25 13 5) := by
  exact ⟨⟨1127,35,by decide,by decide,shortest.1⟩,
    ⟨4277,287,by decide,by decide,shortest_rev⟩,⟨235,3305,by decide,by decide,five_change.1⟩,
    ⟨1915,1415,by decide,by decide,five_rev⟩⟩

theorem no_constant_five (left : ∀ n < 13,orbitGcd a b (i+n)=1)
    (right : ∀ n < 19,orbitGcd a b (i+13+1+n)=1) : orbitGcd a b (i+13) ≠ 5 := by
  have one := between_two (by decide : 8 ≤ 13) (by decide : 8 ≤ 19) left right
  omega

end A351871.GapPisano
