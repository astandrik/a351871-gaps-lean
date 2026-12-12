import Gaps.ActivePrime
import Mathlib.Data.List.Induction

namespace A351871.WordLift

open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 1500000

def mask (w : List ℕ) := w.map fun g ↦ decide (g = 1)

/-- The three bounds are deliberately coarse. Their role is to place each newly
introduced prime beyond all old offsets and all possible later unit suffixes. -/
def budget (n k : ℕ) (w : List ℕ) :=
  let height := Finset.univ.sup (fun i : Fin w.length ↦
    content (backward (w.drop i.val) (0,0)))
  max (max n 2) (max k (max (w.prod*w.prod) (max (3*2^n) height)))

structure Prepared (n k : ℕ) (w : List ℕ) : Prop where
  odd : OddLabels w
  large : ∀ g ∈ w, g = 1 ∨ k < g
  pairwise : w.Pairwise Nat.Coprime
  neutral : ∀ p : ℕ, 0 < p → p ≤ max n 2 → Neutral p w
  marked : ∀ p : ℕ, Nat.Prime p → p ∣ w.prod → 3*2^n < p ∧ Tagged p w

theorem offset_content_pos {w : List ℕ} (labels : OddLabels w)
    (i : Fin w.length) : 0 < content (backward (w.drop i.val) (0,0)) := by
  let v := w.drop i.val
  have length : 0 < v.length := by
    have := i.isLt
    simp only [v,List.length_drop]
    omega
  have notEmpty : v ≠ [] := List.ne_nil_of_length_pos length
  have low := backward_offsets_not_nonnegative v notEmpty (fun g mem ↦
    (labels g (List.mem_of_mem_drop mem)).pos)
  by_contra! h
  have zero : content (backward v (0,0)) = 0 := Nat.eq_zero_of_le_zero h
  simp only [content,backward_eq_affine,mul_zero,add_zero,zero_add,Nat.gcd_eq_zero_iff,
    Int.natAbs_eq_zero] at zero
  exact low ⟨le_of_eq zero.1.symm,le_of_eq zero.2.symm⟩

theorem large_prime_safe_zero {w : List ℕ} {n k p : ℕ}
    (labels : OddLabels w) (prime : Nat.Prime p) (large : budget n k w < p)
    (miss : ∀ g ∈ w, ¬p ∣ g) : Signs p w (0,0) := by
  intro i
  have limit : content (backward (w.drop i.val) (0,0)) ≤ budget n k w := by
    have cap := Finset.le_sup (f := fun j : Fin w.length ↦
      content (backward (w.drop j.val) (0,0))) (Finset.mem_univ i)
    unfold budget
    exact cap.trans (le_trans (le_max_right ..) (le_trans (le_max_right ..)
      (le_trans (le_max_right ..) (le_max_right ..))))
  have excludes : ¬p ∣ content (backward (w.drop i.val) (0,0)) :=
    fun d ↦ (limit.trans_lt large).not_ge (Nat.le_of_dvd (offset_content_pos labels i) d)
  exact (prime.coprime_iff_not_dvd.mpr excludes).gcd_eq_one.trans
    (prime.coprime_iff_not_dvd.mpr (miss _ (List.getElem_mem i.isLt))).gcd_eq_one.symm

private theorem product_pos {w : List ℕ} (odd : OddLabels w) : 0 < w.prod := by
  induction w with
  | nil => decide
  | cons g gs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (odd g (by simp)).pos (ih (fun h mem ↦ odd h (by simp [mem])))

theorem append_ready {w : List ℕ} {n k g : ℕ} (ready : Prepared n k w)
    (lower : g = 1 ∨ k < g) (one : ∀ d, 0 < d → d ≤ budget n k w → g ≡ 1 [MOD d])
    (newPrime : ∀ p, Nat.Prime p → p ∣ g → budget n k w < p) :
    Prepared n k (w++[g]) := by
  have budgetBound : max n 2 ≤ budget n k w := le_max_left ..
  have squareBound : w.prod*w.prod ≤ budget n k w := by
    unfold budget
    exact le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))
  have beforeSmall (h : ℕ) (mem : h ∈ w) : h ≤ w.prod :=
    Nat.le_of_dvd (product_pos ready.odd) (List.dvd_prod mem)
  have oldBound (h : ℕ) (mem : h ∈ w) : h ≤ budget n k w :=
    le_trans (beforeSmall h mem)
      (le_trans (Nat.le_mul_of_pos_right _ (product_pos ready.odd)) squareBound)
  have odd : Odd g := Nat.odd_iff.mpr (one 2 (by decide)
    ((le_max_right ..).trans budgetBound))
  constructor
  · intro h mem
    rcases List.mem_append.mp mem with old|last
    · exact ready.odd _ old
    · exact List.mem_singleton.mp last ▸ odd
  · intro h mem
    rcases List.mem_append.mp mem with old|last
    · exact ready.large _ old
    · exact List.mem_singleton.mp last ▸ lower
  · rw [List.pairwise_append]
    refine ⟨ready.pairwise,by simp,?_⟩
    intro h hm u hu
    have eq := List.mem_singleton.mp hu
    subst u
    have rem := one h (ready.odd h hm).pos (oldBound h hm)
    rw [Nat.Coprime,Nat.gcd_rec,show g%h=1%h from rem, ← Nat.gcd_rec]
    simp
  · intro p prime under h mem
    rcases List.mem_append.mp mem with old|last
    · exact ready.neutral p prime under h old
    · have eq := List.mem_singleton.mp last
      rw [eq]
      exact one p prime (under.trans budgetBound)
  · intro p prime div
    rw [List.prod_append,List.prod_singleton,prime.dvd_mul] at div
    rcases div with old|last
    · obtain ⟨hi,left,label,tail,eq,pm,early,zero,late⟩ := ready.marked p prime old
      have inside : label ∈ w := by rw [eq];simp
      have small := Nat.mul_le_mul (beforeSmall label inside) (beforeSmall label inside)
      refine ⟨hi,left,label,tail++[g],?_,pm,early,zero,?_⟩
      · rw [eq,List.append_assoc,List.cons_append]
      · intro h mem
        rcases List.mem_append.mp mem with prev|final
        · exact late _ prev
        · rw [List.mem_singleton.mp final]
          exact one _ (Nat.mul_pos (ready.odd label inside).pos (ready.odd label inside).pos)
            (small.trans squareBound)
    · have high := newPrime p prime last
      have before (h : ℕ) (mem : h ∈ w) : ¬p ∣ h :=
        fun d ↦ (lt_of_le_of_lt (oldBound h mem) high).not_ge (Nat.le_of_dvd (ready.odd h mem).pos d)
      have cap : 3*2^n ≤ budget n k w := by
        unfold budget
        exact le_trans (le_max_left ..) (le_trans (le_max_right ..)
          (le_trans (le_max_right ..) (le_max_right ..)))
      exact ⟨cap.trans_lt high,w,g,[],rfl,last,before,large_prime_safe_zero ready.odd prime high before,
        by simp [Neutral]⟩

theorem build_mask (n k : ℕ) (bits : List Bool) :
    ∃ w, mask w = bits ∧ Prepared n k w := by
  induction bits using List.reverseRecOn with
  | nil =>
    refine ⟨[],rfl,?_,?_,by simp,?_,?_⟩
    · simp [OddLabels]
    · simp
    · simp [Neutral]
    · intro p prime divides
      exact False.elim (prime.not_dvd_one divides)
  | append_singleton bits bit ih =>
    obtain ⟨w,maskEq,ready⟩ := ih
    cases bit with
    | true =>
      refine ⟨w++[1],?_,append_ready ready (Or.inl rfl) (fun _ _ _ ↦ Nat.ModEq.refl _) ?_⟩
      · simp [mask, ← maskEq]
      · exact fun p prime div ↦ False.elim (prime.not_dvd_one div)
    | false =>
      let B := budget n k w
      let g := B.factorial+1
      have lower : k < g := Nat.lt_succ_of_le ((show k ≤ B from
        le_trans (le_max_left ..) (le_max_right ..)).trans (Nat.self_le_factorial B))
      have ne : g ≠ 1 := by have := Nat.factorial_pos B; dsimp [g]; omega
      refine ⟨w++[g],?_,append_ready ready (Or.inr lower) ?_ ?_⟩
      · simp [mask, ← maskEq,ne]
      · intro d pos limit
        have div : d ∣ B.factorial := Nat.dvd_factorial pos limit
        apply Nat.modEq_iff_dvd.mpr
        have neg : (d:ℤ) ∣ -(B.factorial:ℤ) := dvd_neg.mpr (Int.natCast_dvd_natCast.mpr div)
        rwa [show ((1:ℕ):ℤ)-(g:ℤ) = -(B.factorial:ℤ) by dsimp [g];omega]
      · intro p prime divides
        by_contra! le
        have prev : p ∣ B.factorial := Nat.dvd_factorial prime.pos le
        exact prime.not_dvd_one ((Nat.dvd_add_iff_right prev).mpr divides)

theorem arbitrary_binary_mask (bits : List Bool) (k : ℕ) :
    ∃ w : List ℕ, mask w = bits ∧ w.Pairwise Nat.Coprime ∧ (∀ g ∈ w, g = 1 ∨ k < g) ∧
      ∀ u v : ℕ, 0 < u → 0 < v → u.Coprime v → OnRay w u v := by
  obtain ⟨w,eq,ready⟩ := build_mask bits.length k bits
  have size : bits.length = w.length := by rw [← eq, mask, List.length_map]
  rw [size] at ready
  have good := certificates_imply_local ready.odd (fun p hp ↦ ready.neutral p hp.pos) ready.marked
  exact ⟨w,eq,ready.pairwise,ready.large,fun _ _ up vp co ↦ local_to_ray ready.odd good up vp co⟩

end A351871.WordLift
