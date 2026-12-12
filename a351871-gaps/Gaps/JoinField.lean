import Gaps.Comparison

/-! Local residues for two gaps at primes outside the common endpoint. -/
namespace A351871.GapPisano.Join
open A351871.WordLift A351871.LargeGcdRefinement OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p s t d k : ℕ}

def down (w : ZMod p × ZMod p) : ZMod p × ZMod p := (w.2-w.1-1,w.1)

theorem down_injective (p : ℕ) : Function.Injective (down (p:=p)) := by
  rintro ⟨a,b⟩ ⟨c,e⟩ h
  simp only [down,Prod.mk.injEq] at h
  obtain ⟨eq,rfl⟩ := h
  exact Prod.ext rfl (sub_left_inj.mp (sub_left_inj.mp eq))

def form (x y : ZMod p) := (x+1)^2+(x+1)*(y+1)-(y+1)^2

def clear (x y : ZMod p) : Prop := form x y ≠ 1 ∧ form x y ≠ -1

def center (m x y : ZMod p) := m*y-x-m^2

/-- Conditions at the pair immediately after the middle label m. -/
def Safe (s : ℕ) (D m x y : ZMod p) : Prop :=
  x ≠ 0 ∧ clear x y ∧ clear (center m x y) x ∧
  (down^[s]) (center m x y,x) ≠ (0,D)

theorem neutral (s : ℕ) (D : ZMod p) [Fact p.Prime] : Safe s D 1 (-1) (-1) := by
  have fix : down ((-1,-1) : ZMod p × ZMod p) = (-1,-1) := by simp [down]
  have z : center (1:ZMod p) (-1) (-1) = -1 := by simp [center]
  unfold Safe
  rw [z,Function.iterate_fixed fix]
  simp [clear,form]

private theorem five_left (hs : Odd s) :
    (down^[s]) ((3,1) : ZMod 5 × ZMod 5) = (2,3) ∨
    (down^[s]) ((3,1) : ZMod 5 × ZMod 5) = (1,0) := by
  obtain ⟨n,rfl⟩ := hs
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [show 2*(n+1)+1=2+(2*n+1) by omega,Function.iterate_add_apply]
    rcases ih with h|h <;> rw [h] <;> decide +kernel

theorem five (hs : Odd s) (D : ZMod 5) : Safe s D 4 1 0 := by
  have c : center (4:ZMod 5) 1 0 = 3 := by decide +kernel
  unfold Safe
  rw [c]
  refine ⟨by decide,?_,?_,?_⟩
  · unfold clear
    decide +kernel
  · unfold clear
    decide +kernel
  rcases five_left hs with h|h <;> rw [h]
  · exact fun e ↦ (by decide : (2:ZMod 5) ≠ 0) (congrArg Prod.fst e)
  exact fun e ↦ (by decide : (1:ZMod 5) ≠ 0) (congrArg Prod.fst e)

private theorem nonsquareSeven : ∀ x : ZMod 7, x^2 ≠ -1 := by decide +kernel

section Counting
variable [Fact p.Prime]

def roots (f : ZMod p → ZMod p) (a : ZMod p) :=
  Finset.univ.filter fun y ↦ f y ^ 2 = a

theorem roots_card {f : ZMod p → ZMod p} (inj : Function.Injective f) (a : ZMod p) :
    (roots f a).card ≤ 2 := by
  rcases (roots f a).eq_empty_or_nonempty with h|⟨x,hx⟩
  · rw [h,Finset.card_empty]
    omega
  have eq := (Finset.mem_filter.mp hx).2
  refine le_trans (Finset.card_le_card_of_injOn f ?_ (inj.injOn)) (Finset.card_le_two
    (a:=f x) (b:= -f x))
  intro y hy
  have ys := (Finset.mem_filter.mp hy).2
  simpa only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] using
    (sq_eq_sq_iff_eq_or_eq_neg.mp (ys.trans eq.symm))

def bad (f : ZMod p → ZMod p) := roots f 1 ∪ roots f (-1)

theorem bad_card {f : ZMod p → ZMod p} (inj : Function.Injective f) :
    (bad f).card ≤ 4 :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add (roots_card inj _) (roots_card inj _))

theorem seven_card {f : ZMod p → ZMod p} (inj : Function.Injective f) (seven : p = 7) :
    (bad f).card ≤ 2 := by
  have no : ∀ x : ZMod p, x^2 ≠ -1 := by
    subst p
    exact nonsquareSeven
  have emp : roots f (-1) = ∅ := by
    ext x
    simp [roots,no]
  rw [bad,emp,Finset.union_empty]
  exact roots_card inj _

theorem large (s : ℕ) (D m : ZMod p) (nz : m ≠ 0) (gt : 5 < p) :
    ∃ y : ZMod p, Safe s D m (-1) y := by
  let f (y : ZMod p) := y+1
  let g (y : ZMod p) := center m (-1) y+1
  have fi : Function.Injective f := fun _ _ h ↦ add_right_cancel h
  have gi : Function.Injective g := by
    intro x y e
    unfold g center at e
    exact mul_left_cancel₀ nz (sub_left_inj.mp (sub_left_inj.mp (add_right_cancel e)))
  let fail := Finset.univ.filter fun y : ZMod p ↦
    (down^[s]) (center m (-1) y,-1) = (0,D)
  have one : fail.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have e := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    exact gi (congrArg (fun z ↦ z.1+1) ((down_injective p).iterate s e))
  have small : (bad f ∪ bad g ∪ fail).card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ,ZMod.card]
    have a := Finset.card_union_le (bad f) (bad g)
    have b := Finset.card_union_le (bad f ∪ bad g) fail
    by_cases h : p = 7
    · have h1 := seven_card fi h
      have h2 := seven_card gi h
      omega
    have lb : 11 ≤ p := by
      by_contra! h'
      have pr := Fact.out (p:=p.Prime)
      interval_cases p <;> contradiction
    have h1 := bad_card fi
    have h2 := bad_card gi
    omega
  obtain ⟨y,_,out⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  simp only [bad,roots,fail,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and] at out
  have a : (y+1)^2 ≠ 1 ∧ (y+1)^2 ≠ -1 :=
    ⟨fun h ↦ out (.inl (.inl (.inl h))),fun h ↦ out (.inl (.inl (.inr h)))⟩
  have b : (center m (-1) y+1)^2 ≠ 1 ∧ (center m (-1) y+1)^2 ≠ -1 :=
    ⟨fun h ↦ out (.inl (.inr (.inl h))),fun h ↦ out (.inl (.inr (.inr h)))⟩
  refine ⟨y,neg_ne_zero.mpr one_ne_zero,?_,?_,fun h ↦ out (.inr h)⟩
  · simp only [clear,form,neg_add_cancel,zero_pow (by decide : 2 ≠ 0),zero_mul,
      zero_add,zero_sub]
    exact ⟨fun h ↦ a.2 (neg_eq_iff_eq_neg.mp h),fun h ↦ a.1 (neg_inj.mp h)⟩
  simpa [clear,form] using b
end Counting

theorem exists_safe (pr : p.Prime) (gt : 2 < p) (hs : Odd s) {D : ZMod p} (nz : D ≠ 0) :
    ∃ x y, Safe s D (D^2) x y := by
  by_cases three : p=3
  · subst p
    have all : ∀ u : ZMod 3, u ≠ 0 → u^2=1 := by decide +kernel
    rw [all _ nz]
    exact ⟨_,_,neutral _ _⟩
  by_cases fivep : p=5
  · subst p
    have all : ∀ u : ZMod 5, u ≠ 0 → u^2=1 ∨ u^2=4 := by decide +kernel
    let : Fact (Nat.Prime 5) := ⟨pr⟩
    rcases all _ nz with h|h <;> rw [h]
    · exact ⟨_,_,neutral _ _⟩
    exact ⟨_,_,five hs _⟩
  have big : 5 < p := by
    by_contra! low
    interval_cases p <;> contradiction
  let : Fact p.Prime := ⟨pr⟩
  obtain ⟨y,ok⟩ := large s D (D^2) (pow_ne_zero _ nz) big
  exact ⟨_,y,ok⟩

end A351871.GapPisano.Join
