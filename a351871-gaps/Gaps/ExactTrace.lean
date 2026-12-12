import Gaps.HeadSeamResidues
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic

/-! Local-to-global transfer of finite gcd words, following the question in
mrkombat, Left to Solve #2392298. We work first with a joint modulus. -/

namespace A351871.WordLift

open OMA.S_oeis_a351871 LargeGcdRefinement
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Point := ℤ × ℤ
def content (s : Point) : ℕ := s.1.natAbs.gcd s.2.natAbs
def OddPoint (s : Point) : Prop := s.1%2 = 1 ∧ s.2%2 = 1
def OddLabels (w : List ℕ) : Prop := ∀ g ∈ w, Odd g
def Exact (w : List ℕ) (terminal : Point) : Prop :=
  ∀ i : Fin w.length, content (backward (w.drop i.val) terminal) = w[i.val]
def Signs (m : ℕ) (w : List ℕ) (terminal : Point) : Prop :=
  ∀ i : Fin w.length, m.gcd (content (backward (w.drop i.val) terminal)) = m.gcd w[i.val]
def Realizable (w : List ℕ) : Prop :=
  ∃ x y : ℕ, Odd x ∧ Odd y ∧ orbitGcds x y 0 w.length = w

theorem content_dvd {m : ℕ} {s : Point} :
    m ∣ content s ↔ (m : ℤ) ∣ s.1 ∧ (m : ℤ) ∣ s.2 := by
  simp only [content, Nat.dvd_gcd_iff, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]

theorem same_content {m : ℕ} {s t : Point} (same : pairCongruent m s t) :
    m.gcd (content s) = m.gcd (content t) := by
  have cmp (d : ℕ) (dm : d ∣ m) : d ∣ content s ↔ d ∣ content t := by
    have cast := Int.natCast_dvd_natCast.mpr dm
    have a := cast.trans same.1
    have b := cast.trans same.2
    rw [content_dvd, content_dvd]
    constructor
    · rintro ⟨x,y⟩
      exact ⟨by simpa only [sub_sub_cancel] using dvd_sub x a,
             by simpa only [sub_sub_cancel] using dvd_sub y b⟩
    · rintro ⟨x,y⟩
      exact ⟨by simpa only [sub_add_cancel] using dvd_add a x,
             by simpa only [sub_add_cancel] using dvd_add b y⟩
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((cmp _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((cmp _ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))

theorem signs_transport {m : ℕ} {w : List ℕ} {s t : Point}
    (same : pairCongruent m s t) (passed : Signs m w t) : Signs m w s := by
  intro i
  exact (same_content (backward_congruent m (w.drop i.val) same)).trans (passed i)

theorem signs_iff {m : ℕ} {w : List ℕ} {s : Point} :
    Signs m w s ↔ segmentResidueCheck m s w = true := by
  induction w with
  | nil => simp [Signs, segmentResidueCheck]
  | cons g gs ih =>
    simp only [segmentResidueCheck, Bool.and_eq_true, decide_eq_true_eq, ← ih]
    constructor
    · intro test
      exact ⟨test ⟨0,by simp⟩,fun i ↦ test ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩⟩
    · rintro ⟨first,tail⟩ ⟨n,hn⟩
      cases n with
      | zero => exact first
      | succ k => exact tail ⟨k,by simpa using hn⟩

theorem odd_backward {w : List ℕ} {s : Point} (labels : OddLabels w) (odd : OddPoint s) :
    OddPoint (backward w s) := by
  induction w with
  | nil => exact odd
  | cons g gs ih =>
    have prev := ih (fun h mem ↦ labels h (List.mem_cons_of_mem _ mem))
    let a := backward gs s
    obtain ⟨x,y⟩ := (show OddPoint a from prev)
    obtain ⟨_,hg⟩ := labels g (by simp)
    have gmod : (g : ℤ)%2 = 1 := by omega
    change OddPoint (backwardStep g a)
    refine ⟨?_,x⟩
    change ((g : ℤ)*a.2-a.1-(g : ℤ)^2)%2 = 1
    have gy : (g*a.2)%2 = 1 := by rw [Int.mul_emod,gmod,y]; decide
    have gg : ((g:ℤ)^2)%2 = 1 := by rw [pow_two,Int.mul_emod,gmod]; decide
    omega

theorem mod_two_odd {m : ℕ} {s t : Point} (even : 2 ∣ m)
    (same : pairCongruent m s t) (odd : OddPoint t) : OddPoint s := by
  have div := Int.natCast_dvd_natCast.mpr even
  have a : (2 : ℤ) ∣ s.1 - t.1 := div.trans same.1
  have b : (2 : ℤ) ∣ s.2 - t.2 := div.trans same.2
  have x : s.1%2 = t.1%2 := (Int.modEq_iff_dvd.mpr a).symm
  have y : s.2%2 = t.2%2 := (Int.modEq_iff_dvd.mpr b).symm
  exact ⟨x.trans odd.1, y.trans odd.2⟩

theorem actual_signs {x y : ℕ} {w : List ℕ} (actual : orbitGcds x y 0 w.length = w) (m : ℕ) :
    Signs m w ((st x y w.length).1,(st x y w.length).2) := by
  have h := actual_segment_passes_residue_check m x y 0 w.length
    ((st x y w.length).1,(st x y w.length).2) (by simp [pairCongruent])
  rwa [actual, ← signs_iff] at h

theorem actual_terminal {x y : ℕ} (hx : Odd x) (hy : Odd y) (i : ℕ) :
    OddPoint ((st x y i).1,(st x y i).2) := by
  obtain ⟨⟨_,a⟩,⟨_,b⟩⟩ := odd_states hx hy i
  change ((st x y i).1 : ℤ)%2 = 1 ∧ ((st x y i).2 : ℤ)%2=1
  omega

/-- All gcds of the integral inverse trajectory are exact. A nonnegative start
therefore forces the same trajectory under the original natural recursion. -/
theorem exact_replay {w : List ℕ} {s : Point} {a b k : ℕ} (labels : OddLabels w)
    (eq : Exact w s) (initial : backward w s = (((st a b k).1:ℤ),((st a b k).2:ℤ))) :
    orbitGcds a b k w.length = w ∧
      ((↑(st a b (k+w.length)).1 : ℤ),(↑(st a b (k+w.length)).2 : ℤ)) = s := by
  induction w generalizing k with
  | nil => exact ⟨rfl,initial.symm⟩
  | cons g gs ih =>
    let endPair := backward gs s
    let x := (st a b k).1
    let y := (st a b k).2
    have first : content (backward (g::gs) s) = g := eq ⟨0,by simp⟩
    rw [initial] at first
    have gcdEq : orbitGcd a b k = g := by simpa [content,orbitGcd] using first
    have gp := (labels g (by simp)).pos
    have data : backwardStep g endPair = ((x:ℤ),(y:ℤ)) := initial
    have xEq : (g:ℤ)*endPair.2 - endPair.1 - (g:ℤ)^2 = x := congrArg Prod.fst data
    have yEq : endPair.1 = y := congrArg Prod.snd data
    have divides : g ∣ x+y := by
      rw [← gcdEq]
      exact Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
    have factor : (g:ℤ)*(((x+y)/g : ℕ):ℤ) = (x:ℤ)+y := by
      exact_mod_cast Nat.mul_div_cancel' divides
    have zEq : endPair.2 = (g:ℤ)+(((x+y)/g : ℕ):ℤ) := by
      apply mul_left_cancel₀ (show (g:ℤ) ≠ 0 by exact_mod_cast gp.ne')
      linear_combination xEq + yEq - factor
    have next : endPair = (((st a b (k+1)).1:ℤ),((st a b (k+1)).2:ℤ)) := by
      change endPair = ((y:ℤ),((orbitGcd a b k + (x+y)/orbitGcd a b k : ℕ) : ℤ))
      rw [gcdEq,Nat.cast_add]
      exact Prod.ext yEq zEq
    have tail : Exact gs s := fun i ↦ eq ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩
    obtain ⟨actual,last⟩ := ih (k := k+1) (fun d mem ↦ labels d (by simp [mem])) tail next
    constructor
    · rw [List.length_cons, orbitGcds, gcdEq, actual]
    · rwa [List.length_cons,show k+(gs.length+1)=k+1+gs.length by omega]

theorem exists_odd_start {w : List ℕ} {s : Point} (labels : OddLabels w)
    (exactLabels : Exact w s) (odd : OddPoint s)
    (x : 0 < (backward w s).1) (y : 0 < (backward w s).2) :
    Realizable w := by
  let a := (backward w s).1.toNat
  let b := (backward w s).2.toNat
  have initial : backward w s = ((a:ℤ),(b:ℤ)) :=
    Prod.ext (Int.toNat_of_nonneg x.le).symm (Int.toNat_of_nonneg y.le).symm
  have oddPair := odd_backward labels odd
  rw [initial] at oddPair
  have both : Odd a ∧ Odd b := by
    simp only [OddPoint] at oddPair
    rw [Nat.odd_iff,Nat.odd_iff]
    omega
  exact ⟨a,b,both.1,both.2,(exact_replay (a := a) (b := b) (k := 0)
    labels exactLabels initial).1⟩

end A351871.WordLift
