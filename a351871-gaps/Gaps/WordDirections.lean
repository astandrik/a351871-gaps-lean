import Gaps.ExactTrace
import Gaps.WordCRT

namespace A351871.WordLift

open LargeGcdRefinement
set_option autoImplicit false
set_option maxHeartbeats 1500000

def translate (s h : Point) (k : ℤ) : Point := (s.1+k*h.1,s.2+k*h.2)
def linearStep (g : ℕ) (s : Point) : Point := (g*s.2-s.1,s.1)
def linear (w : List ℕ) (s : Point) : Point := w.foldr linearStep s
def cross (x y : Point) : ℤ := x.1*y.2-x.2*y.1

theorem translate_congruent (P H : Point) (m k : ℕ) :
    pairCongruent m (translate P H ((m : ℤ)*k)) P := by
  simp only [pairCongruent,translate,add_sub_cancel_left,mul_assoc]
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩

theorem backward_translate (w : List ℕ) (s h : Point) (k : ℤ) :
    backward w (translate s h k) = translate (backward w s) (linear w h) k := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    change backwardStep g (backward gs (translate s h k)) =
      translate (backwardStep g (backward gs s)) (linearStep g (linear gs h)) k
    rw [ih]
    apply Prod.ext <;> simp only [backwardStep,linearStep,translate]
    ring

theorem cross_translate (s h q : Point) (k : ℤ) :
    cross (translate s h k) q = cross s q + k * cross h q := by
  unfold cross translate
  dsimp only
  ring

theorem cross_transverse {w : List ℕ} (labels : OddLabels w)
    {h j : Point} (nonzero : cross h j ≠ 0) : cross (linear w h) (linear w j) ≠ 0 := by
  induction w with
  | nil => exact nonzero
  | cons g gs ih =>
    have step : cross (linear (g::gs) h) (linear (g::gs) j) =
        -(g:ℤ)*cross (linear gs h) (linear gs j) := by
      change cross (linearStep g (linear gs h)) (linearStep g (linear gs j)) = _
      simp only [cross,linearStep]
      ring
    rw [step]
    exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast (labels g (by simp)).pos.ne'))
      (ih (fun d hd ↦ labels d (List.mem_cons_of_mem _ hd)))

theorem linear_append (u v : List ℕ) (H : Point) :
    linear (u++v) H = linear u (linear v H) := List.foldr_append ..

def forwardStep (p : Point) (g : ℕ) : Point := (g*p.2,p.1+p.2)
def direction (w : List ℕ) (p : Point) : Point := w.foldl forwardStep p

theorem direction_positive {w : List ℕ} {u : Point} (labels : OddLabels w)
    (x : 0 < u.1) (y : 0 < u.2) : 0 < (direction w u).1 ∧ 0 < (direction w u).2 := by
  induction w generalizing u with
  | nil => exact ⟨x,y⟩
  | cons g gs ih =>
    have gp : (0:ℤ) < g := by exact_mod_cast (labels g (by simp)).pos
    exact ih (u := forwardStep u g) (fun d mem ↦ labels d (by simp [mem]))
      (mul_pos gp y) (add_pos x y)

theorem direction_lifts (w : List ℕ) (u : Point) :
    linear w (direction w u) = ((w.prod : ℤ)*u.1,(w.prod : ℤ)*u.2) := by
  induction w generalizing u with
  | nil => simp [direction,linear]
  | cons g gs ih =>
    change linearStep g (linear gs (direction gs (forwardStep u g))) = _
    rw [ih]
    apply Prod.ext <;> simp [linearStep,forwardStep] <;> ring

theorem content_linear_dvd {p : ℕ} {s : Point} (div : p ∣ content s) (w : List ℕ) :
    p ∣ content (linear w s) := by
  induction w with
  | nil => exact div
  | cons g gs ih =>
    obtain ⟨a,b⟩ := content_dvd.mp ih
    exact content_dvd.mpr ⟨dvd_sub (dvd_mul_of_dvd_right b (g:ℤ)) a,a⟩

theorem avoid_product {p m : ℕ} (prime : Nat.Prime p) (outside : ¬p ∣ m) {w : List ℕ}
    (inside : ∀ g ∈ w, g ∣ m) : ¬p ∣ w.prod := by
  induction w with
  | nil => simpa only [List.prod_nil] using prime.not_dvd_one
  | cons g gs ih =>
    rw [List.prod_cons,prime.dvd_mul]
    exact not_or.mpr ⟨fun div ↦ outside (div.trans (inside g (by simp))),
      ih (fun h mem ↦ inside h (by simp [mem]))⟩

theorem primitive_suffix {p m : ℕ} (prime : Nat.Prime p) (outside : ¬p ∣ m) {w : List ℕ}
    (inside : ∀ g ∈ w, g ∣ m) {x y : ℕ} (co : x.Coprime y) (i : ℕ) :
    ¬p ∣ content (linear (w.drop i) (direction w (x,y))) := by
  intro div
  have full := content_linear_dvd div (w.take i)
  rw [←linear_append, List.take_append_drop, direction_lifts] at full
  have divides : p ∣ (w.prod*x).gcd (w.prod*y) := by
    simpa only [content, ← Nat.cast_mul, Int.natAbs_natCast] using full
  rw [Nat.gcd_mul_left, co.gcd_eq_one, Nat.mul_one] at divides
  exact avoid_product prime outside inside divides

theorem perturb {w : List ℕ} (labels : OddLabels w) {m : ℕ} (positive : 0 < m)
    (P H : Point) (hy : 0 < H.2) :
    ∃ Q : Point, pairCongruent m Q P ∧ ∀ i : Fin w.length,
      cross (backward (w.drop i.val) Q) (linear (w.drop i.val) H) ≠ 0 := by
  let endpoint (j : Fin (w.length+1)) := translate P (1,0) ((m:ℤ)*j.val)
  let bad (i : Fin w.length) (j : Fin (w.length+1)) :=
    cross (backward (w.drop i.val) (endpoint j)) (linear (w.drop i.val) H) = 0
  have unique (i : Fin w.length) (j k : Fin (w.length+1)) (first : bad i j) (second : bad i k) :
      j=k := by
    have choices : OddLabels (w.drop i.val) :=
      fun g mem ↦ labels g (List.mem_of_mem_drop mem)
    have nz := cross_transverse choices (h := (1,0)) (j := H)
      (by simpa [cross] using hy.ne')
    unfold bad endpoint at first second
    rw [backward_translate, cross_translate] at first second
    have same := add_left_cancel (first.trans second.symm)
    have eq := mul_right_cancel₀ nz same
    have values := mul_left_cancel₀ (show (m:ℤ) ≠ 0 by exact_mod_cast positive.ne') eq
    exact Fin.ext (by exact_mod_cast values)
  obtain ⟨j, fits⟩ := skip_forbidden (Nat.lt_succ_self w.length) bad unique
  exact ⟨endpoint j, translate_congruent _ _ _ _, fits⟩

end A351871.WordLift
