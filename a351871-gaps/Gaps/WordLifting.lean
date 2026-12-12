import Gaps.WordSieve

namespace A351871.WordLift

open LargeGcdRefinement OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- All starts in one arithmetic progression along a prescribed positive ray
realize the same finite word of actual, rather than effective, gcds. -/
def OnRay (w : List ℕ) (u v : ℕ) : Prop :=
  ∃ x y k : ℕ, 0 < k ∧ ∀ j : ℕ, Odd (x+j*k*u) ∧ Odd (y+j*k*v) ∧
    orbitGcds (x+j*k*u) (y+j*k*v) 0 w.length = w

private theorem fixed_spacing (v h : Point) {d m t u : ℕ}
    (multiple : (cross v h).natAbs ∣ d) (congruent : t ≡ u [MOD d]) :
    content (translate v h ((m:ℤ)*t)) = content (translate v h ((m:ℤ)*u)) := by
  have common (k : ℕ) : content (translate v h ((m:ℤ)*k)) ∣ d := by
    have div := content_dvd_cross (v := v) (h := h) (k := (m:ℤ)*k)
      (dvd_refl (content (translate v h ((m:ℤ)*k))))
    have natural := Int.natAbs_dvd_natAbs.mpr div
    rw [Int.natAbs_natCast] at natural
    exact natural.trans multiple
  have shift : pairCongruent d (translate v h ((m:ℤ)*t)) (translate v h ((m:ℤ)*u)) := by
    have delta := dvd_mul_of_dvd_right (Nat.modEq_iff_dvd.mp congruent.symm) (m:ℤ)
    have identity (a b : ℤ) : a+(m:ℤ)*t*b-(a+(m:ℤ)*u*b) = (m:ℤ)*((t:ℤ)-u)*b := by ring
    simp only [pairCongruent,translate,identity]
    exact ⟨dvd_mul_of_dvd_left delta _,dvd_mul_of_dvd_left delta _⟩
  have same := same_content shift
  rwa [Nat.gcd_eq_right (common t), Nat.gcd_eq_right (common u)] at same

private theorem product_positive {w : List ℕ} (labels : OddLabels w) : 0 < w.prod := by
  induction w with
  | nil => decide
  | cons g gs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (labels g (by simp)).pos (ih (fun h mem ↦ labels h (by simp [mem])))

private theorem growing {m t c : ℕ} {a : ℤ} (mp : 0 < m) (cp : 0 < c)
    (large : a.natAbs < t) : 0 < a+(m:ℤ)*t*c := by
  have left := Nat.le_mul_of_pos_left t mp
  have right := Nat.le_mul_of_pos_right (m*t) cp
  have high : (t:ℤ) ≤ (m:ℤ)*t*c := by exact_mod_cast left.trans right
  omega

theorem on_ray_through {m : ℕ} {w : List ℕ} {terminal : Point}
    (labels : OddLabels w) (cover : Covers m w)
    (odd : OddPoint terminal) (passed : Signs m w terminal)
    {u v : ℕ} (up : 0 < u) (vp : 0 < v) (co : u.Coprime v) :
    ∃ x y k : ℕ, 0 < k ∧ ∀ j : ℕ, Odd (x+j*k*u) ∧ Odd (y+j*k*v) ∧
      orbitGcds (x+j*k*u) (y+j*k*v) 0 w.length = w ∧
      pairCongruent m (↑(x+j*k*u),↑(y+j*k*v)) (backward w terminal) := by
  let H := direction w ((u:ℤ),(v:ℤ))
  have vertical : 0 < H.2 := (direction_positive (u := ((u:ℤ),(v:ℤ))) labels
    (by simpa using up) (by simpa using vp)).2
  obtain ⟨Q,qNear,nz⟩ := perturb labels cover.positive terminal H vertical
  let p (i : Fin w.length) := backward (w.drop i.val) Q
  let h (i : Fin w.length) := linear (w.drop i.val) H
  let d := ∏ i : Fin w.length, (cross (p i) (h i)).natAbs
  have dp : 0 < d := Finset.prod_pos fun i _ ↦ Int.natAbs_pos.mpr (nz i)
  let start := backward w Q
  let minimum := start.1.natAbs+start.2.natAbs+1
  obtain ⟨t,large,allowed⟩ := avoid_exterior m w.length p h cover.small
    (fun _ prime outside i ↦ primitive_suffix prime outside cover.labels co i.val) nz minimum
  let finish (s : ℕ) := translate Q H ((m:ℤ)*s)
  have shifts (s : ℕ) : pairCongruent m (finish s) Q := translate_congruent _ _ _ _
  have parity (s : ℕ) : OddPoint (finish s) :=
    mod_two_odd cover.even (shifts s) (mod_two_odd cover.even qNear odd)
  have first : Exact w (finish t) := by
    have test := signs_transport (shifts t) (signs_transport qNear passed)
    intro i
    refine exact_content cover (List.getElem_mem i.isLt) (test i) ?_
    intro prime pr div
    unfold finish at div
    rw [backward_translate] at div
    exact allowed i prime pr div
  have all (j : ℕ) : Exact w (finish (t+j*d)) := by
    intro i
    have multiple : (cross (p i) (h i)).natAbs ∣ d :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
    have residue : t+j*d ≡ t [MOD d] := Nat.add_mul_mod_self_right _ _ _
    have stable := fixed_spacing (m := m) (p i) (h i) multiple residue
    unfold finish
    rw [backward_translate, stable]
    have exactT := first i
    unfold finish at exactT
    rwa [backward_translate] at exactT
  let stepSize := m*d*w.prod
  let x := start.1+(m:ℤ)*t*(↑(w.prod*u))
  let y := start.2+(m:ℤ)*t*(↑(w.prod*v))
  have prod := product_positive labels
  have xp : 0 < x := growing cover.positive (Nat.mul_pos prod up) (by dsimp [minimum] at large; omega)
  have yp : 0 < y := growing cover.positive (Nat.mul_pos prod vp) (by dsimp [minimum] at large; omega)
  refine ⟨x.toNat,y.toNat,stepSize,Nat.mul_pos (Nat.mul_pos cover.positive dp) prod,?_⟩
  intro j
  let X := x.toNat+j*stepSize*u
  let Y := y.toNat+j*stepSize*v
  have initial : backward w (finish (t+j*d)) = ((X:ℤ),(Y:ℤ)) := by
    unfold finish H
    rw [backward_translate,direction_lifts]
    apply Prod.ext
    · simp only [translate,X,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg xp.le]
      dsimp [x,stepSize,start]
      push_cast
      ring
    · simp only [translate,Y,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg yp.le]
      dsimp [y,stepSize,start]
      push_cast
      ring
  have inputOdd := odd_backward labels (parity (t+j*d))
  rw [initial] at inputOdd
  have both : Odd X ∧ Odd Y := by
    simp only [OddPoint] at inputOdd
    rw [Nat.odd_iff,Nat.odd_iff]
    omega
  have near : pairCongruent m (finish (t+j*d)) terminal := by
    obtain ⟨hx,hy⟩ := shifts (t+j*d)
    exact ⟨by simpa only [sub_add_sub_cancel] using dvd_add hx qNear.1,
           by simpa only [sub_add_sub_cancel] using dvd_add hy qNear.2⟩
  have startNear := backward_congruent m w near
  rw [initial] at startNear
  exact ⟨both.1,both.2,(exact_replay (a := X) (b := Y) (k := 0) labels (all j) initial).1,startNear⟩

theorem on_ray {m : ℕ} {w : List ℕ} {terminal : Point}
    (labels : OddLabels w) (cover : Covers m w)
    (odd : OddPoint terminal) (passed : Signs m w terminal)
    {u v : ℕ} (up : 0 < u) (vp : 0 < v) (co : u.Coprime v) : OnRay w u v := by
  obtain ⟨x,y,k,hk,all⟩ := on_ray_through labels cover odd passed up vp co
  exact ⟨x,y,k,hk,fun j ↦ ⟨(all j).1,(all j).2.1,(all j).2.2.1⟩⟩

theorem realizable_iff_signs {m : ℕ} {w : List ℕ} (labels : OddLabels w) (cover : Covers m w) :
    Realizable w ↔ ∃ z, OddPoint z ∧ Signs m w z := by
  constructor
  · rintro ⟨x,y,hx,hy,eq⟩
    exact ⟨_,actual_terminal hx hy w.length,actual_signs eq m⟩
  · rintro ⟨terminal,odd,passed⟩
    obtain ⟨x,y,k,_,orbit⟩ := on_ray labels cover odd passed
      (by decide : 0 < 1) (by decide : 0 < 1) (by decide)
    exact ⟨_,_,orbit 0⟩

end A351871.WordLift
