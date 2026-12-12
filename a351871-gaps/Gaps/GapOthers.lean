import Gaps.GapAvoid

/-! All remaining primes and the simultaneous Chinese remainder lifting. -/
namespace A351871.GapPisano
open LargeGcdRefinement WordLift OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s h j a b i : ℕ}

theorem absence_exact {x y : ℤ} (pr : p.Prime) (miss : ¬contact p s x y)
    (div : m∣p^k) (hit : contact m s x y) : m=1 := by
  obtain ⟨e,_,rfl⟩ := (Nat.dvd_prime_pow pr).mp div
  cases e with
  | zero => exact pow_zero _
  | succ e =>
    have d := Int.natCast_dvd_natCast.mpr (dvd_pow_self p (Nat.succ_ne_zero e))
    exact False.elim (miss ⟨d.trans hit.1,d.trans hit.2⟩)

theorem signs_away {x y : ℤ} (pr : p.Prime) (hp : 0 < h)
    (compatible : contact j s x y)
    (head : ((p^h.factorization p:ℕ):ℤ)∣x)
    (first : ¬((p:ℤ)∣x ∧ (p:ℤ)∣y-h))
    (clean : ∀ t ≤ s, ¬contact p t x y) :
    ∃ a b : ℕ, Signs (modulus (path h s j) p) (path h s j) (a,b) := by
  apply signs_of_point pr hp compatible head first (fun t ht ↦ clean t ht.le)
  intro m dv hit
  rw [absence_exact pr (clean s le_rfl) dv hit]
  exact one_dvd _

theorem away_left (pr : p.Prime) (gt : 2 < p) (hp : 0 < h) (pj : ¬p∣j)
    (ph : p∣h) (c : Criteria h s j) :
    ∃ a b : ℕ, Signs (modulus (path h s j) p) (path h s j) (a,b) := by
  obtain ⟨x,hx,jx⟩ := bezout_point c.1
  obtain ⟨r,nz,avoid⟩ := choose_away pr gt pj ph c
  obtain ⟨y,yr,jy⟩ := dual_target pr pj r (v s)
  have pd := Int.natCast_dvd_natCast.mpr ph
  have xz : x≡0 [ZMOD (p:ℤ)] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,sub_zero]
    exact pd.trans hx
  have d := (pr.pow_dvd_iff_le_factorization hp.ne').mpr le_rfl
  refine signs_away (x:=x) (y:=y) pr hp ⟨jx,jy⟩
    ((Int.natCast_dvd_natCast.mpr d).trans hx) ?_ ?_
  · rintro ⟨_,bad⟩
    exact nz (yr.dvd_iff.mp (by simpa only [sub_add_cancel] using dvd_add bad pd))
  exact fun t le hit ↦ avoid t le (transfer_contact xz yr hit)

theorem away_both (pr : p.Prime) (hp : 0 < h) (pj : ¬p∣j)
    (ph : ¬p∣h) (s : ℕ) :
    ∃ a b : ℕ, Signs (modulus (path h s j) p) (path h s j) (a,b) := by
  obtain ⟨x,xl,jx⟩ := dual_target pr pj (-1) (u s)
  obtain ⟨y,yl,jy⟩ := dual_target pr pj (-1) (v s)
  have d := (pr.pow_dvd_iff_le_factorization hp.ne').mpr le_rfl
  have zero : h.factorization p=0 := by
    by_contra bad
    exact ph ((dvd_pow_self p bad).trans d)
  refine signs_away (x:=x) (y:=y) pr hp ⟨jx,jy⟩ ?_ ?_ ?_
  · rw [zero,pow_zero,Nat.cast_one]
    exact one_dvd _
  · rintro ⟨bad,_⟩
    have := Int.le_of_dvd (by decide : (0:ℤ) < 1) (dvd_neg.mp (xl.dvd_iff.mp bad))
    have := pr.one_lt
    omega
  exact fun t _ hit ↦ avoid_shift pr t (transfer_contact xl yl hit)

theorem four_tests (oh : Odd h) (oj : Odd j) (c : Criteria h s j) :
    LocalTests (path h s j) := by
  intro p mem
  have labels := path_labels oh oj s
  have pr := ((mem_testPrimes labels p).mp mem).1
  by_cases two : p=2
  · refine small_prime_witness pr ?_ _
    intro g hg
    rw [two]
    exact Nat.odd_iff.mp (labels _ hg)
  have test : ∃ a b : ℕ, Signs (modulus (path h s j) p) (path h s j) (a,b) := by
    by_cases pj : p∣j
    · exact divisible_end pr oh.pos c pj
    by_cases ph : p∣h
    · exact away_left pr (by have := pr.two_le; omega) oh.pos pj ph c
    exact away_both pr oh.pos pj ph s
  obtain ⟨a,b,t⟩ := test
  exact ⟨a,b,fun e ↦ (two e).elim,t⟩

theorem path_ray (oh : Odd h) (oj : Odd j) (c : Criteria h s j) :
    OnRay (path h s j) 1 1 :=
  local_to_ray (path_labels oh oj s) (four_tests oh oj c)
    (by decide) (by decide) (by decide)

end A351871.GapPisano
