import Gaps.JoinAway

/-! Theorem 5. A common divisor for two gap lengths is realizable on one orbit.
The middle label can always be chosen to be the square of the common divisor.
The lengths may be equal or in either order. -/
namespace A351871.GapPisano.Join
open A351871.WordLift A351871.LargeGcdRefinement OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p s t d k : ℕ}

theorem odd_labels (od : Odd d) (s t : ℕ) : OddLabels (joint d s t) := by
  intro g h
  simp only [joint,threePath,path,List.mem_cons,List.mem_append,List.mem_replicate,
    List.not_mem_nil,or_false] at h
  rcases h with rfl|⟨_,rfl⟩|rfl|⟨_,rfl⟩|rfl
  · exact od
  · decide
  · exact od.pow
  · decide
  exact od

theorem tests (left : Good s d) (right : Good t d) (odd : Odd s) :
    LocalTests (joint d s t) := by
  intro p mem
  have lab := odd_labels left.1 s t
  have pr := ((mem_testPrimes lab p).mp mem).1
  by_cases two : p=2
  · refine small_prime_witness pr ?_ _
    intro g hg
    rw [two]
    exact Nat.odd_iff.mp (lab _ hg)
  have ex : ∃ a b : ℕ, Signs (modulus (joint d s t) p) (joint d s t) (a,b) := by
    by_cases pd : p ∣ d
    · exact dividing left right odd.pos pr pd
    exact away pr pd (by have := pr.two_le; omega) odd t
  obtain ⟨a,b,ok⟩ := ex
  exact ⟨a,b,fun e ↦ (two e).elim,ok⟩

/-- Two allowed lengths can be concatenated with prescribed labels d, d², d. -/
theorem ray (lo : 3 ≤ s) (hi : 3 ≤ t) (large : 1 < d)
    (div : d ∣ (ceiling s).gcd (ceiling t)) : OnRay (joint d s t) 1 1 := by
  obtain ⟨ds,dt⟩ := Nat.dvd_gcd_iff.mp div
  have left := (ceiling_iff (by omega : 0 < s) (by omega)).mp ds
  have right := (ceiling_iff (by omega : 0 < t) (by omega)).mp dt
  have odd : Odd s := by
    rcases Nat.even_or_odd s with even|odd
    · rw [even_floor (by rw [Nat.even_iff] at even; omega) even] at ds
      have := Nat.dvd_one.mp ds
      omega
    exact odd
  exact local_to_ray (odd_labels left.1 _ _) (tests left right odd)
    (by decide) (by decide) (by decide)

theorem read_units {x y i n : ℕ} {rest : List ℕ}
    (eq : orbitGcds x y i (n+rest.length) = List.replicate n 1 ++ rest) :
    (∀ a < n,orbitGcd x y (i+a) = 1) ∧ orbitGcds x y (i+n) rest.length = rest := by
  induction n generalizing i with
  | zero =>
    simp only [zero_add,List.replicate_zero,List.nil_append] at eq
    exact ⟨by intro a lt; omega,eq⟩
  | succ n ih =>
    rw [Nat.succ_add,orbitGcds,List.replicate_succ,List.cons_append,List.cons.injEq] at eq
    obtain ⟨unit,tail⟩ := ih eq.2
    refine ⟨?_,by rw [show i+n.succ=i+1+n by omega];exact tail⟩
    intro a lt
    cases a with
    | zero => exact eq.1
    | succ a =>
      rw [show i+a.succ=i+1+a by omega]
      exact unit a (by omega)

theorem read_joint {x y : ℕ}
    (w : orbitGcds x y 0 (joint d s t).length = joint d s t) :
    Across x y 0 s d ∧ Across x y (1+s) t d := by
  let r := path (d^2) t d
  change orbitGcds x y 0 (List.length (d::(List.replicate s 1 ++ r))) =
      d::(List.replicate s 1 ++ r) at w
  rw [List.length_cons,List.length_append,List.length_replicate,orbitGcds,List.cons.injEq] at w
  obtain ⟨units,tail⟩ := read_units w.2
  obtain ⟨a,b,c⟩ := read_path (h:=d^2) (s:=t) (j:=d) tail
  have middle := (dvd_pow_self d (by decide : 2 ≠ 0)).trans (dvd_of_eq a.symm)
  exact ⟨⟨dvd_of_eq w.1.symm,units,middle⟩,⟨middle,b,dvd_of_eq c.symm⟩⟩

/-- Necessity allows arbitrary endpoint labels divisible by d, at any phase. -/
theorem bound {x y i : ℕ} (ox : Odd x) (oy : Odd y) (lo : 3 ≤ s) (hi : 3 ≤ t)
    (a : Across x y i s d) (b : Across x y (i+1+s) t d) :
    d ∣ (ceiling s).gcd (ceiling t) :=
  Nat.dvd_gcd (a.bound ox oy lo) (b.bound ox oy hi)

/-- Literal form of Theorem 5 with an arbitrary lower bound on both initial terms. -/
theorem square_iff (s t d B : ℕ) (lo : 3 ≤ s) (hi : 3 ≤ t) (large : 1 < d) :
    (∃ x y : ℕ, B < x ∧ B < y ∧ Odd x ∧ Odd y ∧
      orbitGcds x y 0 (s+t+3) =
       d :: (List.replicate s 1 ++ (d^2) :: (List.replicate t 1 ++ [d]))) ↔
    d ∣ (ceiling s).gcd (ceiling t) := by
  have len : (joint d s t).length = s+t+3 := by
    simp [joint,threePath,path]
    omega
  constructor
  · rintro ⟨x,y,_,_,ox,oy,w⟩
    rw [← len] at w
    obtain ⟨a,b⟩ := read_joint (d:=d) (s:=s) (t:=t) w
    exact bound ox oy lo hi a b
  intro div
  obtain ⟨x,y,k,kp,spec⟩ := ray lo hi large div
  obtain ⟨ox,oy,w⟩ := spec (B+1)
  simp only [Nat.mul_one] at ox oy w
  rw [len] at w
  have big := Nat.le_mul_of_pos_right (B+1) kp
  exact ⟨_,_,by omega,by omega,ox,oy,w⟩

theorem joint_iff (lo : 3 ≤ s) (hi : 3 ≤ t) (large : 1 < d) :
    Realizable (joint d s t) ↔ d ∣ (ceiling s).gcd (ceiling t) := by
  constructor
  · rintro ⟨x,y,ox,oy,w⟩
    obtain ⟨a,b⟩ := read_joint w
    exact bound ox oy lo hi a b
  intro div
  obtain ⟨x,y,k,_,spec⟩ := ray lo hi large div
  exact ⟨_,_,spec 0⟩

theorem any_middle_iff (lo : 3 ≤ s) (hi : 3 ≤ t) (large : 1 < d) :
    (∃ x y i, Odd x ∧ Odd y ∧ Across x y i s d ∧ Across x y (i+1+s) t d) ↔
      d ∣ (ceiling s).gcd (ceiling t) := by
  constructor
  · rintro ⟨x,y,i,ox,oy,u,v⟩
    exact bound ox oy lo hi u v
  intro div
  obtain ⟨x,y,ox,oy,w⟩ := (joint_iff lo hi large).mpr div
  exact ⟨x,y,0,ox,oy,read_joint w⟩

theorem witness_13 :
    orbitGcds 124163 6617 0 47 = threePath 13 17 169 27 13 := by
  decide +kernel

theorem witness_7 :
    orbitGcds 9989 3227 0 29 = threePath 7 11 49 15 7 := by
  decide +kernel

/-- The universal middle label cannot simply be lowered from d² to d. -/
theorem first_power_fails :
    5 ∣ (ceiling 13).gcd (ceiling 19) ∧ ¬Realizable (threePath 5 13 5 19 5) := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨x,y,_,_,w⟩
  let r := path 5 19 5
  change orbitGcds x y 0 (List.length (5::(List.replicate 13 1 ++ r))) =
      5::(List.replicate 13 1 ++ r) at w
  rw [List.length_cons,List.length_append,List.length_replicate,orbitGcds,List.cons.injEq] at w
  obtain ⟨u,tail⟩ := read_units w.2
  obtain ⟨m,v,_⟩ := read_path (h:=5) (s:=19) (j:=5) tail
  exact no_constant_five u v m

end A351871.GapPisano.Join
