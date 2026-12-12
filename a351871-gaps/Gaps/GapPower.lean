import Gaps.GapPeriod

/-! Exact least Fibonacci periods at prime powers shared across a unit
block. A prime is not assumed to be non-Wieferich. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {a b i s m p e : ℕ}

theorem offsets_succ (s : ℕ) :
    u (s+1)=v s-u s-1 ∧ v (s+1)=u s := by
  unfold u v
  rw [show 1-((s+1:ℕ):ℤ)= -(s:ℤ) by omega,show 2-((s+1:ℕ):ℤ)=1-(s:ℤ) by omega]
  refine ⟨?_,rfl⟩
  rw [show 2-(s:ℤ)= -(s:ℤ)+2 by ring,show 1-(s:ℤ)= -(s:ℤ)+1 by ring]
  linear_combination Int.fib_eq_fib_add_two_sub_fib_add_one (-(s:ℤ))

theorem offset_norm (s : ℕ) :
    (u s+1)^2+(u s+1)*(v s+1)-(v s+1)^2=(-1:ℤ)^s := by
  induction s with
  | zero => decide +kernel
  | succ s ih =>
    rw [(offsets_succ s).1,(offsets_succ s).2,pow_succ]
    linear_combination -ih

theorem residue_product (odd : Odd s) (dv : (m:ℤ)∣u s) :
    (m:ℤ)∣(v s-1)*(v s+2) := by
  have eq := offset_norm s
  rw [odd.neg_one_pow] at eq
  rw [show (v s-1)*(v s+2)=u s*(u s+v s+3) by linear_combination -eq]
  exact dv.mul_right _

/-- At p>3, the two candidate residues differ by a unit modulo p.
All powers dividing the product therefore go to the same factor. -/
theorem power_split {x : ℤ} (pr : Nat.Prime p) (gt : 3 < p)
    (div : ((p^e:ℕ):ℤ) ∣ (x-1)*(x+2)) :
    ((p^e:ℕ):ℤ)∣x-1 ∨ ((p^e:ℕ):ℤ)∣x+2 := by
  have split : ¬(p:ℤ)∣x-1 ∨ ¬(p:ℤ)∣x+2 := by
    by_contra! h
    have d := dvd_sub h.2 h.1
    rw [show x+2-(x-1)=3 by ring] at d
    have := Int.le_of_dvd (by decide : (0:ℤ) < 3) d
    omega
  rw [Int.natCast_dvd,Int.natAbs_mul] at div
  rw [Int.natCast_dvd,Int.natCast_dvd]
  rcases split with h|h
  · have c := (pr.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr h)).pow_left e
    exact Or.inr (c.dvd_of_dvd_mul_left div)
  have c := (pr.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr h)).pow_left e
  exact Or.inl (c.dvd_of_dvd_mul_right div)

theorem residue_one (a0 : (m:ℤ)∣u s) (v1 : (m:ℤ)∣v s-1) (early : NoEarly m s) :
    IsLeast (fibonacciPairPeriods m) (s+1) := by
  have l := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr a0
  have r := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr v1
  rw [Int.cast_sub,Int.cast_one,sub_eq_zero] at r
  have eq : qstep m (seed m)=entry m s := by
    rw [entries,l,r,zero_add];rfl
  refine ⟨period_iff.mpr ⟨by omega,?_⟩,fun i h ↦ early i h⟩
  rw [Function.iterate_succ_apply,eq,entry_return]

theorem residue_neg (len : 3 < s) (a0 : (m:ℤ)∣u s) (v2 : (m:ℤ)∣v s+2) (early : NoEarly m s) :
    IsLeast (fibonacciPairPeriods m) (2*(s-3)) := by
  have l := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr a0
  have r := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr v2
  push_cast at r
  have low : (v s:ZMod m)+1= -1 := by linear_combination r
  have e : (qstep m)^[3] (entry m s)= -seed m := by
    rw [entries,l,low,zero_add]
    simp [qstep,seed,Function.iterate_succ_apply']
  have endp := entry_return m s
  have ret : (qstep m)^[s-3] (-seed m)=seed m := by
    rw [← e,← Function.iterate_add_apply,Nat.sub_add_cancel len.le]
    exact endp
  rw [step_neg] at ret
  apply first_negative (by omega) (neg_eq_iff_eq_neg.mp ret)
  intro k hk
  have := early k hk
  omega

theorem terminal_large (pr : p.Prime) (long : 8 ≤ s) (early : NoEarly p s) : 5 ≤ p := by
  have pos := pr.two_le
  by_contra! h
  rcases (show p=2 ∨ p=3 ∨ p=4 by omega) with rfl|rfl|rfl
  · have low := early 3 (by unfold fibonacciPairPeriods;decide +kernel)
    omega
  · have low := early 8 (by unfold fibonacciPairPeriods;decide +kernel)
    omega
  exact (by decide : ¬Nat.Prime 4) pr

/-- The two moduli have exactly the same least period, including
the full exponent of the common divisor. -/
theorem power_period (pr : p.Prime) (ep : 0 < e) (len : 8 ≤ s) (odd : Odd s)
    (units : ∀ t < s,orbitGcd a b (i+1+t)=1)
    (before : p^e∣orbitGcd a b i) (last : p^e∣orbitGcd a b (i+1+s)) :
    5 ≤ p ∧
    ((((p^e:ℕ):ℤ)∣v s-1 ∧ IsLeast (fibonacciPairPeriods p) (s+1) ∧
      IsLeast (fibonacciPairPeriods (p^e)) (s+1)) ∨
     (((p^e:ℕ):ℤ)∣v s+2 ∧ IsLeast (fibonacciPairPeriods p) (2*(s-3)) ∧
      IsLeast (fibonacciPairPeriods (p^e)) (2*(s-3)))) := by
  have d : p∣p^e := dvd_pow_self p ep.ne'
  have l := no_early pr.one_lt units (d.trans last)
  have g := terminal_large pr len l
  have gt := Nat.le_of_dvd (pow_pos pr.pos e) d
  have r := no_early (show 1 < p^e by omega) units last
  have x0 : ((p^e:ℕ):ℤ)∣u s :=
    (Int.natCast_dvd_natCast.mpr (Nat.dvd_gcd before last)).trans (gcd_across_unit_block_dvd units)
  have dm := Int.natCast_dvd_natCast.mpr d
  have a0 := dm.trans x0
  refine ⟨g,?_⟩
  rcases power_split pr (by omega) (residue_product odd x0) with z|z
  · exact Or.inl ⟨z,residue_one a0 (dm.trans z) l,residue_one x0 z r⟩
  exact Or.inr ⟨z,residue_neg (by omega) a0 (dm.trans z) l,residue_neg (by omega) x0 z r⟩

end A351871.GapPisano
