import Gaps.GapCoprime

/-! The inverse Fibonacci seed detects every forbidden earlier contact.
This uses the public terminal obstruction in UnitBlockResidues. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 19000

abbrev Point (m : ℕ) := ZMod m × ZMod m
def qstep (m : ℕ) (z : Point m) : Point m := (z.2,z.1+z.2)
def seed (m : ℕ) : Point m := (1,1)
def entry (m s : ℕ) : Point m :=
  ((Int.fib (1-(s:ℤ)):ZMod m),(Int.fib (2-(s:ℤ)):ZMod m))

def NoEarly (m s : ℕ) := ∀ t∈fibonacciPairPeriods m, s < t

variable {a b i s m k t : ℕ}

theorem injective (m : ℕ) : Function.Injective (qstep m) := by
  intro x y h
  have b : x.2=y.2 := congrArg Prod.fst h
  have a : x.1+x.2=y.1+y.2 := congrArg Prod.snd h
  rw [b] at a
  exact Prod.ext (add_right_cancel a) b

theorem entry_step (m s : ℕ) : qstep m (entry m (s+1))=entry m s := by
  have a : 1-((s+1:ℕ):ℤ)=-(s:ℤ) := by omega
  have b : 2-((s+1:ℕ):ℤ)=1-(s:ℤ) := by omega
  dsimp only [qstep,entry]
  rw [a,b]
  refine Prod.ext rfl ?_
  change (Int.fib (-(s:ℤ)):ZMod m)+Int.fib (1-(s:ℤ))=Int.fib (2-(s:ℤ))
  rw [← Int.cast_add]
  apply congrArg
  rw [show 1-(s:ℤ)= -(s:ℤ)+1 by ring,show 2-(s:ℤ)= -(s:ℤ)+2 by ring]
  exact eq_sub_iff_add_eq.mp (Int.fib_eq_fib_add_two_sub_fib_add_one _)

theorem entry_return (m s : ℕ) : (qstep m)^[s] (entry m s)=seed m := by
  induction s with
  | zero =>
    change ((Int.fib 1:ZMod m),(Int.fib 2:ZMod m))=seed m
    rw [show Int.fib 1=1 by decide,show Int.fib 2=1 by decide,Int.cast_one]
    rfl
  | succ s ih => rw [Function.iterate_succ_apply,entry_step,ih]

theorem seed_evaluation (m t : ℕ) :
    (qstep m)^[t] (seed m)=((Nat.fib (t+1):ZMod m),(Nat.fib (t+2):ZMod m)) := by
  induction t with
  | zero => simp [seed,Nat.fib]
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih]
    refine Prod.ext rfl ?_
    change (Nat.fib (t+1):ZMod m)+Nat.fib (t+2)=Nat.fib (t+1+2)
    rw [Nat.fib_add_two (n:=t+1),Nat.cast_add]

theorem period_iff : t ∈ fibonacciPairPeriods m ↔
    0 < t ∧ (qstep m)^[t] (seed m)=seed m := by
  rw [seed_evaluation]
  simp only [fibonacciPairPeriods,Set.mem_ofPred_eq,Prod.mk.injEq,seed]

theorem entries (m s : ℕ) :
    entry m s=((u s:ZMod m)+1,(v s:ZMod m)+1) := by
  simp only [entry,u,v,Int.cast_sub,Int.cast_one,sub_add_cancel]

theorem period_iff_offsets :
    t ∈ fibonacciPairPeriods m ↔ 0 < t ∧ (m:ℤ)∣u t ∧ (m:ℤ)∣v t := by
  have eq : (qstep m)^[t] (seed m)=seed m ↔ entry m t=seed m := by
    constructor
    · exact fun h ↦ (injective m).iterate t ((entry_return m t).trans h.symm)
    intro h
    exact h ▸ entry_return m t
  rw [period_iff,eq,entries]
  simp only [seed,Prod.mk.injEq,add_eq_right,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem no_early (hm : 1 < m) (units : ∀ t < s,orbitGcd a b (i+1+t)=1)
    (last : m∣orbitGcd a b (i+1+s)) : NoEarly m s := by
  rintro t ⟨pos,low,high⟩
  by_contra! h
  exact congruent_block_terminal_avoids_fibonacci_modulus hm pos h low high
    (start:=i+1) (a:=a) (b:=b) (fun k hk ↦ by rw [units k hk]) last

theorem step_neg (m t : ℕ) (z : Point m) :
    (qstep m)^[t] (-z)= -((qstep m)^[t] z) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    refine Prod.ext rfl ?_
    simp [qstep,add_comm]

/-- A negative return at r and no positive return through r force the
least positive period to be exactly 2r. -/
theorem first_negative (pos : 0 < k)
    (hit : (qstep m)^[k] (seed m)= -seed m) (no : NoEarly m k) :
    IsLeast (fibonacciPairPeriods m) (2*k) := by
  constructor
  · apply period_iff.mpr
    refine ⟨by omega,?_⟩
    rw [two_mul,Function.iterate_add_apply,hit,step_neg,hit,neg_neg]
  intro j hj
  have big := no j hj
  obtain ⟨_,ret⟩ := period_iff.mp hj
  by_contra! h
  let r := j-k
  have lo : 0 < r := by unfold r; omega
  have hi : r < k := by unfold r;omega
  have eq : (qstep m)^[r] (seed m)= -seed m := by
    rw [show j=r+k by unfold r;omega,Function.iterate_add_apply,hit,step_neg] at ret
    exact neg_eq_iff_eq_neg.mp ret
  have prev := hit
  rw [show k=k-r+r by omega,Function.iterate_add_apply,eq,step_neg] at prev
  have small := no (k-r) (period_iff.mpr ⟨by omega,neg_injective prev⟩)
  omega

end A351871.GapPisano
