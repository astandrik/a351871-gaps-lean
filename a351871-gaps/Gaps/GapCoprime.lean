import Gaps.UnitBlockResidues

/-! The additional predecessor condition from a genuine first gcd.
Indices: h occurs at i, then s unit labels from i+1, finally j at i+1+s. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 19000

def u (s : ℕ) := Int.fib (1-(s:ℤ))-1
def v (s : ℕ) := Int.fib (2-(s:ℤ))-1

variable {a b i s m : ℕ}

/-- If the next pair is coprime, x and the complementary quotient y−h
are already coprime before any of the later units are examined. -/
theorem first_primitive (ha : Odd a) (hb : Odd b) (one : orbitGcd a b (i+1)=1) :
    let x := (st a b (i+1)).1
    let y := (st a b (i+1)).2
    let h := orbitGcd a b i
    h ≤ y ∧ x.Coprime (y-h) := by
  let A := (st a b i).1
  let x := (st a b i).2
  let h := orbitGcd a b i
  let k := x/h
  let l := A/h
  let y := (st a b (i+1)).2
  have hp : 0 < h := Nat.gcd_pos_of_pos_left _ (odd_states ha hb i).1.pos
  have div : h∣x := Nat.gcd_dvd_right _ _
  have pair : x.Coprime y := one
  have fact : h*k=x := Nat.mul_div_cancel' div
  have step : y=h+(l+k) := by
    change h+(A+x)/h=h+(A/h+x/h)
    exact congrArg (h+·) (Nat.add_div_of_dvd_left div)
  have tail : h.Coprime (l+k) :=
    Nat.coprime_self_add_right.mp (show h.Coprime (h+(l+k)) by
      rw [← step];exact Nat.Coprime.of_dvd_left div pair)
  have prim : k.Coprime l := (Nat.coprime_div_gcd_div_gcd hp).symm
  have joined := tail.mul_left (Nat.coprime_add_self_right.mpr prim)
  rw [fact] at joined
  change h ≤ y ∧ x.Coprime (y-h)
  rw [step,Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right h _,joined⟩

theorem boundary (units : ∀ t < s,orbitGcd a b (i+1+t)=1)
    (last : m∣orbitGcd a b (i+1+s)) :
    ((st a b (i+1)).1:ℤ) ≡ u s [ZMOD (m:ℤ)] ∧
    ((st a b (i+1)).2:ℤ) ≡ v s [ZMOD (m:ℤ)] := by
  obtain ⟨x,y⟩ := unit_block_boundary_modEq a b (i+1) s units
  have d := Int.natCast_dvd_natCast.mpr last
  have a1 := (Int.ModEq.of_dvd d x).sub_right 1
  have a2 := (Int.ModEq.of_dvd d y).sub_right 1
  rw [add_sub_cancel_right] at a1 a2
  exact ⟨a1,a2⟩

theorem forbidden (ha : Odd a) (hb : Odd b) (sp : 0 < s)
    (units : ∀ t < s,orbitGcd a b (i+1+t)=1)
    (last : m∣orbitGcd a b (i+1+s))
    (du : (m:ℤ)∣u s) (dv : (m:ℤ)∣v s-orbitGcd a b i) : m=1 := by
  obtain ⟨hy,cop⟩ := first_primitive ha hb (i:=i) (units 0 sp)
  obtain ⟨x,y⟩ := boundary units last
  have dx := Int.natCast_dvd_natCast.mp (x.dvd_iff.mpr du)
  have z := (y.sub_right (orbitGcd a b i:ℤ)).dvd_iff.mpr dv
  rw [← Nat.cast_sub hy] at z
  have d := Nat.dvd_gcd dx (Int.natCast_dvd_natCast.mp z)
  rw [cop.gcd_eq_one] at d
  exact Nat.dvd_one.mp d

/-- Literal condition (iii) for any nonempty unit block. -/
theorem condition_three (ha : Odd a) (hb : Odd b) (sp : 0 < s)
    (units : ∀ t < s,orbitGcd a b (i+1+t)=1) :
    let h := orbitGcd a b i
    let j := orbitGcd a b (i+1+s)
    j.gcd ((u s).natAbs.gcd (v s-(h:ℤ)).natAbs)=1 := by
  intro h j
  apply forbidden ha hb sp units (Nat.gcd_dvd_left _ _)
  · exact Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  exact Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))

theorem condition_one (units : ∀ t < s,orbitGcd a b (i+1+t)=1) :
    ((orbitGcd a b i).gcd (orbitGcd a b (i+1+s)))∣(u s).natAbs :=
  Int.natCast_dvd.mp (gcd_across_unit_block_dvd units)

end A351871.GapPisano
