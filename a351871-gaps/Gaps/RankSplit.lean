import Gaps.RankEnds

/-! The actual second coordinate distinguishes the two primitive parts. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p e m n k r t s d : ℕ}

variable {a b i : ℕ}

def firstPart (d : ℕ) (y : ℤ) := d.gcd (y-1).natAbs
def secondPart (d : ℕ) (y : ℤ) := d.gcd (y+2).natAbs

theorem scalar_split (large : 3 < m) (y : ℤ)
    (u : (m:ℤ)∣y-1) (v : (m:ℤ)∣y+2) : False := by
  have div := dvd_sub v u
  rw [show y+2-(y-1)=3 by ring] at div
  have := Int.le_of_dvd (by decide : (0:ℤ) < 3) div
  omega

theorem actual_power (pr : p.Prime) (ep : 0 < e) (len : 9 ≤ s) (odd : Odd s)
    (units : ∀ t < s,orbitGcd a b (i+1+t)=1)
    (before : p^e∣orbitGcd a b i) (last : p^e∣orbitGcd a b (i+1+s)) :
    let y := ((st a b (i+1)).2:ℤ)
    3 < p^e ∧
      ((((p^e:ℕ):ℤ)∣y-1 ∧ p^e∣factor (rankAt (s+1))) ∨
      (((p^e:ℕ):ℤ)∣y+2 ∧ p^e∣factor (rankAt (2*(s-3))))) := by
  intro y
  obtain ⟨lx,rx,_⟩ := rank_pair len odd
  obtain ⟨big,alt⟩ := power_period pr ep (by omega) odd units before last
  have eq : y ≡ v s [ZMOD ((p^e:ℕ):ℤ)] := (boundary units last).2
  have mge := Nat.le_of_dvd (pow_pos pr.pos e) (dvd_pow_self p ep.ne')
  refine ⟨by omega,?_⟩
  rcases alt with z|z
  · have ev : Even (s+1) := by
      obtain ⟨k,h⟩ := odd
      exact ⟨k+1,by omega⟩
    exact Or.inl ⟨(eq.sub_right 1).dvd_iff.mpr z.1,(factor_iff pr ep lx).mpr
      ⟨big,(rank_power_iff pr (by omega) ep ev).mpr z.2⟩⟩
  have ev : Even (2*(s-3)) := ⟨s-3,by omega⟩
  exact Or.inr ⟨(eq.add_right 2).dvd_iff.mpr z.1,(factor_iff pr ep rx).mpr
    ⟨big,(rank_power_iff pr (by omega) ep ev).mpr z.2⟩⟩

theorem actual_split (len : 9 ≤ s) (odd : Odd s)
    (units : ∀ t < s,orbitGcd a b (i+1+t)=1)
    (before : d∣orbitGcd a b i) (last : d∣orbitGcd a b (i+1+s)) :
    let y := ((st a b (i+1)).2:ℤ)
    let l := firstPart d y
    let r := secondPart d y
    l*r=d ∧ l.Coprime r ∧ l∣factor (rankAt (s+1)) ∧ r∣factor (rankAt (2*(s-3))) := by
  intro y l r
  have left : l∣factor (rankAt (s+1)) := by
    apply divisibility
    intro q k prime kp ql
    obtain ⟨qd,yy⟩ := Nat.dvd_gcd_iff.mp ql
    obtain ⟨high,alt⟩ := actual_power prime kp len odd units (qd.trans before) (qd.trans last)
    rcases alt with z|z
    · exact z.2
    exact False.elim (scalar_split high y (Int.natCast_dvd.mpr yy) z.1)
  have right : r∣factor (rankAt (2*(s-3))) := by
    apply divisibility
    intro q k prime kp qr
    obtain ⟨qd,yy⟩ := Nat.dvd_gcd_iff.mp qr
    obtain ⟨high,alt⟩ := actual_power prime kp len odd units (qd.trans before) (qd.trans last)
    rcases alt with z|z
    · exact False.elim (scalar_split high y z.1 (Int.natCast_dvd.mpr yy))
    exact z.2
  obtain ⟨np,kp,ne⟩ := rank_pair len odd
  have cop := Nat.Coprime.of_dvd_left left
    (Nat.Coprime.of_dvd_right right (factor_coprime np kp ne))
  refine ⟨Nat.dvd_antisymm (cop.mul_dvd_of_dvd_of_dvd
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) ?_,cop,left,right⟩
  apply divisibility
  intro q k prime pos qd
  have alt := (actual_power prime pos len odd units (qd.trans before) (qd.trans last)).2
  rcases alt with z|z
  · exact (Nat.dvd_gcd qd (Int.natCast_dvd.mp z.1)).mul_right _
  exact (Nat.dvd_gcd qd (Int.natCast_dvd.mp z.1)).mul_left _

end A351871.GapPisano
