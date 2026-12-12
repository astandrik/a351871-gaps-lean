import Gaps.RankShared

/-! Shared divisors on adjacent gaps, with a necessary restriction on their middle label. -/
namespace A351871.GapPisano
open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

variable {p m k t s r h j a b i d : ℕ}

theorem three_equation {x y z g : ℕ} (a : x%3=2) (b : y%3=2) (c : z%3=2)
    (eq : g*z=x+y+g^2) : g%3=1 := by
  have res := congrArg (·%3) eq
  rw [Nat.mul_mod,c,Nat.add_mod, Nat.add_mod x y, a,b,pow_two, Nat.mul_mod g g] at res
  rcases (show g%3=0 ∨ g%3=1 ∨ g%3=2 by omega) with z|z|z
  · rw [z] at res; contradiction
  · exact z
  rw [z] at res; contradiction

theorem between_two (lo : 8 ≤ s) (hi : 8 ≤ t)
    (left : ∀ n < s,orbitGcd a b (i+n)=1)
    (right : ∀ n < t,orbitGcd a b (i+s+1+n)=1) :
    orbitGcd a b (i+s)%3=1 := by
  obtain ⟨x,y⟩ := long_unit_block_all_pairs_two_mod_three lo left s le_rfl
  have z := (long_unit_block_all_pairs_two_mod_three hi right 0 (Nat.zero_le _)).2
  exact three_equation x y z (scaled_step a b (i+s))

theorem consecutive (oa : Odd a) (ob : Odd b) (low : 3 ≤ s) (lt : s < t) (large : 1 < d)
    (l : d∣orbitGcd a b i)
    (xs : ∀ n < s,orbitGcd a b (i+1+n)=1)
    (m : d∣orbitGcd a b (i+1+s))
    (ys : ∀ n < t,orbitGcd a b (i+1+s+1+n)=1)
    (r : d∣orbitGcd a b (i+1+s+1+t)) :
    11 ≤ s ∧ Odd s ∧ s ≠ 15 ∧ t+7=2*s ∧ d∣factor (rankAt (t+1)) ∧
      (d:ℤ)∣((st a b (i+1)).2:ℤ)+2 ∧
      (d:ℤ)∣((st a b (i+1+s+1)).2:ℤ)-1 ∧ orbitGcd a b (i+1+s)%3=1 := by
  have u : Across a b i s d := ⟨l,xs,m⟩
  have v : Across a b (i+1+s) t d := ⟨m,ys,r⟩
  obtain ⟨⟨near,odd,ne,eq⟩,dv,short,long⟩ := two_different oa ob low lt large u v
  exact ⟨near,odd,ne,eq,dv,short,long,between_two (by omega) (by omega) xs ys⟩

theorem two_separated (oa : Odd a) (ob : Odd b) (low : 3 ≤ s) (lt : s < t)
    (xs : ∀ n < s,orbitGcd a b (1+n)=1)
    (ys : ∀ n < t,orbitGcd a b (1+s+1+n)=1)
    (ret : st a b (1+s+1+t)=(a,b))
    (large : 1 < (orbitGcd a b 0).gcd (orbitGcd a b (1+s))) :
    let d := (orbitGcd a b 0).gcd (orbitGcd a b (1+s))
    11 ≤ s ∧ Odd s ∧ s ≠ 15 ∧ t+7=2*s ∧ d∣factor (rankAt (t+1)) ∧
      (d:ℤ)∣((st a b 1).2:ℤ)+2 ∧ (d:ℤ)∣((st a b (1+s+1)).2:ℤ)-1 ∧
      orbitGcd a b (1+s)%3=1 := by
  have endp : orbitGcd a b (1+s+1+t)=orbitGcd a b 0 := by
    unfold orbitGcd
    rw [ret]
    rfl
  exact consecutive (i:=0) oa ob low lt large (Nat.gcd_dvd_left _ _) xs
    (Nat.gcd_dvd_right _ _) ys (by rw [endp]; exact Nat.gcd_dvd_left _ _)

end A351871.GapPisano
