import Gaps.MaskedResidues

namespace A351871.WordLift

open OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem neutral_orbit {m w x y i : ℕ} (initialX : m ∣ (st x y i).1+1)
    (initialY : m ∣ (st x y i).2+1) (neutral : Neutral m (orbitGcds x y i w)) :
    ∀ j ≤ w, m ∣ (st x y (i+j)).1+1 ∧ m ∣ (st x y (i+j)).2+1 := by
  induction w generalizing i with
  | zero =>
    intro j le
    rw [show j=0 by omega, Nat.add_zero]
    exact ⟨initialX, initialY⟩
  | succ n ih =>
    have current : orbitGcd x y i ≡ 1 [MOD m] := neutral _ (by simp [orbitGcds])
    have rest : Neutral m (orbitGcds x y (i+1) n) :=
      fun g mem ↦ neutral g (by rw [orbitGcds];exact List.mem_cons_of_mem _ mem)
    have z : m ∣ (st x y (i+1)).2+1 := by
      have same := gcd_step_shift_congruence (x := (st x y i).1) (y := (st x y i).2) current
      have vanishes := Nat.mod_eq_zero_of_dvd (Nat.dvd_add initialX initialY)
      exact Nat.dvd_of_mod_eq_zero (Eq.trans same vanishes)
    intro j le
    cases j with
    | zero => exact ⟨initialX,initialY⟩
    | succ k =>
      rw [show i+(k+1)=i+1+k by omega]
      exact ih (i := i+1) initialY z rest k (by omega)

/-- For any chosen positive modulus and any pattern of unit/nonunit steps, arbitrarily
large odd inputs realize the pattern while *both* coordinates stay at -1 modulo m.
Each prescribed nonunit may exceed any fixed threshold. Ordinary return requires
equality of the integer pairs in addition to this modular agreement. -/
theorem arbitrary_mask_fixed_residue (bits : List Bool) (k m : ℕ) (positive : 0 < m) :
    ∃ w : List ℕ, w.length = bits.length ∧ mask w = bits ∧ w.Pairwise Nat.Coprime ∧
      (∀ g ∈ w, (g = 1 ∨ k < g) ∧ g ≡ 1 [MOD m]) ∧
      ∀ u v : ℕ, 0 < u → 0 < v → u.Coprime v →
      ∃ x y step : ℕ, 0 < step ∧ ∀ j : ℕ, Odd (x+j*step*u) ∧ Odd (y+j*step*v) ∧
        orbitGcds (x+j*step*u) (y+j*step*v) 0 bits.length = w ∧
        ∀ i ≤ bits.length, m ∣ (st (x+j*step*u) (y+j*step*v) i).1+1 ∧
          m ∣ (st (x+j*step*u) (y+j*step*v) i).2+1 := by
  obtain ⟨w,eq,ready⟩ := build_mask (max bits.length m) k bits
  have length : w.length = bits.length := by
    simpa only [mask,List.length_map] using congrArg List.length eq
  have neutral : Neutral m w := ready.neutral _ positive (by omega)
  have tests : LocalTests w := by
    refine certificates_imply_local ready.odd (fun p prime under ↦
      ready.neutral p prime.pos (by omega)) ?_
    intro p prime inside
    obtain ⟨large,tag⟩ := ready.marked p prime inside
    have le : 2^w.length ≤ (2:ℕ)^max bits.length m := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left 3 le) large,tag⟩
  refine ⟨w,length,eq,ready.pairwise,fun g mem ↦ ⟨ready.large g mem, neutral g mem⟩,?_⟩
  intro u v up vp co
  obtain ⟨x,y,d,dp,all⟩ := return_shadow positive neutral ready.odd tests up vp co
  refine ⟨x,y,d,dp,?_⟩
  intro j
  obtain ⟨ox,oy,word,a,b⟩ := all j
  rw [←length]
  refine ⟨ox,oy,word,?_⟩
  have obs : Neutral m (orbitGcds (x+j*d*u) (y+j*d*v) 0 w.length) := word.symm ▸ neutral
  simpa only [Nat.zero_add] using neutral_orbit (i := 0) (x := x+j*d*u) (y := y+j*d*v) a b obs

theorem arbitrary_mask_literal (bits : List Bool) (k m : ℕ) (positive : 0 < m) :
    ∃ x y : ℕ, k < x ∧ k < y ∧ Odd x ∧ Odd y ∧
      (orbitGcds x y 0 bits.length).map (fun g ↦ decide (g = 1)) = bits ∧
      (orbitGcds x y 0 bits.length).Pairwise Nat.Coprime ∧
      (∀ g ∈ orbitGcds x y 0 bits.length, (g=1 ∨ k < g) ∧ g ≡ 1 [MOD m]) ∧
      ∀ i ≤ bits.length, m ∣ (st x y i).1+1 ∧ m ∣ (st x y i).2+1 := by
  obtain ⟨w,_,eq,co,big,along⟩ := arbitrary_mask_fixed_residue bits k m positive
  obtain ⟨x,y,d,dp,all⟩ := along 1 1 (by decide) (by decide) (by decide)
  obtain ⟨hx,hy,word,phases⟩ := all (k+1)
  have size := Nat.le_mul_of_pos_right (k+1) dp
  refine ⟨x+(k+1)*d*1,y+(k+1)*d*1,by omega,by omega,hx,hy,?_⟩
  rw [word]
  exact ⟨eq,co,big,phases⟩

end A351871.WordLift
