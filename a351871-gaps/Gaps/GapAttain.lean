import Gaps.GapLimit

/-! Sharp endpoint control with both nonunit labels explicitly required.
The coprime value d=1 is realized using the earlier arbitrary mask theorem. -/
namespace A351871.GapPisano
open WordLift OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000

def OccursAbove (s d bound : ℕ) :=
  ∃ x y : ℕ, bound < x ∧ bound < y ∧ Odd x ∧ Odd y ∧
    1 < orbitGcd x y 0 ∧ (∀ t < s,orbitGcd x y (1+t)=1) ∧
    1 < orbitGcd x y (1+s) ∧ (orbitGcd x y 0).gcd (orbitGcd x y (1+s))=d

variable {a b i s d : ℕ}

private theorem read_tail
    (mask : (orbitGcds a b i (s+1)).map (fun g ↦ decide (g=1))=
      List.replicate s true++[false]) :
    (∀ t < s,orbitGcd a b (i+t)=1) ∧ orbitGcd a b (i+s) ≠ 1 ∧
    orbitGcd a b (i+s)∈orbitGcds a b i (s+1) := by
  induction s generalizing i with
  | zero =>
    simp [orbitGcds] at mask
    simp [orbitGcds,mask]
  | succ s ih =>
    rw [orbitGcds,List.map_cons,List.replicate_succ,List.cons_append,List.cons.injEq] at mask
    obtain ⟨prior,last,mem⟩ := ih mask.2
    rw [show i+s.succ=i+1+s by omega]
    refine ⟨?_,last,?_⟩
    · intro k h
      cases k with
      | zero => exact of_decide_eq_true mask.1
      | succ k =>
        rw [show i+k.succ=i+1+k by omega]
        exact prior k (by omega)
    rw [orbitGcds];exact List.mem_cons_of_mem _ mem

theorem coprime_ends (s bound : ℕ) : OccursAbove s 1 bound := by
  let bits := false::(List.replicate s true++[false])
  obtain ⟨x,y,hx,hy,ox,oy,m,co,_,_⟩ := arbitrary_mask_literal bits bound 1 (by decide)
  have length : bits.length=s+1+1 := by simp [bits]
  rw [length,orbitGcds] at m co
  rw [List.map_cons] at m
  unfold bits at m
  obtain ⟨first,tail⟩ := List.cons.inj m
  obtain ⟨all,last,mem⟩ := read_tail tail
  have ne : orbitGcd x y 0 ≠ 1 := of_decide_eq_false first
  have pos (j : ℕ) : 0 < orbitGcd x y j := Nat.gcd_pos_of_pos_left _ (odd_states ox oy j).1.pos
  have a := pos 0
  have b := pos (0+1+s)
  have hi : 1<orbitGcd x y (0+1+s) := by omega
  exact ⟨x,y,hx,hy,ox,oy,by omega,all,hi,(List.pairwise_cons.mp co).1 _ mem⟩

theorem occurs (ok : Good s d) (sp : 0 < s) (bound : ℕ) : OccursAbove s d bound := by
  by_cases one : d=1
  · rw [one];exact coprime_ends _ _
  obtain ⟨a,b,k,kp,ray⟩ := on_ray_literal ok sp
  obtain ⟨oa,ob,g,units,last⟩ := ray (bound+1)
  have large := Nat.le_mul_of_pos_right (bound+1) kp
  have dp := ok.1.pos
  refine ⟨a+(bound+1)*k,b+(bound+1)*k,by omega,by omega,oa,ob,?_,units,?_,?_⟩
  · rw [g];omega
  · rw [last];omega
  rw [g,last,Nat.gcd_self]

theorem exact_threshold (sp : 0 < s) (other : s ≠ 2) (bound : ℕ) :
    OccursAbove s d bound ↔ d∣ceiling s := by
  constructor
  · rintro ⟨x,y,_,_,ox,oy,_,units,_,eq⟩
    rw [← eq]
    exact upper (i:=0) ox oy sp other units
  exact fun dvd ↦ occurs ((ceiling_iff sp other).mp dvd) sp bound

theorem maximum (sp : 0 < s) (other : s ≠ 2) (bound : ℕ) :
    IsGreatest {d : ℕ | OccursAbove s d bound} (ceiling s) := by
  have good : Good s (ceiling s) := (ceiling_iff sp other).mp (dvd_refl _)
  exact ⟨occurs good sp bound, fun d h ↦
    Nat.le_of_dvd good.1.pos ((exact_threshold sp other bound).mp h)⟩

theorem length_two (odd : Odd d) (bound : ℕ) : OccursAbove 2 d bound :=
  occurs (two_any odd) (by decide) bound

theorem unbounded_two (bound : ℕ) :
    ∃ d>bound, OccursAbove 2 d bound :=
  ⟨2*bound+1,by omega,length_two (by exact ⟨bound,rfl⟩) bound⟩

end A351871.GapPisano
