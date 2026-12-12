import Gaps
open A351871 A351871.GapPisano A351871.WordLift OMA.S_oeis_a351871
set_option autoImplicit false
set_option maxRecDepth 20000

-- Unfold the recurrence, including the use of the actual gcd.
example (x y i : ℕ) :
    st x y (i+1) =
      let a := (st x y i).1
      let b := (st x y i).2
      (b, a.gcd b + (a+b) / a.gcd b) := rfl
example (x y i : ℕ) : orbitGcd x y i = (st x y i).1.gcd (st x y i).2 := rfl

example (h s j b : ℕ) (oh : Odd h) (oj : Odd j) (sp : 0 < s) :
    (∃ x y : ℕ, b < x ∧ b < y ∧ Odd x ∧ Odd y ∧ orbitGcd x y 0 = h ∧
      (∀ i < s, orbitGcd x y (1+i) = 1) ∧ orbitGcd x y (1+s) = j) ↔
    ((h.gcd j : ℕ) : ℤ) ∣ Int.fib (1-(s:ℤ))-1 ∧
    (∀ p : ℕ, p.Prime → p ∣ j → ∀ t ∈ fibonacciPairPeriods p, s < t) ∧
    j.gcd ((u s).natAbs.gcd (v s-(h:ℤ)).natAbs) = 1 ∧
    (3 ∣ h → ¬3 ∣ j → s ≤ 6) := four_iff h s j b oh oj sp

example (h s j : ℕ) (oh : Odd h) (oj : Odd j) :
    finiteWordTest (h :: (List.replicate s 1 ++ [j])) = true ↔
      if s = 0 then h.Coprime (j / h.gcd j) else Criteria h s j :=
  finite_iff_compatible h s j oh oj
example (s d bound : ℕ) :
    (∃ x y : ℕ, bound < x ∧ bound < y ∧ Odd x ∧ Odd y ∧
      1 < orbitGcd x y 0 ∧ (∀ t < s, orbitGcd x y (1+t) = 1) ∧
      1 < orbitGcd x y (1+s) ∧ (orbitGcd x y 0).gcd (orbitGcd x y (1+s)) = d) ↔
      if s = 0 ∨ s = 2 then Odd d else d ∣ ceiling s := all_lengths s d bound
example (s : ℕ) (len : 9 ≤ s) (odd : Odd s) :
    ceiling s = factor (rankAt (s+1)) * factor (rankAt (2*(s-3))) := formula len odd
example (s t : ℕ) (low : 3 ≤ s) (lt : s < t) :
    (ceiling s).gcd (ceiling t) =
       if 11 ≤ s ∧ Odd s ∧ s ≠ 15 ∧ t+7 = 2*s then factor (rankAt (t+1)) else 1 :=
  overlap_iff low lt
example : Realizable (path 13 9 11) ∧ ¬Realizable (path 23 9 11) := contrasting_words
example : orbitGcds 1127 35 0 29 = threePath 7 11 7 15 7 := shortest.1

-- Theorem 5. Check the raw labels, lengths and both quantifiers on the seeds.
example (s t d B : ℕ) (lo : 3 ≤ s) (hi : 3 ≤ t) (big : 1 < d) :
    (∃ x y : ℕ, B < x ∧ B < y ∧ Odd x ∧ Odd y ∧
      orbitGcds x y 0 (s+t+3) =
       d :: (List.replicate s 1 ++ (d*d) :: (List.replicate t 1 ++ [d]))) ↔
      d ∣ (ceiling s).gcd (ceiling t) := by
  simpa only [sq] using Join.square_iff s t d B lo hi big

example (s t d : ℕ) (lo : 3 ≤ s) (hi : 3 ≤ t) (big : 1 < d) :
    (∃ x y i, Odd x ∧ Odd y ∧ Across x y i s d ∧ Across x y (i+1+s) t d) ↔
      d ∣ (ceiling s).gcd (ceiling t) := Join.any_middle_iff lo hi big

example (s t d : ℕ) (lo : 3 ≤ s) (hi : 3 ≤ t) (big : 1 < d)
    (div : d ∣ (ceiling s).gcd (ceiling t)) :
    OnRay (threePath d s (d^2) t d) 1 1 := Join.ray lo hi big div

example : orbitGcds 124163 6617 0 47 = threePath 13 17 169 27 13 := Join.witness_13
example : orbitGcds 9989 3227 0 29 = threePath 7 11 49 15 7 := Join.witness_7
example : 5 ∣ (ceiling 13).gcd (ceiling 19) ∧ ¬Realizable (threePath 5 13 5 19 5) :=
  Join.first_power_fails

#print axioms A351871.GapPisano.Across.bound
#print axioms A351871.GapPisano.Across.negative
#print axioms A351871.GapPisano.Across.positive
#print axioms A351871.GapPisano.Rank.divides
#print axioms A351871.GapPisano.Rank.neg_period
#print axioms A351871.GapPisano.Rank.odd_period
#print axioms A351871.GapPisano.Rank.profile
#print axioms A351871.GapPisano.absence_exact
#print axioms A351871.GapPisano.actual_contact
#print axioms A351871.GapPisano.actual_power
#print axioms A351871.GapPisano.actual_split
#print axioms A351871.GapPisano.adjacent_example
#print axioms A351871.GapPisano.adjacent_necessary
#print axioms A351871.GapPisano.all_endpoints
#print axioms A351871.GapPisano.all_lengths
#print axioms A351871.GapPisano.at_most_two
#print axioms A351871.GapPisano.attain
#print axioms A351871.GapPisano.avoid_early
#print axioms A351871.GapPisano.avoid_one
#print axioms A351871.GapPisano.avoid_shift
#print axioms A351871.GapPisano.avoid_two
#print axioms A351871.GapPisano.away_both
#print axioms A351871.GapPisano.away_left
#print axioms A351871.GapPisano.backward_surj
#print axioms A351871.GapPisano.banned_iff
#print axioms A351871.GapPisano.between_two
#print axioms A351871.GapPisano.bezout_point
#print axioms A351871.GapPisano.boundary
#print axioms A351871.GapPisano.cassini
#print axioms A351871.GapPisano.ceiling_iff
#print axioms A351871.GapPisano.choose_away
#print axioms A351871.GapPisano.clean_iff
#print axioms A351871.GapPisano.close_cut
#print axioms A351871.GapPisano.closing_quadratic
#print axioms A351871.GapPisano.closure_gates
#print axioms A351871.GapPisano.condition_four
#print axioms A351871.GapPisano.condition_one
#print axioms A351871.GapPisano.condition_three
#print axioms A351871.GapPisano.consecutive
#print axioms A351871.GapPisano.contact_mode
#print axioms A351871.GapPisano.contrasting_words
#print axioms A351871.GapPisano.control_four
#print axioms A351871.GapPisano.control_three
#print axioms A351871.GapPisano.controls
#print axioms A351871.GapPisano.coprime_ends
#print axioms A351871.GapPisano.different_ranks
#print axioms A351871.GapPisano.distinct_bound
#print axioms A351871.GapPisano.divisibility
#print axioms A351871.GapPisano.divisible_end
#print axioms A351871.GapPisano.dual_target
#print axioms A351871.GapPisano.entry_return
#print axioms A351871.GapPisano.entry_step
#print axioms A351871.GapPisano.equal_iff
#print axioms A351871.GapPisano.even_floor
#print axioms A351871.GapPisano.even_sign
#print axioms A351871.GapPisano.exact_threshold
#print axioms A351871.GapPisano.examples
#print axioms A351871.GapPisano.factor_coprime
#print axioms A351871.GapPisano.factor_iff
#print axioms A351871.GapPisano.fi_mod_of_period
#print axioms A351871.GapPisano.final_surj
#print axioms A351871.GapPisano.finite_iff_compatible
#print axioms A351871.GapPisano.first_negative
#print axioms A351871.GapPisano.first_primitive
#print axioms A351871.GapPisano.five_change
#print axioms A351871.GapPisano.five_rev
#print axioms A351871.GapPisano.forbidden
#print axioms A351871.GapPisano.formula
#print axioms A351871.GapPisano.forward
#print axioms A351871.GapPisano.four_iff
#print axioms A351871.GapPisano.four_tests
#print axioms A351871.GapPisano.gcd_residue
#print axioms A351871.GapPisano.happens_iff
#print axioms A351871.GapPisano.has_rank
#print axioms A351871.GapPisano.in_units
#print axioms A351871.GapPisano.inside
#print axioms A351871.GapPisano.inverse
#print axioms A351871.GapPisano.labels
#print axioms A351871.GapPisano.length_two
#print axioms A351871.GapPisano.literal
#print axioms A351871.GapPisano.literal_formula
#print axioms A351871.GapPisano.local_tests
#print axioms A351871.GapPisano.maximum
#print axioms A351871.GapPisano.maximum_formula
#print axioms A351871.GapPisano.necessary
#print axioms A351871.GapPisano.negative_half
#print axioms A351871.GapPisano.negative_offset
#print axioms A351871.GapPisano.no_constant_five
#print axioms A351871.GapPisano.no_early
#print axioms A351871.GapPisano.no_three
#print axioms A351871.GapPisano.norm_contact
#print axioms A351871.GapPisano.occurs
#print axioms A351871.GapPisano.off_nonzero
#print axioms A351871.GapPisano.offset_first
#print axioms A351871.GapPisano.offset_norm
#print axioms A351871.GapPisano.on_ray_literal
#print axioms A351871.GapPisano.outside
#print axioms A351871.GapPisano.overlap_controls
#print axioms A351871.GapPisano.overlap_iff
#print axioms A351871.GapPisano.overlap_long
#print axioms A351871.GapPisano.overlap_small
#print axioms A351871.GapPisano.part_coprime
#print axioms A351871.GapPisano.path_labels
#print axioms A351871.GapPisano.path_line
#print axioms A351871.GapPisano.path_ray
#print axioms A351871.GapPisano.peak_factors
#print axioms A351871.GapPisano.peak_first
#print axioms A351871.GapPisano.peak_no_extra
#print axioms A351871.GapPisano.peak_three_id
#print axioms A351871.GapPisano.period_iff_offsets
#print axioms A351871.GapPisano.positive_offset
#print axioms A351871.GapPisano.power_factors
#print axioms A351871.GapPisano.power_lucas
#print axioms A351871.GapPisano.power_period
#print axioms A351871.GapPisano.power_split
#print axioms A351871.GapPisano.preceding_block_impossible
#print axioms A351871.GapPisano.prescribed
#print axioms A351871.GapPisano.prescribed_line
#print axioms A351871.GapPisano.prior_iff
#print axioms A351871.GapPisano.quadratic_equiv
#print axioms A351871.GapPisano.quadratic_gcd
#print axioms A351871.GapPisano.quadratic_unit
#print axioms A351871.GapPisano.rank_candidate
#print axioms A351871.GapPisano.rank_iff_period
#print axioms A351871.GapPisano.rank_of_period
#print axioms A351871.GapPisano.rank_pair
#print axioms A351871.GapPisano.rank_power_iff
#print axioms A351871.GapPisano.read_path
#print axioms A351871.GapPisano.read_word
#print axioms A351871.GapPisano.real_path_iff
#print axioms A351871.GapPisano.reduce_point
#print axioms A351871.GapPisano.reduced_criteria
#print axioms A351871.GapPisano.required
#print axioms A351871.GapPisano.residue_neg
#print axioms A351871.GapPisano.residue_one
#print axioms A351871.GapPisano.scalar_split
#print axioms A351871.GapPisano.seed_fib_double
#print axioms A351871.GapPisano.seed_ne_neg
#print axioms A351871.GapPisano.shared_good
#print axioms A351871.GapPisano.shared_iff
#print axioms A351871.GapPisano.sharp
#print axioms A351871.GapPisano.shortest
#print axioms A351871.GapPisano.shortest_rev
#print axioms A351871.GapPisano.signs_away
#print axioms A351871.GapPisano.signs_of_point
#print axioms A351871.GapPisano.small_ceiling
#print axioms A351871.GapPisano.strip_iff
#print axioms A351871.GapPisano.terminal_iff
#print axioms A351871.GapPisano.terminal_large
#print axioms A351871.GapPisano.thirteen_nine_eleven
#print axioms A351871.GapPisano.three_contacts
#print axioms A351871.GapPisano.three_equation
#print axioms A351871.GapPisano.transfer_contact
#print axioms A351871.GapPisano.two_any
#print axioms A351871.GapPisano.two_different
#print axioms A351871.GapPisano.two_label_bound
#print axioms A351871.GapPisano.two_label_return
#print axioms A351871.GapPisano.two_label_short
#print axioms A351871.GapPisano.two_separated
#print axioms A351871.GapPisano.unbounded_two
#print axioms A351871.GapPisano.undo_all
#print axioms A351871.GapPisano.undo_pair
#print axioms A351871.GapPisano.unit_labels
#print axioms A351871.GapPisano.unit_signs
#print axioms A351871.GapPisano.upper
#print axioms A351871.GapPisano.zero_pair
#print axioms A351871.GapPisano.zero_seed
#print axioms A351871.GapPisano.zero_unbounded
#print axioms A351871.WordLift.arbitrary_mask_literal
#print axioms A351871.WordLift.finite_gcd_word_iff
#print axioms A351871.WordLift.local_to_ray
#print axioms A351871.GapPisano.Join.any_middle_iff
#print axioms A351871.GapPisano.Join.away
#print axioms A351871.GapPisano.Join.away_lift
#print axioms A351871.GapPisano.Join.away_pre
#print axioms A351871.GapPisano.Join.away_step
#print axioms A351871.GapPisano.Join.bad_card
#print axioms A351871.GapPisano.Join.bound
#print axioms A351871.GapPisano.Join.clear_avoids
#print axioms A351871.GapPisano.Join.clear_down
#print axioms A351871.GapPisano.Join.clear_units
#print axioms A351871.GapPisano.Join.dividing
#print axioms A351871.GapPisano.Join.dividing_pre
#print axioms A351871.GapPisano.Join.down_injective
#print axioms A351871.GapPisano.Join.exists_safe
#print axioms A351871.GapPisano.Join.first_power_fails
#print axioms A351871.GapPisano.Join.five
#print axioms A351871.GapPisano.Join.join_at
#print axioms A351871.GapPisano.Join.joint_iff
#print axioms A351871.GapPisano.Join.large
#print axioms A351871.GapPisano.Join.mid_content
#print axioms A351871.GapPisano.Join.neutral
#print axioms A351871.GapPisano.Join.odd_labels
#print axioms A351871.GapPisano.Join.pre_iff
#print axioms A351871.GapPisano.Join.ray
#print axioms A351871.GapPisano.Join.read_joint
#print axioms A351871.GapPisano.Join.read_units
#print axioms A351871.GapPisano.Join.red_units
#print axioms A351871.GapPisano.Join.roots_card
#print axioms A351871.GapPisano.Join.separate
#print axioms A351871.GapPisano.Join.seven_card
#print axioms A351871.GapPisano.Join.square_iff
#print axioms A351871.GapPisano.Join.tests
#print axioms A351871.GapPisano.Join.witness_13
#print axioms A351871.GapPisano.Join.witness_7
