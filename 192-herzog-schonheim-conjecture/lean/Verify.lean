import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Solution

open Lean Elab Command
open HerzogSchonheim

universe u v
example : Theorem94.{u,v} := Results.theorem94
example : Corollary941.{u,v} := Results.corollary941

#print HerzogSchonheim.IsPartition
#print HerzogSchonheim.FiniteHS
#print HerzogSchonheim.Theorem94
#print HerzogSchonheim.Corollary941
#print HerzogSchonheim.RemainingOrder
#print HerzogSchonheim.RemainingCases
#print HerzogSchonheim.Obstruction
#print HerzogSchonheim.ResidualCases
#print HerzogSchonheim.SmallImage
#print HerzogSchonheim.ProjectedBound
#print HerzogSchonheim.Deficit
#print HerzogSchonheim.Critical
#print HerzogSchonheim.CriticalCases
#print HerzogSchonheim.CoreSupport
#print HerzogSchonheim.FiveCases
#print HerzogSchonheim.ShortCases
#print HerzogSchonheim.Below47
#print HerzogSchonheim.Below37
#print HerzogSchonheim.Below29
#print HerzogSchonheim.SmallSeries
#print HerzogSchonheim.Exponents.Comparison

#check @Exponents.split_product
#check @Exponents.strict_lower
#check @Exponents.transfer
#check @Exponents.Comparison.series_step
#check @Exponents.discounted_mass
#check @Exponents.theta_scheme
#check @Exponents.psi_scheme
#check @Exponents.theta_le_cost
#check @Exponents.theta_mass
#check @Exponents.psi_mass
#check @Exponents.finish_from_fibers
#check @Exponents.solvable_comparison
#check @Exponents.simple60_theta
#check @Exponents.simple60_psi
#check @Exponents.simple168_psi
#check @Exponents.comparison360
#check @Exponents.simple360_list
#check @Exponents.simple360_theta
#check @Exponents.simple360_psi
#check @Exponents.alternatingSix_theta
#check @Exponents.alternatingSix_psi
#check @Exponents.density_shift
#check @Exponents.UnitBound.of_injective
#check @Exponents.six_residual
#check @primitive_of_active
#check @double_partner
#check @IsPartition.ten_action
#check @IsPartition.eight_nine
#check @Exponents.layer_price
#check @residual_price
#check @Exponents.theta_inactive_direct
#check @Results.fourPrimeLarge
#check @Results.fourPrimeWithout210
#check @half_blocks
#check @eight_fourteen
#check @seven_over
#check @Mark.of_image
#check @unmarked_full
#check @mark_mass
#check @Exponents.marked_inactive
#check @Exponents.marked_charge
#check @Exponents.SevenData.all_seven
#check @Exponents.SevenData.eight
#check @Exponents.SevenData.nine
#check @Exponents.SevenData.ten
#check @Exponents.SevenData.fourteen
#check @Exponents.SevenData.tiny_inactive
#check @Exponents.SevenData.inactive_ten
#check @subdegree_min
#check @two_of_subdegrees
#check @Exponents.SevenData.twelve
#check @Exponents.SevenData.pair_blocks
#check @no_gap
#check @no_pair_orbit
#check @active_both
#check @eighteen_fifty
#check @Exponents.SevenData.exclusions
#check @Exponents.SevenData.charged
#check @Exponents.SevenData.large
#check @Exponents.SevenData.price
#check @four_primes
#check @Results.theorem49
#check @Results.fourPrimeCorollary
#check @Exponents.two_layers
#check @Exponents.Twin.rate_bound
#check @Exponents.Twin.small_price
#check @Exponents.Twin.tail_price
#check @Exponents.Twin.ten
#check @Exponents.Twin.short
#check @Exponents.Twin.twenty_two
#check @Exponents.Twin.price
#check @five_primes_without_seven
#check @Results.theorem53
#check @IsPartition.core_support
#check @IsPartition.quotient_support
#check @Results.finiteFive
#check @Results.quotientFive
#check @nine_partner
#check @eighteen_partner
#check @fifteen_partner
#check @IsPartition.marked_pair
#check @Mark.factor_or_divides
#check @eight_active
#check @Exponents.Pack.price
#check @Exponents.distant_eight
#check @Exponents.distant_price
#check @Exponents.distant_inactive
#check @Results.fivePrimeLarge
#check @Results.finiteShort
#check @Results.quotientShort
#check @Involution.no_class_three
#check @solvable_two_three
#check @no_small_solvable
#check @nine_active
#check @twelve_eleven
#check @Exponents.outer_layer
#check @Exponents.distant_big
#check @seven_normalizer
#check @no_two_moving
#check @no_two_over_kernel
#check @matching
#check @flip_cocycle
#check @flip_count
#check @free_kernel
#check @section_dvd
#check @six_moving
#check @block_characters
#check @primitive_sixteen
#check @eight_small_blocks
#check @sixteen_blocks
#check @eighteen_blocks
#check @twenty_blocks
#check @fourteen_image
#check @mark_small_projection
#check @marked_eight
#check @plain_eight
#check @subdegree_prime
#check @no_short_suborbit
#check @eighteen_active
#check @Exponents.Pack.active_eighteen
#check @Exponents.Pack.sixteen
#check @Exponents.Pack.eighteen
#check @Exponents.Pack.twenty
#check @Exponents.factor_price
#check @Exponents.Fifth.overlap
#check @Exponents.Fifth.lift_two
#check @Exponents.Fifth.eight_rows
#check @Exponents.Family.charged
#check @Exponents.Family.pair_fee
#check @Exponents.Family.single_extra
#check @Exponents.Family.big
#check @Exponents.Family.tail
#check @Exponents.Family.price
#check @Exponents.fifth_inactive
#check @five_47
#check @remaining_iff_below47
#check @Results.finiteBelow47
#check @Results.quotientBelow47
#check @projected_half
#check @eight_ninety_eight
#check @largest_partner
#check @twenty_four_blocks
#check @twenty_four_partner
#check @Exponents.Family.active_short
#check @Exponents.Family.charged_test
#check @Exponents.Fifth.augment
#check @Exponents.Family.upgrade
#check @five_37
#check @remaining_iff_below37
#check @Results.finiteBelow37
#check @Results.quotientBelow37
#check @no_five_section
#check @fix_prime_kernel
#check @invariant_section
#check @section_five
#check @HasSevenFactor.no_five
#check @no_three_section
#check @seven_full
#check @triple_no_five
#check @twenty_four_thirty
#check @independent_eight
#check @chosen_plain
#check @chosen_98
#check @added_70
#check @seven_overlap
#check @no_seven_sylow
#check @no_seven_factor
#check @Exponents.strong_residual
#check @Exponents.Family.mark_28
#check @Exponents.Family.inactive_image
#check @Exponents.Family.freeTriple
#check @Exponents.Family.eight
#check @Exponents.Family.full_price
#check @five_29
#check @remaining_iff_below29
#check @Results.finiteBelow29
#check @Results.quotientBelow29
#check @Exponents.seven_orders
#check @Exponents.Alt7.nor_seven
#check @Exponents.Alt7.order_list
#check @Exponents.Alt7.volume_psi
#check @Exponents.Alt7.checked
#check @Exponents.Alt7.comparison
#check @Exponents.Piece.triple_count
#check @Exponents.Alt7.triple_rows
#check @Exponents.Alt7.limit_contact
#check @Exponents.Alt7.via_three
#check @Exponents.Alt7.of_incidence
#check @Exponents.Pad.two
#check @Exponents.dvd168_psi
#check @Exponents.MaxPsi.no_binary
#check @Exponents.affine_bound
#check @Exponents.MaxPsi.affine
#check @Exponents.Scored.extend
#check @Exponents.Alt7.scored
#check @Exponents.OntoSeparates.bound
#check @Exponents.MaxRated.no_simple
#check @Exponents.MaxRated.seven
#check @Exponents.MaxRated.min_eight
#check @Exponents.Rated.additional
#check @Exponents.Pad.chain
#check @Exponents.active_nonempty
#check @Exponents.last_mass
#check @Exponents.Last.cost_above
#check @Exponents.Last.level
#check @Exponents.binary_divisor
#check @Exponents.level_at
#check @Exponents.level_mass
#check @Exponents.last_finish
#check @Exponents.remaining_from_three
#check @Cube.even
#check @Cube.index_fifteen
#check @Cube.affine_factor
#check @cube_factor
#check @cube_iff
#check @full_eight_partner
#check @Exponents.Inside.prime_degree
#check @Exponents.Inside.eight
#check @Exponents.Inside.nine
#check @Exponents.Inside.ten
#check @Exponents.Inside.fifteen
#check @Exponents.Psi.branch_sound
#check @Exponents.Inside.sixteen
#check @Exponents.Inside.eighteen
#check @Exponents.Inside.twenty
#check @large_cut
#check @Exponents.Inside.fourteen
#check @twenty_four_quotient
#check @triples_psi
#check @Exponents.Inside.twenty_four
#check @eleven_normalizer
#check @no_eleven_quotient
#check @twelve_five
#check @four_set_five
#check @twelve_partner
#check @Exponents.Inside.twelve
#check @Exponents.Inside.near
#check @Exponents.Inside.double
#check @Exponents.Table.tally_upper
#check @Exponents.Table.amount_upper
#check @Exponents.Table.Plan.sound
#check @Exponents.Table.reach_sound
#check @Exponents.Table.after11
#check @Exponents.Table.after13
#check @Exponents.Table.after17
#check @Exponents.Table.after19
#check @Exponents.Table.after23
#check @DegreeTest.applies
#check @Exponents.Last.eleven
#check @Exponents.Last.thirteen
#check @short_primitive
#check @gap_two
#check @near_two
#check @no_pair_slice
#check @second_through
#check @short_halves
#check @thirteen_pair
#check @Exponents.Inside.thirteen_large
#check @Exponents.Inside.active
#check @Exponents.Inside.one_active
#check @triple_two
#check @Exponents.Inside.halved
#check @Exponents.Table.Cover.bound
#check @Exponents.Inside.mixed
#check @sixteen_suborbit
#check @sixteen_smooth_partner
#check @stabilizer_prime
#check @Exponents.single_five
#check @Exponents.primitive_simple
#check @Exponents.ten_orders
#check @Exponents.ten_normalizer
#check @prime_edge
#check @Exponents.ten_odd
#check @Exponents.ten_three_bound
#check @Exponents.ten_five_count
#check @Exponents.ten_two
#check @single_commutator
#check @avoid_three
#check @Exponents.ten_not_four
#check @Exponents.ten_involution
#check @Exponents.ten_pair
#check @Exponents.ten_limits
#check @Exponents.ten_four
#check @Exponents.ten_eight
#check @Exponents.ten_no_large
#check @Exponents.ten_clean
#check @Exponents.uniform_sign
#check @Exponents.four_fix
#check @Exponents.ten_order_eight
#check @Exponents.ten_cosets
#check @Exponents.ten_small
#check @Exponents.MaxRated.no_ten
#check @Exponents.cuts_three
#check @Exponents.cuts_mod
#check @Exponents.fifteen_cut
#check @Exponents.cut_choices
#check @Exponents.single_image
#check @Exponents.Inside.fifteen_pure
#check @Exponents.Inside.pure_factor
#check @Exponents.Inside.pure_sixteen
#check @Exponents.Inside.pure
#check @Exponents.Inside.price_of_pure
#check @Exponents.inner_estimate
#check @Exponents.remaining_of_two
#check @Exponents.Table.perm_density
#check @Exponents.Table.four_equal
#check @Exponents.Table.four_fit
#check @Exponents.Table.four_amount
#check @Exponents.MaxBoth.no_ten
#check @Exponents.MaxBoth.no_normal
#check @Exponents.four_mass
#check @Exponents.Middle.test_sound
#check @Exponents.Middle.Tree.sound
#check @Exponents.Middle.Packing.data
#check @Exponents.Middle.Packing.pay
#check @Exponents.Middle.Packing.basic
#check @Exponents.Middle.Packing.cover
#check @Exponents.Middle.Packing.seven
#check @Exponents.Middle.Packing.affine
#check @Exponents.Middle.Packing.eight
#check @Exponents.Middle.Packing.pure
#check @Exponents.Middle.Packing.fourteen
#check @Exponents.Middle.Packing.sixteen
#check @Exponents.Middle.Packing.eighteen
#check @Exponents.Middle.Packing.twenty
#check @Exponents.Middle.Packing.not_seventy
#check @Exponents.Middle.Packing.at_twenty_eight
#check @Exponents.Middle.Packing.tail_missing
#check @Exponents.Middle.Packing.tail
#check @Exponents.Middle.Packing.ordinary
#check @Exponents.Middle.Packing.price
#check @Exponents.Middle.restrict_packing
#check @Exponents.Middle.slice_price
#check @Exponents.Middle.packing_at
#check @Exponents.Middle.packing_estimate
#check @Exponents.remaining_of_incidence
#check @Exponents.Alt7.small_solvable
#check @Exponents.Alt7.small_step
#check @Exponents.Alt7.extension
#check @Exponents.Alt7.Book.covers
#check @Exponents.Alt7.listing
#check @Exponents.Alt7.hits_bit
#check @Exponents.Alt7.align
#check @Exponents.Alt7.separate
#check @Exponents.Alt7.triangles_sound
#check @Exponents.Alt7.pinned_fourth
#check @Exponents.Alt7.Limit.extend
#check @Exponents.Alt7.Costs.coversRow6x7x8x9x10
#check @Exponents.Alt7.Costs.coversRow7x8x9x10x12
#check @Exponents.Alt7.Costs.coversRow7x8x10x12x18
#check @Exponents.incidence_price
#check @Exponents.remaining_cases
#check @Results.theorem94
#check @Results.corollary941
#check @SmallSeries.bound
#check @Exponents.theta_inactive
#check @four_kernel_price
#check @Results.fourPrimeSeries
#check @rectangles_bound
#check @Comparison.fiber
#check @IsPartition.inactive_projected
#check @two_heads
#check @IsPartition.deficit
#check @IsPartition.small_image
#check @IsPartition.perfect_failure
#check @Results.cyclicSylowTwo
#check @Results.missingSixty
#check @Results.criticalQuotient
#check @Results.finiteCritical
#check @Results.quotientCritical
#check @five_primes_without_five
#check @Results.missingSmallPrime
#check @IsPartition.prime_witness
#check @IsPartition.prime_cap
#check @near_partner
#check @near_interval
#check @kernel_price
#check @TerminalPrice.lift
#check @solvable_five
#check @Results.solvableQuotient
#check @Results.commonCoreRestriction
#check @Results.finiteResidual
#check @Results.quotientResidual
#check @Results.theoremI
#check @odd_five_primes
#check @five_primes_without_three
#check @Results.totientCriterion
#check @Results.checkedOrders
#check @Results.quotientRestriction
#check @Results.finiteReduction
#check @Results.quotientReduction
#check @marked_divisibility
#check @discount_contradiction
#check @Theta.event_iff
#check @Theta.final_bounds
#check @discount_from_theta

#print axioms Exponents.split_product
#print axioms Exponents.strict_lower
#print axioms Exponents.transfer
#print axioms Exponents.Comparison.series_step
#print axioms Exponents.discounted_mass
#print axioms Exponents.theta_scheme
#print axioms Exponents.psi_scheme
#print axioms Exponents.theta_le_cost
#print axioms Exponents.theta_mass
#print axioms Exponents.psi_mass
#print axioms Exponents.finish_from_fibers
#print axioms Exponents.solvable_comparison
#print axioms Exponents.simple60_theta
#print axioms Exponents.simple60_psi
#print axioms Exponents.simple168_psi
#print axioms Exponents.comparison360
#print axioms Exponents.simple360_list
#print axioms Exponents.simple360_theta
#print axioms Exponents.simple360_psi
#print axioms Exponents.alternatingSix_theta
#print axioms Exponents.alternatingSix_psi
#print axioms Exponents.density_shift
#print axioms Exponents.UnitBound.of_injective
#print axioms Exponents.six_residual
#print axioms primitive_of_active
#print axioms double_partner
#print axioms IsPartition.ten_action
#print axioms IsPartition.eight_nine
#print axioms Exponents.layer_price
#print axioms residual_price
#print axioms Exponents.theta_inactive_direct
#print axioms Results.fourPrimeLarge
#print axioms Results.fourPrimeWithout210
#print axioms half_blocks
#print axioms eight_fourteen
#print axioms seven_over
#print axioms Mark.of_image
#print axioms unmarked_full
#print axioms mark_mass
#print axioms Exponents.marked_inactive
#print axioms Exponents.marked_charge
#print axioms Exponents.SevenData.all_seven
#print axioms Exponents.SevenData.eight
#print axioms Exponents.SevenData.nine
#print axioms Exponents.SevenData.ten
#print axioms Exponents.SevenData.fourteen
#print axioms Exponents.SevenData.tiny_inactive
#print axioms Exponents.SevenData.inactive_ten
#print axioms subdegree_min
#print axioms two_of_subdegrees
#print axioms Exponents.SevenData.twelve
#print axioms Exponents.SevenData.pair_blocks
#print axioms no_gap
#print axioms no_pair_orbit
#print axioms active_both
#print axioms eighteen_fifty
#print axioms Exponents.SevenData.exclusions
#print axioms Exponents.SevenData.charged
#print axioms Exponents.SevenData.large
#print axioms Exponents.SevenData.price
#print axioms four_primes
#print axioms Results.theorem49
#print axioms Results.fourPrimeCorollary
#print axioms Exponents.two_layers
#print axioms Exponents.Twin.rate_bound
#print axioms Exponents.Twin.small_price
#print axioms Exponents.Twin.tail_price
#print axioms Exponents.Twin.ten
#print axioms Exponents.Twin.short
#print axioms Exponents.Twin.twenty_two
#print axioms Exponents.Twin.price
#print axioms five_primes_without_seven
#print axioms Results.theorem53
#print axioms IsPartition.core_support
#print axioms IsPartition.quotient_support
#print axioms Results.finiteFive
#print axioms Results.quotientFive
#print axioms nine_partner
#print axioms eighteen_partner
#print axioms fifteen_partner
#print axioms IsPartition.marked_pair
#print axioms Mark.factor_or_divides
#print axioms eight_active
#print axioms Exponents.Pack.price
#print axioms Exponents.distant_eight
#print axioms Exponents.distant_price
#print axioms Exponents.distant_inactive
#print axioms Results.fivePrimeLarge
#print axioms Results.finiteShort
#print axioms Results.quotientShort
#print axioms Involution.no_class_three
#print axioms solvable_two_three
#print axioms no_small_solvable
#print axioms nine_active
#print axioms twelve_eleven
#print axioms Exponents.outer_layer
#print axioms Exponents.distant_big
#print axioms seven_normalizer
#print axioms no_two_moving
#print axioms no_two_over_kernel
#print axioms matching
#print axioms flip_cocycle
#print axioms flip_count
#print axioms free_kernel
#print axioms section_dvd
#print axioms six_moving
#print axioms block_characters
#print axioms primitive_sixteen
#print axioms eight_small_blocks
#print axioms sixteen_blocks
#print axioms eighteen_blocks
#print axioms twenty_blocks
#print axioms fourteen_image
#print axioms mark_small_projection
#print axioms marked_eight
#print axioms plain_eight
#print axioms subdegree_prime
#print axioms no_short_suborbit
#print axioms eighteen_active
#print axioms Exponents.Pack.active_eighteen
#print axioms Exponents.Pack.sixteen
#print axioms Exponents.Pack.eighteen
#print axioms Exponents.Pack.twenty
#print axioms Exponents.factor_price
#print axioms Exponents.Fifth.overlap
#print axioms Exponents.Fifth.lift_two
#print axioms Exponents.Fifth.eight_rows
#print axioms Exponents.Family.charged
#print axioms Exponents.Family.pair_fee
#print axioms Exponents.Family.single_extra
#print axioms Exponents.Family.big
#print axioms Exponents.Family.tail
#print axioms Exponents.Family.price
#print axioms Exponents.fifth_inactive
#print axioms five_47
#print axioms remaining_iff_below47
#print axioms Results.finiteBelow47
#print axioms Results.quotientBelow47
#print axioms projected_half
#print axioms eight_ninety_eight
#print axioms largest_partner
#print axioms twenty_four_blocks
#print axioms twenty_four_partner
#print axioms Exponents.Family.active_short
#print axioms Exponents.Family.charged_test
#print axioms Exponents.Fifth.augment
#print axioms Exponents.Family.upgrade
#print axioms five_37
#print axioms remaining_iff_below37
#print axioms Results.finiteBelow37
#print axioms Results.quotientBelow37
#print axioms no_five_section
#print axioms fix_prime_kernel
#print axioms invariant_section
#print axioms section_five
#print axioms HasSevenFactor.no_five
#print axioms no_three_section
#print axioms seven_full
#print axioms triple_no_five
#print axioms twenty_four_thirty
#print axioms independent_eight
#print axioms chosen_plain
#print axioms chosen_98
#print axioms added_70
#print axioms seven_overlap
#print axioms no_seven_sylow
#print axioms no_seven_factor
#print axioms Exponents.strong_residual
#print axioms Exponents.Family.mark_28
#print axioms Exponents.Family.inactive_image
#print axioms Exponents.Family.freeTriple
#print axioms Exponents.Family.eight
#print axioms Exponents.Family.full_price
#print axioms five_29
#print axioms remaining_iff_below29
#print axioms Results.finiteBelow29
#print axioms Results.quotientBelow29
#print axioms Exponents.seven_orders
#print axioms Exponents.Alt7.nor_seven
#print axioms Exponents.Alt7.order_list
#print axioms Exponents.Alt7.volume_psi
#print axioms Exponents.Alt7.checked
#print axioms Exponents.Alt7.comparison
#print axioms Exponents.Piece.triple_count
#print axioms Exponents.Alt7.triple_rows
#print axioms Exponents.Alt7.limit_contact
#print axioms Exponents.Alt7.via_three
#print axioms Exponents.Alt7.of_incidence
#print axioms Exponents.Pad.two
#print axioms Exponents.dvd168_psi
#print axioms Exponents.MaxPsi.no_binary
#print axioms Exponents.affine_bound
#print axioms Exponents.MaxPsi.affine
#print axioms Exponents.Scored.extend
#print axioms Exponents.Alt7.scored
#print axioms Exponents.OntoSeparates.bound
#print axioms Exponents.MaxRated.no_simple
#print axioms Exponents.MaxRated.seven
#print axioms Exponents.MaxRated.min_eight
#print axioms Exponents.Rated.additional
#print axioms Exponents.Pad.chain
#print axioms Exponents.active_nonempty
#print axioms Exponents.last_mass
#print axioms Exponents.Last.cost_above
#print axioms Exponents.Last.level
#print axioms Exponents.binary_divisor
#print axioms Exponents.level_at
#print axioms Exponents.level_mass
#print axioms Exponents.last_finish
#print axioms Exponents.remaining_from_three
#print axioms Cube.even
#print axioms Cube.index_fifteen
#print axioms Cube.affine_factor
#print axioms cube_factor
#print axioms cube_iff
#print axioms full_eight_partner
#print axioms Exponents.Inside.prime_degree
#print axioms Exponents.Inside.eight
#print axioms Exponents.Inside.nine
#print axioms Exponents.Inside.ten
#print axioms Exponents.Inside.fifteen
#print axioms Exponents.Psi.branch_sound
#print axioms Exponents.Inside.sixteen
#print axioms Exponents.Inside.eighteen
#print axioms Exponents.Inside.twenty
#print axioms large_cut
#print axioms Exponents.Inside.fourteen
#print axioms twenty_four_quotient
#print axioms triples_psi
#print axioms Exponents.Inside.twenty_four
#print axioms eleven_normalizer
#print axioms no_eleven_quotient
#print axioms twelve_five
#print axioms four_set_five
#print axioms twelve_partner
#print axioms Exponents.Inside.twelve
#print axioms Exponents.Inside.near
#print axioms Exponents.Inside.double
#print axioms Exponents.Table.tally_upper
#print axioms Exponents.Table.amount_upper
#print axioms Exponents.Table.Plan.sound
#print axioms Exponents.Table.reach_sound
#print axioms Exponents.Table.after11
#print axioms Exponents.Table.after13
#print axioms Exponents.Table.after17
#print axioms Exponents.Table.after19
#print axioms Exponents.Table.after23
#print axioms DegreeTest.applies
#print axioms Exponents.Last.eleven
#print axioms Exponents.Last.thirteen
#print axioms short_primitive
#print axioms gap_two
#print axioms near_two
#print axioms no_pair_slice
#print axioms second_through
#print axioms short_halves
#print axioms thirteen_pair
#print axioms Exponents.Inside.thirteen_large
#print axioms Exponents.Inside.active
#print axioms Exponents.Inside.one_active
#print axioms triple_two
#print axioms Exponents.Inside.halved
#print axioms Exponents.Table.Cover.bound
#print axioms Exponents.Inside.mixed
#print axioms sixteen_suborbit
#print axioms sixteen_smooth_partner
#print axioms stabilizer_prime
#print axioms Exponents.single_five
#print axioms Exponents.primitive_simple
#print axioms Exponents.ten_orders
#print axioms Exponents.ten_normalizer
#print axioms prime_edge
#print axioms Exponents.ten_odd
#print axioms Exponents.ten_three_bound
#print axioms Exponents.ten_five_count
#print axioms Exponents.ten_two
#print axioms single_commutator
#print axioms avoid_three
#print axioms Exponents.ten_not_four
#print axioms Exponents.ten_involution
#print axioms Exponents.ten_pair
#print axioms Exponents.ten_limits
#print axioms Exponents.ten_four
#print axioms Exponents.ten_eight
#print axioms Exponents.ten_no_large
#print axioms Exponents.ten_clean
#print axioms Exponents.uniform_sign
#print axioms Exponents.four_fix
#print axioms Exponents.ten_order_eight
#print axioms Exponents.ten_cosets
#print axioms Exponents.ten_small
#print axioms Exponents.MaxRated.no_ten
#print axioms Exponents.cuts_three
#print axioms Exponents.cuts_mod
#print axioms Exponents.fifteen_cut
#print axioms Exponents.cut_choices
#print axioms Exponents.single_image
#print axioms Exponents.Inside.fifteen_pure
#print axioms Exponents.Inside.pure_factor
#print axioms Exponents.Inside.pure_sixteen
#print axioms Exponents.Inside.pure
#print axioms Exponents.Inside.price_of_pure
#print axioms Exponents.inner_estimate
#print axioms Exponents.remaining_of_two
#print axioms Exponents.Table.perm_density
#print axioms Exponents.Table.four_equal
#print axioms Exponents.Table.four_fit
#print axioms Exponents.Table.four_amount
#print axioms Exponents.MaxBoth.no_ten
#print axioms Exponents.MaxBoth.no_normal
#print axioms Exponents.four_mass
#print axioms Exponents.Middle.test_sound
#print axioms Exponents.Middle.Tree.sound
#print axioms Exponents.Middle.Packing.data
#print axioms Exponents.Middle.Packing.pay
#print axioms Exponents.Middle.Packing.basic
#print axioms Exponents.Middle.Packing.cover
#print axioms Exponents.Middle.Packing.seven
#print axioms Exponents.Middle.Packing.affine
#print axioms Exponents.Middle.Packing.eight
#print axioms Exponents.Middle.Packing.pure
#print axioms Exponents.Middle.Packing.fourteen
#print axioms Exponents.Middle.Packing.sixteen
#print axioms Exponents.Middle.Packing.eighteen
#print axioms Exponents.Middle.Packing.twenty
#print axioms Exponents.Middle.Packing.not_seventy
#print axioms Exponents.Middle.Packing.at_twenty_eight
#print axioms Exponents.Middle.Packing.tail_missing
#print axioms Exponents.Middle.Packing.tail
#print axioms Exponents.Middle.Packing.ordinary
#print axioms Exponents.Middle.Packing.price
#print axioms Exponents.Middle.restrict_packing
#print axioms Exponents.Middle.slice_price
#print axioms Exponents.Middle.packing_at
#print axioms Exponents.Middle.packing_estimate
#print axioms Exponents.remaining_of_incidence
#print axioms Exponents.Alt7.small_solvable
#print axioms Exponents.Alt7.small_step
#print axioms Exponents.Alt7.extension
#print axioms Exponents.Alt7.Book.covers
#print axioms Exponents.Alt7.listing
#print axioms Exponents.Alt7.hits_bit
#print axioms Exponents.Alt7.align
#print axioms Exponents.Alt7.separate
#print axioms Exponents.Alt7.triangles_sound
#print axioms Exponents.Alt7.pinned_fourth
#print axioms Exponents.Alt7.Limit.extend
#print axioms Exponents.Alt7.Costs.coversRow6x7x8x9x10
#print axioms Exponents.Alt7.Costs.coversRow7x8x9x10x12
#print axioms Exponents.Alt7.Costs.coversRow7x8x10x12x18
#print axioms Exponents.incidence_price
#print axioms Exponents.remaining_cases
#print axioms Results.theorem94
#print axioms Results.corollary941
#print axioms SmallSeries.bound
#print axioms Exponents.theta_inactive
#print axioms four_kernel_price
#print axioms Results.fourPrimeSeries
#print axioms rectangles_bound
#print axioms Comparison.fiber
#print axioms IsPartition.inactive_projected
#print axioms two_heads
#print axioms IsPartition.deficit
#print axioms IsPartition.small_image
#print axioms IsPartition.perfect_failure
#print axioms Results.cyclicSylowTwo
#print axioms Results.missingSixty
#print axioms Results.criticalQuotient
#print axioms Results.finiteCritical
#print axioms Results.quotientCritical
#print axioms five_primes_without_five
#print axioms Results.missingSmallPrime
#print axioms IsPartition.prime_witness
#print axioms IsPartition.prime_cap
#print axioms near_partner
#print axioms near_interval
#print axioms kernel_price
#print axioms TerminalPrice.lift
#print axioms solvable_five
#print axioms Results.solvableQuotient
#print axioms Results.commonCoreRestriction
#print axioms Results.finiteResidual
#print axioms Results.quotientResidual
#print axioms Results.theoremI
#print axioms odd_five_primes
#print axioms five_primes_without_three
#print axioms Results.totientCriterion
#print axioms Results.checkedOrders
#print axioms Results.quotientRestriction
#print axioms Results.finiteReduction
#print axioms Results.quotientReduction
#print axioms marked_divisibility
#print axioms discount_contradiction
#print axioms Theta.event_iff
#print axioms Theta.final_bounds
#print axioms discount_from_theta

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let visible := (privateToUserName? name).getD name
    if (`HerzogSchonheim).isPrefixOf visible then
      let uses ← collectAxioms name
      unless uses.all (allowed.contains ·) do
        throwError "Unexpected dependency for {name} {uses}"
      count := count + 1
  let targets := #[
      ``Exponents.split_product,
      ``Exponents.strict_lower,
      ``Exponents.transfer,
      ``Exponents.Comparison.series_step,
      ``Exponents.discounted_mass,
      ``Exponents.theta_scheme,
      ``Exponents.psi_scheme,
      ``Exponents.theta_le_cost,
      ``Exponents.theta_mass,
      ``Exponents.psi_mass,
      ``Exponents.finish_from_fibers,
      ``Exponents.solvable_comparison,
      ``Exponents.simple60_theta,
      ``Exponents.simple60_psi,
      ``Exponents.simple168_psi,
      ``Exponents.comparison360,
      ``Exponents.simple360_list,
      ``Exponents.simple360_theta,
      ``Exponents.simple360_psi,
      ``Exponents.alternatingSix_theta,
      ``Exponents.alternatingSix_psi,
      ``Exponents.density_shift,
      ``Exponents.UnitBound.of_injective,
      ``Exponents.six_residual,
      ``primitive_of_active,
      ``double_partner,
      ``IsPartition.ten_action,
      ``IsPartition.eight_nine,
      ``Exponents.layer_price,
      ``residual_price,
      ``Exponents.theta_inactive_direct,
      ``Results.fourPrimeLarge,
      ``Results.fourPrimeWithout210,
      ``half_blocks,
      ``eight_fourteen,
      ``seven_over,
      ``Mark.of_image,
      ``unmarked_full,
      ``mark_mass,
      ``Exponents.marked_inactive,
      ``Exponents.marked_charge,
      ``Exponents.SevenData.all_seven,
      ``Exponents.SevenData.eight,
      ``Exponents.SevenData.nine,
      ``Exponents.SevenData.ten,
      ``Exponents.SevenData.fourteen,
      ``Exponents.SevenData.tiny_inactive,
      ``Exponents.SevenData.inactive_ten,
      ``subdegree_min,
      ``two_of_subdegrees,
      ``Exponents.SevenData.twelve,
      ``Exponents.SevenData.pair_blocks,
      ``no_gap,
      ``no_pair_orbit,
      ``active_both,
      ``eighteen_fifty,
      ``Exponents.SevenData.exclusions,
      ``Exponents.SevenData.charged,
      ``Exponents.SevenData.large,
      ``Exponents.SevenData.price,
      ``four_primes,
      ``Results.theorem49,
      ``Results.fourPrimeCorollary,
      ``Exponents.two_layers,
      ``Exponents.Twin.rate_bound,
      ``Exponents.Twin.small_price,
      ``Exponents.Twin.tail_price,
      ``Exponents.Twin.ten,
      ``Exponents.Twin.short,
      ``Exponents.Twin.twenty_two,
      ``Exponents.Twin.price,
      ``five_primes_without_seven,
      ``Results.theorem53,
      ``IsPartition.core_support,
      ``IsPartition.quotient_support,
      ``Results.finiteFive,
      ``Results.quotientFive,
      ``nine_partner,
      ``eighteen_partner,
      ``fifteen_partner,
      ``IsPartition.marked_pair,
      ``Mark.factor_or_divides,
      ``eight_active,
      ``Exponents.Pack.price,
      ``Exponents.distant_eight,
      ``Exponents.distant_price,
      ``Exponents.distant_inactive,
      ``Results.fivePrimeLarge,
      ``Results.finiteShort,
      ``Results.quotientShort,
      ``Involution.no_class_three,
      ``solvable_two_three,
      ``no_small_solvable,
      ``nine_active,
      ``twelve_eleven,
      ``Exponents.outer_layer,
      ``Exponents.distant_big,
      ``seven_normalizer,
      ``no_two_moving,
      ``no_two_over_kernel,
      ``matching,
      ``flip_cocycle,
      ``flip_count,
      ``free_kernel,
      ``section_dvd,
      ``six_moving,
      ``block_characters,
      ``primitive_sixteen,
      ``eight_small_blocks,
      ``sixteen_blocks,
      ``eighteen_blocks,
      ``twenty_blocks,
      ``fourteen_image,
      ``mark_small_projection,
      ``marked_eight,
      ``plain_eight,
      ``subdegree_prime,
      ``no_short_suborbit,
      ``eighteen_active,
      ``Exponents.Pack.active_eighteen,
      ``Exponents.Pack.sixteen,
      ``Exponents.Pack.eighteen,
      ``Exponents.Pack.twenty,
      ``Exponents.factor_price,
      ``Exponents.Fifth.overlap,
      ``Exponents.Fifth.lift_two,
      ``Exponents.Fifth.eight_rows,
      ``Exponents.Family.charged,
      ``Exponents.Family.pair_fee,
      ``Exponents.Family.single_extra,
      ``Exponents.Family.big,
      ``Exponents.Family.tail,
      ``Exponents.Family.price,
      ``Exponents.fifth_inactive,
      ``five_47,
      ``remaining_iff_below47,
      ``Results.finiteBelow47,
      ``Results.quotientBelow47,
      ``projected_half,
      ``eight_ninety_eight,
      ``largest_partner,
      ``twenty_four_blocks,
      ``twenty_four_partner,
      ``Exponents.Family.active_short,
      ``Exponents.Family.charged_test,
      ``Exponents.Fifth.augment,
      ``Exponents.Family.upgrade,
      ``five_37,
      ``remaining_iff_below37,
      ``Results.finiteBelow37,
      ``Results.quotientBelow37,
      ``no_five_section,
      ``fix_prime_kernel,
      ``invariant_section,
      ``section_five,
      ``HasSevenFactor.no_five,
      ``no_three_section,
      ``seven_full,
      ``triple_no_five,
      ``twenty_four_thirty,
      ``independent_eight,
      ``chosen_plain,
      ``chosen_98,
      ``added_70,
      ``seven_overlap,
      ``no_seven_sylow,
      ``no_seven_factor,
      ``Exponents.strong_residual,
      ``Exponents.Family.mark_28,
      ``Exponents.Family.inactive_image,
      ``Exponents.Family.freeTriple,
      ``Exponents.Family.eight,
      ``Exponents.Family.full_price,
      ``five_29,
      ``remaining_iff_below29,
      ``Results.finiteBelow29,
      ``Results.quotientBelow29,
      ``Exponents.seven_orders,
      ``Exponents.Alt7.nor_seven,
      ``Exponents.Alt7.order_list,
      ``Exponents.Alt7.volume_psi,
      ``Exponents.Alt7.checked,
      ``Exponents.Alt7.comparison,
      ``Exponents.Piece.triple_count,
      ``Exponents.Alt7.triple_rows,
      ``Exponents.Alt7.limit_contact,
      ``Exponents.Alt7.via_three,
      ``Exponents.Alt7.of_incidence,
      ``Exponents.Pad.two,
      ``Exponents.dvd168_psi,
      ``Exponents.MaxPsi.no_binary,
      ``Exponents.affine_bound,
      ``Exponents.MaxPsi.affine,
      ``Exponents.Scored.extend,
      ``Exponents.Alt7.scored,
      ``Exponents.OntoSeparates.bound,
      ``Exponents.MaxRated.no_simple,
      ``Exponents.MaxRated.seven,
      ``Exponents.MaxRated.min_eight,
      ``Exponents.Rated.additional,
      ``Exponents.Pad.chain,
      ``Exponents.active_nonempty,
      ``Exponents.last_mass,
      ``Exponents.Last.cost_above,
      ``Exponents.Last.level,
      ``Exponents.binary_divisor,
      ``Exponents.level_at,
      ``Exponents.level_mass,
      ``Exponents.last_finish,
      ``Exponents.remaining_from_three,
      ``Cube.even,
      ``Cube.index_fifteen,
      ``Cube.affine_factor,
      ``cube_factor,
      ``cube_iff,
      ``full_eight_partner,
      ``Exponents.Inside.prime_degree,
      ``Exponents.Inside.eight,
      ``Exponents.Inside.nine,
      ``Exponents.Inside.ten,
      ``Exponents.Inside.fifteen,
      ``Exponents.Psi.branch_sound,
      ``Exponents.Inside.sixteen,
      ``Exponents.Inside.eighteen,
      ``Exponents.Inside.twenty,
      ``large_cut,
      ``Exponents.Inside.fourteen,
      ``twenty_four_quotient,
      ``triples_psi,
      ``Exponents.Inside.twenty_four,
      ``eleven_normalizer,
      ``no_eleven_quotient,
      ``twelve_five,
      ``four_set_five,
      ``twelve_partner,
      ``Exponents.Inside.twelve,
      ``Exponents.Inside.near,
      ``Exponents.Inside.double,
      ``Exponents.Table.tally_upper,
      ``Exponents.Table.amount_upper,
      ``Exponents.Table.Plan.sound,
      ``Exponents.Table.reach_sound,
      ``Exponents.Table.after11,
      ``Exponents.Table.after13,
      ``Exponents.Table.after17,
      ``Exponents.Table.after19,
      ``Exponents.Table.after23,
      ``DegreeTest.applies,
      ``Exponents.Last.eleven,
      ``Exponents.Last.thirteen,
      ``short_primitive,
      ``gap_two,
      ``near_two,
      ``no_pair_slice,
      ``second_through,
      ``short_halves,
      ``thirteen_pair,
      ``Exponents.Inside.thirteen_large,
      ``Exponents.Inside.active,
      ``Exponents.Inside.one_active,
      ``triple_two,
      ``Exponents.Inside.halved,
      ``Exponents.Table.Cover.bound,
      ``Exponents.Inside.mixed,
      ``sixteen_suborbit,
      ``sixteen_smooth_partner,
      ``stabilizer_prime,
      ``Exponents.single_five,
      ``Exponents.primitive_simple,
      ``Exponents.ten_orders,
      ``Exponents.ten_normalizer,
      ``prime_edge,
      ``Exponents.ten_odd,
      ``Exponents.ten_three_bound,
      ``Exponents.ten_five_count,
      ``Exponents.ten_two,
      ``single_commutator,
      ``avoid_three,
      ``Exponents.ten_not_four,
      ``Exponents.ten_involution,
      ``Exponents.ten_pair,
      ``Exponents.ten_limits,
      ``Exponents.ten_four,
      ``Exponents.ten_eight,
      ``Exponents.ten_no_large,
      ``Exponents.ten_clean,
      ``Exponents.uniform_sign,
      ``Exponents.four_fix,
      ``Exponents.ten_order_eight,
      ``Exponents.ten_cosets,
      ``Exponents.ten_small,
      ``Exponents.MaxRated.no_ten,
      ``Exponents.cuts_three,
      ``Exponents.cuts_mod,
      ``Exponents.fifteen_cut,
      ``Exponents.cut_choices,
      ``Exponents.single_image,
      ``Exponents.Inside.fifteen_pure,
      ``Exponents.Inside.pure_factor,
      ``Exponents.Inside.pure_sixteen,
      ``Exponents.Inside.pure,
      ``Exponents.Inside.price_of_pure,
      ``Exponents.inner_estimate,
      ``Exponents.remaining_of_two,
      ``Exponents.Table.perm_density,
      ``Exponents.Table.four_equal,
      ``Exponents.Table.four_fit,
      ``Exponents.Table.four_amount,
      ``Exponents.MaxBoth.no_ten,
      ``Exponents.MaxBoth.no_normal,
      ``Exponents.four_mass,
      ``Exponents.Middle.test_sound,
      ``Exponents.Middle.Tree.sound,
      ``Exponents.Middle.Packing.data,
      ``Exponents.Middle.Packing.pay,
      ``Exponents.Middle.Packing.basic,
      ``Exponents.Middle.Packing.cover,
      ``Exponents.Middle.Packing.seven,
      ``Exponents.Middle.Packing.affine,
      ``Exponents.Middle.Packing.eight,
      ``Exponents.Middle.Packing.pure,
      ``Exponents.Middle.Packing.fourteen,
      ``Exponents.Middle.Packing.sixteen,
      ``Exponents.Middle.Packing.eighteen,
      ``Exponents.Middle.Packing.twenty,
      ``Exponents.Middle.Packing.not_seventy,
      ``Exponents.Middle.Packing.at_twenty_eight,
      ``Exponents.Middle.Packing.tail_missing,
      ``Exponents.Middle.Packing.tail,
      ``Exponents.Middle.Packing.ordinary,
      ``Exponents.Middle.Packing.price,
      ``Exponents.Middle.restrict_packing,
      ``Exponents.Middle.slice_price,
      ``Exponents.Middle.packing_at,
      ``Exponents.Middle.packing_estimate,
      ``Exponents.remaining_of_incidence,
      ``Exponents.Alt7.small_solvable,
      ``Exponents.Alt7.small_step,
      ``Exponents.Alt7.extension,
      ``Exponents.Alt7.Book.covers,
      ``Exponents.Alt7.listing,
      ``Exponents.Alt7.hits_bit,
      ``Exponents.Alt7.align,
      ``Exponents.Alt7.separate,
      ``Exponents.Alt7.triangles_sound,
      ``Exponents.Alt7.pinned_fourth,
      ``Exponents.Alt7.Limit.extend,
      ``Exponents.Alt7.Costs.coversRow6x7x8x9x10,
      ``Exponents.Alt7.Costs.coversRow7x8x9x10x12,
      ``Exponents.Alt7.Costs.coversRow7x8x10x12x18,
      ``Exponents.incidence_price,
      ``Exponents.remaining_cases,
      ``Results.theorem94,
      ``Results.corollary941,
      ``SmallSeries.bound,
      ``Exponents.theta_inactive,
      ``four_kernel_price,
      ``Results.fourPrimeSeries,
      ``rectangles_bound,
      ``Comparison.fiber,
      ``IsPartition.inactive_projected,
      ``two_heads,
      ``IsPartition.deficit,
      ``IsPartition.small_image,
      ``IsPartition.perfect_failure,
      ``Results.cyclicSylowTwo,
      ``Results.missingSixty,
      ``Results.criticalQuotient,
      ``Results.finiteCritical,
      ``Results.quotientCritical,
      ``five_primes_without_five,
      ``Results.missingSmallPrime,
      ``IsPartition.prime_witness,
      ``IsPartition.prime_cap,
      ``near_partner,
      ``near_interval,
      ``kernel_price,
      ``TerminalPrice.lift,
      ``solvable_five,
      ``Results.solvableQuotient,
      ``Results.commonCoreRestriction,
      ``Results.finiteResidual,
      ``Results.quotientResidual,
      ``Theta.event_iff, ``Theta.final_bounds,
      ``Results.theoremI, ``odd_five_primes, ``five_primes_without_three,
      ``Results.totientCriterion, ``Results.checkedOrders, ``Results.quotientRestriction,
      ``Results.finiteReduction, ``Results.quotientReduction, ``marked_divisibility,
      ``discount_contradiction, ``discount_from_theta]
  for name in targets do
    let uses ← collectAxioms name
    unless uses.size == allowed.size && allowed.all (uses.contains ·) do
      throwError "Dependency mismatch for {name} {uses}"
  logInfo m!"Audited {count} HerzogSchonheim declarations and matched all {targets.size} dependency sets."
