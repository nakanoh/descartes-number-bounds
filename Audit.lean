module

import Descartes

-- Base
#print axioms Descartes.sig_eq
#print axioms Descartes.sig_mul
#print axioms Descartes.sig_pow
#print axioms Descartes.le_sig
#print axioms Descartes.sig_one

-- Branches
#print axioms Descartes.Search.viable_true
#print axioms Descartes.Search.sieve_true
#print axioms Descartes.Search.branches_sound

-- Certificate12
#print axioms Descartes.Search.certificate12

-- Certificate14
#print axioms Descartes.Search.certificate14

-- Certificate16
#print axioms Descartes.Search.certificate16

-- CertifiedSearch
#print axioms Descartes.Search.check_sound
#print axioms Descartes.Search.bounded

-- DensityBound
#print axioms Descartes.density_nat_three
#print axioms Descartes.density_nat

-- DensityLog
#print axioms Descartes.density_log

-- DensityReal
#print axioms Descartes.density_bound_three
#print axioms Descartes.density_bound

-- Example
#print axioms DescartesNumber.example_data
#print axioms DescartesNumber.example_sigma
#print axioms DescartesNumber.example_pair
#print axioms DescartesNumber.isDescartesNumber_descartesExample

-- Interval
#print axioms Descartes.lowerEnd_root
#print axioms Descartes.Eqn.interval_dvd
#print axioms Descartes.Eqn.last_quadratic

-- LastPrimeLemma
#print axioms Descartes.Eqn.prefix
#print axioms Descartes.Eqn.last_dvd
#print axioms Descartes.Eqn.last
#print axioms Descartes.Eqn.last_options
#print axioms Descartes.Eqn.last_prime
#print axioms Descartes.Eqn.odd_candidate

-- Main
#print axioms Descartes.unique_bounded
#print axioms Descartes.non_example_bound
#print axioms DescartesNumber.descartes_non_example_factor_gt_ten_pow_fourteen
#print axioms DescartesNumber.descartes_non_example_factor_gt_ten_pow_sixteen
#print axioms DescartesNumber.descartes_number_unique_bounded

-- Necessity
#print axioms Descartes.sig_pow_succ
#print axioms Descartes.odd_sig_sq
#print axioms Descartes.square_of_odd_sig
#print axioms Descartes.Eqn.defect
#print axioms Descartes.Eqn.odd
#print axioms Descartes.Eqn.odd_defect
#print axioms Descartes.Eqn.dvd
#print axioms Descartes.nine_le
#print axioms Descartes.Eqn.one

-- Pruning
#print axioms Descartes.required_dvd
#print axioms Descartes.outside_dvd
#print axioms Descartes.required_outside_dvd
#print axioms Descartes.le_room
#print axioms Descartes.two_primes_budget
#print axioms Descartes.bernoulli_integral
#print axioms Descartes.ratio_ge_power
#print axioms Descartes.ratio_ge_linear
#print axioms Descartes.ratio_identity
#print axioms Descartes.bernoulli_prune
#print axioms Descartes.bernoulli_prune_lower
#print axioms Descartes.prime_sig_step
#print axioms Descartes.quadratic_prune

-- Ratios
#print axioms Descartes.Eqn.prefix_rat
#print axioms Descartes.Eqn.last_prime_rat
#print axioms Descartes.Eqn.ratio_rat
#print axioms Descartes.bernoulli_rat

-- Results
#print axioms Descartes.unique_through_12
#print axioms Descartes.unique_through_14
#print axioms Descartes.unique_through_16
#print axioms DescartesNumber.descartes_non_example_factor_gt_ten_pow_twelve

-- SearchLoops
#print axioms Descartes.Search.geom_eq
#print axioms Descartes.Search.powers_sound
#print axioms Descartes.Search.factors_sound
#print axioms Descartes.Search.last_sound

-- Part00
#print axioms Descartes.Search.piece16_41
#print axioms Descartes.Search.piece16_44
#print axioms Descartes.Search.piece16_46
#print axioms Descartes.Search.piece16_53
#print axioms Descartes.Search.piece16_66
#print axioms Descartes.Search.piece16_68
#print axioms Descartes.Search.piece16_0
#print axioms Descartes.Search.piece16_1

-- Part01
#print axioms Descartes.Search.piece16_2
#print axioms Descartes.Search.piece16_3
#print axioms Descartes.Search.piece16_4
#print axioms Descartes.Search.piece16_5
#print axioms Descartes.Search.piece16_6
#print axioms Descartes.Search.piece16_7
#print axioms Descartes.Search.piece16_8
#print axioms Descartes.Search.piece16_9

-- Part02
#print axioms Descartes.Search.piece16_10
#print axioms Descartes.Search.piece16_11
#print axioms Descartes.Search.piece16_12
#print axioms Descartes.Search.piece16_13
#print axioms Descartes.Search.piece16_14
#print axioms Descartes.Search.piece16_15
#print axioms Descartes.Search.piece16_16
#print axioms Descartes.Search.piece16_17

-- Part03
#print axioms Descartes.Search.piece16_18
#print axioms Descartes.Search.piece16_19
#print axioms Descartes.Search.piece16_20
#print axioms Descartes.Search.piece16_21
#print axioms Descartes.Search.piece16_22
#print axioms Descartes.Search.piece16_23
#print axioms Descartes.Search.piece16_24
#print axioms Descartes.Search.piece16_25

-- Part04
#print axioms Descartes.Search.piece16_26
#print axioms Descartes.Search.piece16_27
#print axioms Descartes.Search.piece16_28
#print axioms Descartes.Search.piece16_29
#print axioms Descartes.Search.piece16_30
#print axioms Descartes.Search.piece16_31
#print axioms Descartes.Search.piece16_32
#print axioms Descartes.Search.piece16_33

-- Part05
#print axioms Descartes.Search.piece16_34
#print axioms Descartes.Search.piece16_35
#print axioms Descartes.Search.piece16_36
#print axioms Descartes.Search.piece16_37
#print axioms Descartes.Search.piece16_38
#print axioms Descartes.Search.piece16_39
#print axioms Descartes.Search.piece16_40
#print axioms Descartes.Search.piece16_42

-- Part06
#print axioms Descartes.Search.piece16_43
#print axioms Descartes.Search.piece16_45
#print axioms Descartes.Search.piece16_47
#print axioms Descartes.Search.piece16_48
#print axioms Descartes.Search.piece16_49
#print axioms Descartes.Search.piece16_50
#print axioms Descartes.Search.piece16_51
#print axioms Descartes.Search.piece16_52

-- Part07
#print axioms Descartes.Search.piece16_54
#print axioms Descartes.Search.piece16_55
#print axioms Descartes.Search.piece16_56
#print axioms Descartes.Search.piece16_57
#print axioms Descartes.Search.piece16_58
#print axioms Descartes.Search.piece16_59
#print axioms Descartes.Search.piece16_60
#print axioms Descartes.Search.piece16_61

-- Part08
#print axioms Descartes.Search.piece16_62
#print axioms Descartes.Search.piece16_63
#print axioms Descartes.Search.piece16_64
#print axioms Descartes.Search.piece16_65
#print axioms Descartes.Search.piece16_67
#print axioms Descartes.Search.piece16_69
#print axioms Descartes.Search.piece16_70
#print axioms Descartes.Search.piece16_71

-- Part09
#print axioms Descartes.Search.piece16_72
#print axioms Descartes.Search.piece16_73
#print axioms Descartes.Search.piece16_74
#print axioms Descartes.Search.piece16_75
#print axioms Descartes.Search.piece16_76
#print axioms Descartes.Search.piece16_77
#print axioms Descartes.Search.piece16_78
#print axioms Descartes.Search.piece16_79

-- Part10
#print axioms Descartes.Search.piece16_80
#print axioms Descartes.Search.piece16_81
#print axioms Descartes.Search.piece16_82
