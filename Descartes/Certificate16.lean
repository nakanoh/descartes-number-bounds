module

public import Descartes.Segments.Part10

public section

/-! Closed computations in disjoint residue classes, checked by kernel reduction. -/
namespace Descartes.Search

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

theorem certificate16 : ∀ j : Nat, j < 83 → verify 100000000 176400 83 j = true := by
  intro j h
  rcases j with _ | j
  · exact piece16_0
  rcases j with _ | j
  · exact piece16_1
  rcases j with _ | j
  · exact piece16_2
  rcases j with _ | j
  · exact piece16_3
  rcases j with _ | j
  · exact piece16_4
  rcases j with _ | j
  · exact piece16_5
  rcases j with _ | j
  · exact piece16_6
  rcases j with _ | j
  · exact piece16_7
  rcases j with _ | j
  · exact piece16_8
  rcases j with _ | j
  · exact piece16_9
  rcases j with _ | j
  · exact piece16_10
  rcases j with _ | j
  · exact piece16_11
  rcases j with _ | j
  · exact piece16_12
  rcases j with _ | j
  · exact piece16_13
  rcases j with _ | j
  · exact piece16_14
  rcases j with _ | j
  · exact piece16_15
  rcases j with _ | j
  · exact piece16_16
  rcases j with _ | j
  · exact piece16_17
  rcases j with _ | j
  · exact piece16_18
  rcases j with _ | j
  · exact piece16_19
  rcases j with _ | j
  · exact piece16_20
  rcases j with _ | j
  · exact piece16_21
  rcases j with _ | j
  · exact piece16_22
  rcases j with _ | j
  · exact piece16_23
  rcases j with _ | j
  · exact piece16_24
  rcases j with _ | j
  · exact piece16_25
  rcases j with _ | j
  · exact piece16_26
  rcases j with _ | j
  · exact piece16_27
  rcases j with _ | j
  · exact piece16_28
  rcases j with _ | j
  · exact piece16_29
  rcases j with _ | j
  · exact piece16_30
  rcases j with _ | j
  · exact piece16_31
  rcases j with _ | j
  · exact piece16_32
  rcases j with _ | j
  · exact piece16_33
  rcases j with _ | j
  · exact piece16_34
  rcases j with _ | j
  · exact piece16_35
  rcases j with _ | j
  · exact piece16_36
  rcases j with _ | j
  · exact piece16_37
  rcases j with _ | j
  · exact piece16_38
  rcases j with _ | j
  · exact piece16_39
  rcases j with _ | j
  · exact piece16_40
  rcases j with _ | j
  · exact piece16_41
  rcases j with _ | j
  · exact piece16_42
  rcases j with _ | j
  · exact piece16_43
  rcases j with _ | j
  · exact piece16_44
  rcases j with _ | j
  · exact piece16_45
  rcases j with _ | j
  · exact piece16_46
  rcases j with _ | j
  · exact piece16_47
  rcases j with _ | j
  · exact piece16_48
  rcases j with _ | j
  · exact piece16_49
  rcases j with _ | j
  · exact piece16_50
  rcases j with _ | j
  · exact piece16_51
  rcases j with _ | j
  · exact piece16_52
  rcases j with _ | j
  · exact piece16_53
  rcases j with _ | j
  · exact piece16_54
  rcases j with _ | j
  · exact piece16_55
  rcases j with _ | j
  · exact piece16_56
  rcases j with _ | j
  · exact piece16_57
  rcases j with _ | j
  · exact piece16_58
  rcases j with _ | j
  · exact piece16_59
  rcases j with _ | j
  · exact piece16_60
  rcases j with _ | j
  · exact piece16_61
  rcases j with _ | j
  · exact piece16_62
  rcases j with _ | j
  · exact piece16_63
  rcases j with _ | j
  · exact piece16_64
  rcases j with _ | j
  · exact piece16_65
  rcases j with _ | j
  · exact piece16_66
  rcases j with _ | j
  · exact piece16_67
  rcases j with _ | j
  · exact piece16_68
  rcases j with _ | j
  · exact piece16_69
  rcases j with _ | j
  · exact piece16_70
  rcases j with _ | j
  · exact piece16_71
  rcases j with _ | j
  · exact piece16_72
  rcases j with _ | j
  · exact piece16_73
  rcases j with _ | j
  · exact piece16_74
  rcases j with _ | j
  · exact piece16_75
  rcases j with _ | j
  · exact piece16_76
  rcases j with _ | j
  · exact piece16_77
  rcases j with _ | j
  · exact piece16_78
  rcases j with _ | j
  · exact piece16_79
  rcases j with _ | j
  · exact piece16_80
  rcases j with _ | j
  · exact piece16_81
  rcases j with _ | j
  · exact piece16_82
  omega

end Descartes.Search
