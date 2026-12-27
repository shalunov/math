import SignedThreeLevels1639
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Cardinal IU1639.NamedGroup IU1639.NamedGroup.Successive

#check @IU1639.NamedGroup.Successive.three_levels
#print axioms IU1639.NamedGroup.Successive.three_levels

example (h : GCH.{0}) :
    ∃ g : Gates, First g ∧ Stages g ∧ IU1635.Preserves (g.Full × Columns) ∧
    Middle.ThreeTruth (ℵ_ 2) (ℵ_ 3) (ℵ_ 4) (All g.Full) ∧
    Middle.Prices (ℵ_ 2) (ℵ_ 3) (ℵ_ 4) (All g.Full) := by
  obtain ⟨_,g,a,s,_,c,_,_,_,_,_,_,_,_,t,p⟩ := three_levels h
  exact ⟨g,a,s,c,t,p⟩
