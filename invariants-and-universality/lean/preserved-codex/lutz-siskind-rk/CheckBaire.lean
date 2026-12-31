import RKApplications.Baire

open Filter Set
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.InvariantChoice.ConeDichotomy
open InvariantsUniversality.InvariantChoice.TranslatedObstruction (translatedDraw Reducible Nonprincipal)
open InvariantsUniversality.InvariantChoice.DisjointPredecessors
open InvariantsUniversality.InvariantChoice.LutzSiskind

#print Reducible
#print Nonprincipal
#print NoCommonNonprincipal
#print translatedDraw
#print baireDegreeLaw
#check categoryImage_mem
#check actualDegree_fibres_countable
#check printed_disjoint_predecessors_8_5_5
#check translatedDraw_singleton_countable
#check baireDegreeLaw_nonprincipal
#check question5_baire
#check baire_zero_mem
#check question5_baire_raw
#print axioms printed_disjoint_predecessors_8_5_5
#print axioms translatedDraw_singleton_countable
#print axioms baireDegreeLaw_nonprincipal
#print axioms question5_baire
#print axioms baire_zero_mem
#print axioms question5_baire_raw

example (ad : FullHistoryNaturalAD) (a : Tape) :
    ¬ ∃ F : Degree → Degree, (martin (actualConeGames_of_fullHistoryAD ad)).map F =
      baireDegreeLaw (naturalAD_of_fullHistory ad) a :=
  question5_baire ad a

example (ad : FullHistoryNaturalAD) :
    ¬ ∃ F : Degree → Degree, ∀ A : Set Degree,
      F ⁻¹' A ∈ martin (actualConeGames_of_fullHistoryAD ad) ↔
        actualDegree ⁻¹' A ∈ residual Tape :=
  question5_baire_raw ad
