import HiddenLC.Projection
import HiddenLC.Separation
import HiddenLC.Ordinary
import HiddenLC.Model
import FirstJump.Internal.Shifted.Density
import Predecessor.ModelMeeting
import FirstJump.Prescribed.Literal
import FirstJump.Prescribed.Native
import IUYuHalting

section
open MeasureTheory InvariantsUniversality.JPCube
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

#check HiddenLC.hiddenRandomIndividual
example (A : Tape) : ∀ᵐ P ∂fairHaar, ∀ r G V : Tape,
    FirstJump.Prescribed.OneGeneric (jumpTape (join (A,P))) G →
    FirstJump.Prescribed.OneGeneric (join (join (A,P),r)) G →
    ActualTuringLe V (join (join (A,P),G)) →
    MartinLofRelative (join (A,V)) r → ActualTuringLe V (join (A,P)) :=
  HiddenLC.hiddenRandomIndividual A
end

section
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
universe u
#check HiddenLC.Internal.hiddenRandomIndividual
#check HiddenLC.Internal.hiddenRandomIndividual_ad_dc
#check FirstJump.Internal.Shifted.dense_cylinder
#check LeastPred.Internal.generic_residual
example {M : Model.{u}} (ad : AD M) (dc : DC M) (A : Real M) :
    ∀ k : N M, Thin (fun P => ¬ (∀ r G V : Real M,
      FirstJump.Prescribed.Internal.OneGeneric (jump (join A P)) G →
      FirstJump.Prescribed.Internal.OneGeneric (join (join A P) r) G →
      TLe V (join (join A P) G) → MartinLof (join A V) r → TLe V (join A P))) k :=
  HiddenLC.Internal.hiddenRandomIndividual_ad_dc ad dc A
end

#print axioms FirstJump.Internal.Shifted.dense_cylinder
#print axioms LeastPred.Internal.generic_residual
#print axioms HiddenLC.Internal.make_row
#print axioms HiddenLC.Internal.OneRow.spec
#print axioms HiddenLC.Internal.OneRow.paid
#print axioms HiddenLC.Internal.make_cover
#print axioms HiddenLC.Internal.make_paint
#print axioms HiddenLC.Internal.FinitePaint.total
#print axioms HiddenLC.Internal.avoidsD
#print axioms HiddenLC.Internal.miss_color
#print axioms HiddenLC.Internal.miss_any
#print axioms HiddenLC.Internal.encodesD
#print axioms HiddenLC.Internal.encode_ok
#print axioms HiddenLC.Internal.color_spec
#print axioms HiddenLC.local_total
#print axioms HiddenLC.rich_of_new
#print axioms HiddenLC.Internal.missD
#print axioms HiddenLC.Internal.no_miss
#print axioms HiddenLC.Internal.good_parameters
#print axioms HiddenLC.Internal.manyPrefixesD
#print axioms HiddenLC.Internal.wideD
#print axioms HiddenLC.Internal.Rich.wide
#print axioms HiddenLC.uniform_pos
#print axioms HiddenLC.uniform_total
#print axioms HiddenLC.miss_one
#print axioms HiddenLC.miss_some
#print axioms HiddenLC.many_trials
#print axioms HiddenLC.Internal.allTargetsD
#print axioms HiddenLC.Internal.fixed_program
#print axioms HiddenLC.Internal.hiddenRandomIndividual
#print axioms HiddenLC.Internal.hiddenRandomIndividual_ad_dc
#print axioms HiddenLC.good_top
#print axioms HiddenLC.conull
#print axioms HiddenLC.program_conull
#print axioms HiddenLC.hiddenRandomIndividual
#print axioms HiddenLC.hitIn_open
#print axioms HiddenLC.missed_closed
#print axioms HiddenLC.excluded_borel
#print axioms HiddenLC.excluded_null
#print axioms HiddenLC.Internal.richD
#print axioms HiddenLC.Internal.separate_list
#print axioms HiddenLC.Internal.Rich.fresh
#print axioms HiddenLC.Internal.Rich.samples
#print axioms HiddenLC.Internal.dense_at_jump
#print axioms HiddenLC.Internal.conflict_test
#print axioms HiddenLC.Internal.no_clash
#print axioms HiddenLC.Internal.on_graph
#print axioms HiddenLC.Internal.total_graph
#print axioms HiddenLC.Internal.local_graph
#print axioms HiddenLC.Internal.local_typical
#print axioms HiddenLC.Internal.targetD
#print axioms HiddenLC.Internal.excluded_set
#print axioms HiddenLC.Internal.excluded_null
#print axioms HiddenLC.rich_at_open
#print axioms HiddenLC.rich_meas
#print axioms HiddenLC.succeeds
#print axioms HiddenLC.point_risk
#print axioms HiddenLC.table_exists
#print axioms HiddenLC.lockR
#print axioms HiddenLC.depthR
#print axioms HiddenLC.row_open
#print axioms HiddenLC.good_open
#print axioms HiddenLC.row_cheap
#print axioms HiddenLC.painter
#print axioms HiddenLC.Internal.point_later
#print axioms HiddenLC.Internal.table_ready
#print axioms HiddenLC.Internal.accepted_hits
#print axioms HiddenLC.Internal.target_open
#print axioms HiddenLC.Internal.no_target
