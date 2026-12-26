import CondSummable
import Lean.CoreM

/- Signature checks only. The requested proposition and all expected
types below are data for comparison, with no proof of the former. -/
open Lean IU872.ZF IU872.ZF.Ops IU872.ZF.Ops.Model
open IU872.ZF.Ops.Model.ArrayData
namespace MatchTypes
universe u
/- Preserve even unused binder names in the comparison data. -/
section Signatures
set_option linter.unusedVariables false
def requested : (
  ∀ {V : Type u} {E : V → V → Prop} (z : ZFAD E)
    {S U I a J b : V} (uV : z.ops.Ultra S U)
    (hi : z.ops.Sub I z.ops.N) (hj : z.ops.Sub J z.ops.N)
    (ha : z.ops.IsFun a I z.model.tape)
    (hb : z.ops.IsFun b J z.model.tape),
    z.model.Transfer S U I a J b ∧
    ∀ D q L, z.model.Degrees D q L →
      ∀ (A : z.model.ArrayData D q I a)
        (B : z.model.ArrayData D q J b) (T : V),
        z.model.Tensor S (z.model.space I D) U A.law T →
        z.ops.Ultra (z.model.space I D) A.law ∧
        z.ops.Ultra (z.model.space J D) B.law ∧
        A.ObjectStatement B S U L T) → Prop := fun _ => True

def expected0 : (
  ∀ {V : Type u} {E : V → V → Prop} (z : ZFAD E) {F W : V}
    (f : z.model.TapeLusin W F) (L : V),
    ∃ R K, z.model.CForecast F W L R K) → Prop := fun _ => True

def expected1 : (
  ∀ {V : Type u} {E : V → V → Prop} (z : ZFAD E) {F G W Y : V}
    (f : z.model.TapeLusin W F) (g : z.model.TapeLusin Y G)
    (eq : ∀ x u v, z.ops.App F x u → z.ops.App G x v → z.model.SameDegree u v) (L : V),
    ∃ R K S J, z.model.CForecast F W L R K ∧ z.model.CForecast G Y L S J ∧
      ∀ k, E k z.ops.N → ∃ O C m, z.model.PrefixCap k z.model.tape O ∧
        (∀ x, E x C ↔ E x z.model.tape ∧ ¬ E x O) ∧ E m z.ops.N ∧
        ∀ l, E l z.ops.N → ∀ t : BN z.ops, z.model.CPanels F G W Y L R S C m l t) → Prop :=
  fun _ => True

def expected2 : (
  ∀ {V : Type u} {E : V → V → Prop} (z : ZFAD E) {F G W Y : V}
    (f : z.model.TapeLusin W F) (g : z.model.TapeLusin Y G)
    (eq : ∀ x u v, z.ops.App F x u → z.ops.App G x v → z.model.SameDegree u v),
    ∃ L R K S J A, z.model.CBits L ∧
      z.model.CForecast F W L R K ∧ z.model.CForecast G Y L S J ∧
      z.model.CCoherent R ∧ z.model.CCoherent S ∧ z.model.CSeries R S W Y K J A) → Prop :=
  fun _ => True

def expected3 : (
  ∀ {V : Type u} {E : V → V → Prop} (z : ZFAD E) {F G W Y : V}
    (f : z.model.TapeLusin W F) (g : z.model.TapeLusin Y G)
    (eq : ∀ x u v, z.ops.App F x u → z.ops.App G x v → z.model.SameDegree u v),
    ∃ L R K S J, z.model.CBits L ∧ z.model.CForecast F W L R K ∧
      z.model.CForecast G Y L S J ∧ z.model.CHorizon W Y R S) → Prop := fun _ => True

def expected32 : (
  ∀ {V : Type u} {E : V → V → Prop} (z : ZFAD E)
    {S U I a J b : V} (uV : z.ops.Ultra S U)
    (hi : z.ops.Sub I z.ops.N) (hj : z.ops.Sub J z.ops.N)
    (ha : z.ops.IsFun a I z.model.tape)
    (hb : z.ops.IsFun b J z.model.tape),
    z.model.Transfer S U I a J b ∧
    ∀ D q L, z.model.Degrees D q L →
      ∀ (A : z.model.ArrayData D q I a)
        (B : z.model.ArrayData D q J b) (T : V),
        z.model.Tensor S (z.model.space I D) U A.law T →
        z.ops.Ultra (z.model.space I D) A.law ∧
        z.ops.Ultra (z.model.space J D) B.law ∧
        (A.ObjectStatement B S U L T ∨
          z.model.SingleObstruction D q L ∧
            (z.model.PredictionLoss ∨ z.model.TaggedLoss))) → Prop := fun _ => True

end Signatures


/-- Compare along unchanged binders and the transferred left conjunct.
At the first disjunction only its successful branch can match. -/
def successOnly (e : Expr) : Expr :=
  match e with
  | .forallE n d b i => .forallE n d (successOnly b) i
  | .app (.app (.const ``And _) a) b => mkApp2 (mkConst ``And) a (successOnly b)
  | .app (.app (.const ``Or _) a) _ => a
  | _ => e

#eval show CoreM Unit from do
  let env ← getEnv
  unless env.header.trustLevel == 0 do throwError "nonzero trust level"
  unless !env.contains `IU872.ZF.ZFAD.printed_matching_8_7_2 do
    throwError "unexpected whole theorem"
  let mut mismatch := false
  for (n,p) in [
      (``ZFAD.conditional_grid, ``expected0),
      (``ZFAD.paired_conditioning, ``expected1),
      (``ZFAD.conditional_square_series, ``expected2),
      (``ZFAD.conditional_square_bound, ``expected3),
      (``ZFAD.matching_predict, ``expected32)] do
    let a ← getConstInfo n
    let e ← getConstInfo p
    let .forallE _ val _ _ := e.type | throwError "no definition {p}"
    if a.isTheorem && a.levelParams == e.levelParams && a.type.equal val then
      IO.println s!"EXACT TYPE PASS {n}"
    else
      mismatch := true
      IO.println s!"TYPE MISMATCH {n}"
  if mismatch then throwError "check signatures"
  let req ← getConstInfo ``requested
  let .forallE _ val _ _ := req.type | throwError "no requested type"
  let actual ← getConstInfo ``ZFAD.matching_predict
  unless actual.levelParams == req.levelParams && !(actual.type.equal val) &&
    (successOnly actual.type).equal val do throwError "incorrect reduction shape"
  IO.println "WHOLE THEOREM ABSENT. Reduction type differs from the requested type."
  IO.println "SUCCESS BRANCH ONLY agrees exactly with requested proposition."

set_option pp.universes true
#print requested
#check @ZFAD.conditional_square_series
#print axioms ZFAD.conditional_square_series
#check @ZFAD.coherent_grid
#print axioms ZFAD.coherent_grid
#check @ZFAD.conditional_series_set
#print axioms ZFAD.conditional_series_set
#check @ZFAD.conditional_common
#print axioms ZFAD.conditional_common
#check @ZFAD.conditional_square_bound
#print axioms ZFAD.conditional_square_bound
#check @ZFAD.conditional_maximal
#print axioms ZFAD.conditional_maximal
#check @ZFAD.cc_continuity
#print axioms ZFAD.cc_continuity
#check @Ops.Model.cc_series_graph
#print axioms Ops.Model.cc_series_graph
#check @Ops.Model.cc_series_all
#print axioms Ops.Model.cc_series_all
#check @Ops.Model.cc_coarsen
#print axioms Ops.Model.cc_coarsen
#check @Ops.Model.cc_log_mono
#print axioms Ops.Model.cc_log_mono
#check @Ops.Model.cc_down
#print axioms Ops.Model.cc_down
#check @Ops.Model.cc_coherent
#print axioms Ops.Model.cc_coherent
#check @Ops.Model.cc_bad_table
#print axioms Ops.Model.cc_bad_table
#check @Ops.Model.cc_limit_graph
#print axioms Ops.Model.cc_limit_graph
#check @Ops.Model.cc_uniform_fail
#print axioms Ops.Model.cc_uniform_fail
#check @Ops.Model.cc_horizon
#print axioms Ops.Model.cc_horizon
#check @Ops.Model.cc_finish
#print axioms Ops.Model.cc_finish
#check @Ops.Model.cc_walker
#print axioms Ops.Model.cc_walker
#check @Ops.Model.cc_log_step
#print axioms Ops.Model.cc_log_step
#check @Ops.Model.cc_debit
#print axioms Ops.Model.cc_debit
#check @Ops.Model.cc_quote
#print axioms Ops.Model.cc_quote
#check @Ops.Model.cc_close
#print axioms Ops.Model.cc_close
#check @Ops.Model.cc_wide
#print axioms Ops.Model.cc_wide
#check @Ops.Model.cc_thin
#print axioms Ops.Model.cc_thin
#check @Ops.Model.cc_union_bound
#print axioms Ops.Model.cc_union_bound
#check @Ops.Model.cc_run
#print axioms Ops.Model.cc_run
#check @Ops.Model.cc_max_price
#print axioms Ops.Model.cc_max_price
#check @Ops.Model.cc_aggregate
#print axioms Ops.Model.cc_aggregate
#check @Ops.Model.cc_pool_bound
#print axioms Ops.Model.cc_pool_bound
#check @Ops.Model.cc_fit
#print axioms Ops.Model.cc_fit
#check @Ops.Model.cc_numeric
#print axioms Ops.Model.cc_numeric
#check @Ops.Model.cc_field_same
#print axioms Ops.Model.cc_field_same
#check @Ops.Model.cc_joint_stable
#print axioms Ops.Model.cc_joint_stable
#check @ZFAD.paired_conditioning
#print axioms ZFAD.paired_conditioning
#check @ZFAD.conditional_grid
#print axioms ZFAD.conditional_grid
#check @ZFAD.cc_full_set
#print axioms ZFAD.cc_full_set
#check @ZFAD.comparison_ready
#print axioms ZFAD.comparison_ready
#check @Ops.Model.cc_panels
#print axioms Ops.Model.cc_panels
#check @Ops.Model.cc_panel
#print axioms Ops.Model.cc_panel
#check @Ops.Model.cc_anchor
#print axioms Ops.Model.cc_anchor
#check @Ops.Model.cc_records
#print axioms Ops.Model.cc_records
#check @Ops.Model.cc_eventual
#print axioms Ops.Model.cc_eventual
#check @Ops.Model.cc_calibrated_grid
#print axioms Ops.Model.cc_calibrated_grid
#check @Ops.Model.cc_chart
#print axioms Ops.Model.cc_chart
#check @Ops.Model.cc_one_gap
#print axioms Ops.Model.cc_one_gap
#check @Ops.Model.cc_all_graph
#print axioms Ops.Model.cc_all_graph
#check @Ops.Model.cc_threshold
#print axioms Ops.Model.cc_threshold
#check @Ops.Model.cc_full
#print axioms Ops.Model.cc_full
#check @Ops.Model.cc_finite_cover
#print axioms Ops.Model.cc_finite_cover
#check @Ops.Model.cc_uniform
#print axioms Ops.Model.cc_uniform
#check @Ops.Model.cc_resolve
#print axioms Ops.Model.cc_resolve
#check @Ops.Model.cc_class
#print axioms Ops.Model.cc_class
#check @Ops.Model.cc_first
#print axioms Ops.Model.cc_first
#check @Ops.Model.cc_separate
#print axioms Ops.Model.cc_separate
#check @Ops.Model.cc_gap
#print axioms Ops.Model.cc_gap
#check @Ops.Model.cc_clopen
#print axioms Ops.Model.cc_clopen
#check @Ops.Model.cc_add
#print axioms Ops.Model.cc_add
#check @Ops.Model.cc_total
#print axioms Ops.Model.cc_total
#check @Ops.Model.cc_limit
#print axioms Ops.Model.cc_limit
#check @Ops.Model.cc_compare
#print axioms Ops.Model.cc_compare
#check @Ops.Model.cc_price
#print axioms Ops.Model.cc_price
#check @Ops.Model.cc_lift
#print axioms Ops.Model.cc_lift
#check @Ops.Model.cc_prod
#print axioms Ops.Model.cc_prod
#check @ZFAD.matching_predict
#print axioms ZFAD.matching_predict
#print ZFAD.conditional_square_series
#print ZFAD.conditional_square_bound
#print ZFAD.conditional_grid
#print ZFAD.paired_conditioning
#print ZFAD.matching_predict
#print Ops.Model.CSeries
#print Ops.Model.CSeriesAt
#print Ops.Model.CLimit
#print Ops.Model.CLog
#print Ops.Model.CTrim
#print Ops.Model.cthree
#print Ops.Model.CCoherent
#print Ops.Model.CFrequent
#print Ops.Model.CHorizon
#print Ops.Model.CBits
#print Ops.Model.CCredit
#print Ops.Model.CClose
#print Ops.Model.CWide
#print Ops.Model.CPredict
#print Ops.Model.CRun
#print Ops.Model.CMax
#print Ops.Model.CStop
#print Ops.Model.CField
#print Ops.Model.CFit
#print Ops.Model.CQuant
#print Ops.Model.CStems
#print Ops.Model.CPanels
#print Ops.Model.CPanel
#print Ops.Model.CAnchor
#print Ops.Model.CRecords
#print Ops.Model.CEntry
#print Ops.Model.CForecast
#print Ops.Model.CApprox
#print Ops.Model.CBracket
#print Ops.Model.CScore
#print Ops.Model.CMark
#print Ops.Model.CChart
#print Ops.Model.CThreshold
#print Ops.Model.CMeas
#print Ops.Model.CCell
#print Ops.Model.CObs
#print Ops.Model.CFreq
#print Ops.Model.CSign
#print Ops.Model.CPieces
#print Ops.Model.CLe
#print Ops.Model.CRead
#print Ops.Model.CBound
#print Ops.Model.cprice
#print Ops.Model.VC
#print Ops.Model.PredictionLoss
#print Ops.Model.TaggedLoss
#print Ops.Model.Revealed
#print Ops.Model.TailBound
#print Ops.Model.ArrayData.ObjectStatement
#print Ops.Model.ArrayData.AllSupports
#print Ops.Model.ArrayData.Supports
#print Ops.Model.ArrayData.Factors
#print Ops.Model.ArrayData.Pattern
#print Ops.Model.ArrayData.Resample
#print Ops.Model.Transfer
#print Ops.Model.ObjectRight
#print Ops.Model.Degrees
#print Ops.Model.Sample
#print Ops.Model.Tensor
#print Ops.DisjointRows
#print Ops.Column
#print Ops.Finite
#print Ops.Changes
#print Ops.Output
#print Ops.Ultra
end MatchTypes
