import IU4101LockSignals
open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101CanonicalRawPoint IU4101LookupPoolAlignment
open IU4101RawCoordinates IU4101SelectedTail IU4101FreeSlotAction IU4101PhysicalChildFiber
open IU4101FreeFreshMatch IU4101PhysicalConeAction
open IU4101LimitFreshSlot IU4101CanonicalLimitPacket IU4101PathPrefixTransport IU4101CanonicalPaths
open IU4101CanonicalLimitRoster
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101ConeSupport IU4101LimitLocation IU4101FrozenAncestors IU4101PhysicalFreeze IU4101TypedGuardTests
open IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords IU4101DepthSort
open IU4101DemandCoordinates IU4101SortedDemandClosure IU4101ContinuationDenseLean
open IU4101SignedDemandRoster IU4101CoreRequestSequence IU4101SingleMatching
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101MatchingCertificate
open IU4101FreezeRoster IU4101ClosedPathFreeze IU4101FiniteTreeExtension IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
noncomputable section
namespace IU4101Lock
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 50000000
set_option maxRecDepth 17500

variable {P : RawPlan M} {L W U x y : M.obj} {w p q : N M}

variable {r k l n j : N M} (s : Setting M) (h : Batch M) {D₀ d t i v : M.obj}

def Remaining (s : Setting M) (h : Batch M) := Oscillation s h ∨ Disagreement s h

/-- One graph on the full carrier, comparing all pairs and all cuts,
or one of two concrete defects of the actual batch. -/
theorem graph_or_defect (act : Actual s h D₀) :
    Remaining s h ∨
    ∃ g, IU4102.graph g (IU4102.el s.P.X) (IU4102.el D₀) ∧ IU4101.Borel M.omega s.R s.R g ∧
      ∀ b, IU4102.le b s.P.a → ∀ d t u v, IU4102.val g d u → IU4102.val g t v →
        (IU4102.meet s.J b d t ↔ IU4102.meet s.J b u v) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro good
  have loc := (local_exact s h act).mpr (fun bad => good (.inl bad))
  obtain ⟨g,gr,bo,inspect⟩ := inspect_graph s h act loc
  refine ⟨g,gr,bo,?_⟩
  intro b ba d t u v du tv
  have test := inspect d t u v du tv b ba
  have ok := no_loss s h act (fun bad => good (.inr bad))
    (IU4103.typed gr du).1 (IU4103.typed gr tv).1 ba
  exact ⟨fun src => Classical.byContradiction fun dst => ok (.inl (test.1 src dst)),
    fun dst => Classical.byContradiction fun src => ok (.inr (test.2 src dst))⟩

/-- If even one actual batch at a Core avoids the two defects, that
Core cannot witness this obstruction. -/
def Obstruction (s : Setting M) :=
  ∃ D₀, IU4101.Core M.omega s.P.X s.R D₀ ∧
    (∃ h : Batch M, Actual s h D₀) ∧ ∀ h, Actual s h D₀ → Remaining s h

theorem range_or_defect (core : IU4101.Core M.omega s.P.X s.R D₀) {b : M.obj}
    (ba : IU4102.le b s.P.a) :
    Obstruction s ∨ IU4101.RangeInto M.omega s.P.X s.R s.J b D₀ := by
  apply Classical.or_iff_not_imp_right.mpr
  intro bad
  refine ⟨D₀,core,make_batch s core,?_⟩
  intro h act
  rcases graph_or_defect s h act with problem|⟨g,gr,bo,agree⟩
  · exact problem
  exact (bad ⟨g,gr,bo,agree _ ba⟩).elim

theorem lifts (ad : IU4102.AD M.omega) (ok : ¬ Obstruction s) :
    IU4101.LocalLifts (targetCharts s) M.omega s.P.X s.R s.J s.P.a s.C := by
  intro b c ba cb _
  have ca := IU4103.subOfLe s.trees.height ba c cb
  obtain ⟨Y,T,f,yr,bb,dst⟩ := IU4101ProductRows.all_target_charts s.P.H s.trees.height
    s.tower s.trees.ladders s.trees.spaced.omegaSlots c ca
  exact ⟨Y,T,yr,bb,⟨Y,f,yr,bb,dst⟩,
    fun _ full => selects_of_charts ad s.basis.basic s.chart s.dense dst yr full,
    fun _ core => (range_or_defect s core ba).resolve_left ok⟩

theorem reverse_or_defect (ad : IU4102.AD M.omega)
    {b c q : M.obj} (ba : IU4102.le b s.P.a) (cb : M.mem c b) (pc : ¬ IU4102.void c)
    (raw : IU4101.Represents s.P.X s.J b s.Q q)
    (rev : IU4102.emb (IU4102.row s.Q b) (IU4102.row s.Q c)) :
    Obstruction s ∨ IU4101.ReverseCode (targetCharts s) M.omega s.P.X s.R s.J s.C s.E b c := by
  apply Classical.or_iff_not_imp_left.mpr
  intro ok
  obtain ⟨Y,T,car,bb,chart,sel,range⟩ := lifts s ad ok b c ba cb pc
  obtain ⟨g,red⟩ := IU4101.reverseToBorel s.P.H s.tower s.trees.ladders s.trees.height
    (.inl (IU4103.subOfLe s.trees.height ba _ cb)) pc raw sel range rev
  exact ⟨Y,T,g,car,bb,chart,red⟩

/-- Diagnostic endpoint only. No Local, PhysicalStep, transfer of finite
records, relative correctness, or cross-diagram comparison hypothesis.
It leaves the interval, presentation and simultaneous inputs explicit. -/
theorem threshold_or_defect (ad : IU4102.AD M.omega)
    {P₀ p : M.obj} (geom : IU4103.PrefixGeometry s.Q s.P.a P₀) (lo : IU4101.Attained s.Q P₀ s.P.a)
    (w : IU4101.Presentation M.omega s.P.X s.R s.J s.P.a s.Q P₀ p)
    (sim : IU4101.Simultaneous M.omega s.P.X s.R s.J s.P.a) :
    IU4101.Both M.omega s.P.X s.R s.J s.P.a s.Q ∨ Obstruction s ∨ SurvivingCode s := by
  by_cases bad : Obstruction s
  · exact .inr (.inl bad)
  rcases IU4101.testsOrCircuit s.P.H s.P.hw s.tower s.trees.ladders s.trees.height
    geom lo w sim (lifts s ad bad) with final|failure
  · exact .inl ⟨final,sim⟩
  · exact .inr (.inr failure)

end IU4101Lock
