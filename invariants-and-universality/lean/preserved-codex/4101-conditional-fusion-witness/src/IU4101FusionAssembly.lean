import IU4101FusionRecords
import IU4101FusionLocal

open IU4101CanonicalRawPoint IU4101RectangleGuard IU4101DualSuccessorPlacement
open IU4101LookupPoolAlignment InvariantsUniversality.Chapter6.InternalJ
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101ClosedShapeCode
open IU4101MatchingCertificate IU4101TypedGuardTests IU4101SignedBasis IU4101FiniteBasis
open IU4101CoreRequestSequence IU4101ActualRankQueries IU4101NumericBorel IU4102.Native Classical
noncomputable section
namespace IU4101Fusion
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000

/-- All components refer to one physical presentation in M. -/
structure Setting (M : Model.{u}) where
  P : RawPlan M
  L : M.obj
  W : M.obj
  T : M.obj
  B : M.obj
  C : M.obj
  E : M.obj
  Q : M.obj
  J : M.obj
  z : M.obj
  R : M.obj
  signed : M.obj
  G : M.obj
  c : M.obj
  diagram : ∃ A₀ G₀ K Z F Y p,
    FixedDiagram M.omega P.a L C E Q W T A₀ G₀ K Z P.X B F J Y p P.O
  tower : IU4102.tower M.omega P.a L C E Q
  trees : AddressTrees M.omega P.a L W
  za : M.mem z P.a
  zero : IU4102.void z
  allocation : ∀ i n j, IU4102.rel L i n j → TripleRank M.omega P.a z j
  basis : Refined P signed R
  chart : Chart P.X R G c
  dense : DenseChart G

structure Batch (M : Model.{u}) where
  U : M.obj
  V : M.obj
  p : M.obj
  K : M.obj
  table : Real M
  F : M.obj

variable (s : Setting M) (h : Batch M)

def contextOf : Context M := ⟨s.P,s.L,s.W,s.R,s.B,s.E,h.F,h.U⟩
def bookOf : Book M := ⟨s.P,Aligned h.p,s.L,s.W,s.T,s.B,s.C,s.E,h.table⟩

structure Actual (D₀ : M.obj) : Prop where
  bank : RowBank s.P s.R s.z s.G s.c D₀ h.U h.V
  raw : IU311Internal.Raw M (Aligned h.p) h.K
  located : ∀ m : N M, PoolLocated (Aligned h.p) (lo m) m
  sections : IU311Internal.RawGoodSections M M.omega h.V (Aligned h.p)
  lookup : UniformLookup h.table
  graph : IU4102.graph h.F (IU4102.el s.P.X) (IU4102.el s.P.X)
  reads : ∀ d x, IU4102.val h.F d x ↔ M.mem d s.P.X ∧ x = prepared (bookOf s h) d

variable {D₀ : M.obj}

theorem make_batch (core : IU4101.Core M.omega s.P.X s.R D₀) :
    ∃ h : Batch M, Actual s h D₀ := by
  obtain ⟨U,V,p,K,bank,raw,loc,sec⟩ :=
    actual_aligned_row_bank s.P s.basis s.za s.zero s.chart s.dense core
  obtain ⟨table,lookup⟩ := shared_lookup_exists M
  obtain ⟨F,g,f⟩ := actual_canonical_point (T:=s.T) (B:=s.B) (C:=s.C) (E:=s.E)
    raw table s.trees s.zero s.allocation
  exact ⟨⟨U,V,p,K,table,F⟩,bank,raw,loc,sec,lookup,g,f⟩

theorem native_data (a : Actual s h D₀) :
    Data (contextOf s h) s.signed D₀ s.J ∧ Hardware (bookOf s h) s.J s.Q s.z := by
  refine ⟨⟨s.basis,s.trees,a.graph,a.bank.exact_core,?_⟩,
    ⟨s.diagram,s.tower,s.trees,s.zero,s.allocation,h.K,a.raw⟩⟩
  obtain ⟨A₀,G₀,K,Z,F,Y,p,g⟩ := s.diagram
  exact ⟨s.C,s.Q,s.T,A₀,G₀,K,Z,F,Y,p,g,s.tower⟩

/-- One internally coded self-map for all admissible cuts. This is
conditional on explicit unfinished physical and semantic checks. -/
theorem all_cuts_graph (a : Actual s h D₀)
    (physical : PhysicalStep (contextOf s h))
    (leaf : LeafControl (contextOf s h)) (records : ¬ RecordFault (bookOf s h)) :
    ∃ g, IU4102.graph g (IU4102.el s.P.X) (IU4102.el D₀) ∧ IU4101.Borel M.omega s.R s.R g ∧
      ∀ b, IU4102.le b s.P.a → ∀ d t u v, IU4102.val g d u → IU4102.val g t v →
        (IU4102.meet s.J b d t ↔ IU4102.meet s.J b u v) := by
  obtain ⟨data,hw⟩ := native_data s h a
  have loc := local_of_leaves (contextOf s h) s.basis a.graph leaf physical
  obtain ⟨g,graph,borel,eq⟩ := actual_graph (contextOf s h) data loc
  refine ⟨g,graph,borel,?_⟩
  intro b ba d t u v du tv
  have hd := (IU4103.typed graph du).1
  have ht := (IU4103.typed graph tv).1
  exact (compare_prepared (bookOf s h) hw records hd ht ba).trans
    (eq b ba d t _ _ u v ((a.reads d _).mpr ⟨hd,rfl⟩) ((a.reads t _).mpr ⟨ht,rfl⟩) du tv)

theorem actual_range_into (a : Actual s h D₀)
    (physical : PhysicalStep (contextOf s h))
    (leaf : LeafControl (contextOf s h)) (records : ¬ RecordFault (bookOf s h))
    {b : M.obj} (ba : IU4102.le b s.P.a) :
    IU4101.RangeInto M.omega s.P.X s.R s.J b D₀ := by
  obtain ⟨g,graph,borel,all⟩ := all_cuts_graph s h a physical leaf records
  exact ⟨g,graph,borel,all b ba⟩

/-- Distinguish the three pending checks. These concern an individual
finite demand, a raw coordinate of the canonical point, or a pair
of single records. No occurrence of RangeInto in the obstruction. -/
def Failure :=
  ∃ D₀, IU4101.Core M.omega s.P.X s.R D₀ ∧ ∃ h : Batch M, Actual s h D₀ ∧
    (¬ PhysicalStep (contextOf s h) ∨ ¬ LeafControl (contextOf s h) ∨ RecordFault (bookOf s h))

theorem ranges (ok : ¬ Failure s) {b : M.obj} (ba : IU4102.le b s.P.a)
    (D₀ : M.obj) (core : IU4101.Core M.omega s.P.X s.R D₀) :
    IU4101.RangeInto M.omega s.P.X s.R s.J b D₀ := by
  obtain ⟨h,a⟩ := make_batch s core
  exact actual_range_into s h a
    (Classical.byContradiction fun f => ok ⟨D₀,core,h,a,.inl f⟩)
    (Classical.byContradiction fun f => ok ⟨D₀,core,h,a,.inr (.inl f)⟩)
    (fun f => ok ⟨D₀,core,h,a,.inr (.inr f)⟩) ba

def targetCharts (i T : M.obj) :=
  ∃ Y f, (∀ y, M.mem y Y ↔ IU4102.row s.C i y) ∧
    IU4101.Basic M.omega Y T ∧ Chart Y T (cantor M) f

theorem local_lifts (ad : IU4102.AD M.omega) (ok : ¬ Failure s) :
    IU4101.LocalLifts (targetCharts s) M.omega s.P.X s.R s.J s.P.a s.C := by
  intro b c ba cb _
  have ca := IU4103.subOfLe s.trees.height ba c cb
  obtain ⟨Y,T,f,yr,bb,dst⟩ := IU4101ProductRows.all_target_charts s.P.H s.trees.height
    s.tower s.trees.ladders s.trees.spaced.omegaSlots c ca
  exact ⟨Y,T,yr,bb,⟨Y,f,yr,bb,dst⟩,
    fun _ full => selects_of_charts ad s.basis.basic s.chart s.dense dst yr full,
    ranges s ok ba⟩

theorem reverse (ad : IU4102.AD M.omega) (ok : ¬ Failure s)
    {b c q : M.obj} (ba : IU4102.le b s.P.a) (cb : M.mem c b) (pc : ¬ IU4102.void c)
    (raw : IU4101.Represents s.P.X s.J b s.Q q)
    (rev : IU4102.emb (IU4102.row s.Q b) (IU4102.row s.Q c)) :
    IU4101.ReverseCode (targetCharts s) M.omega s.P.X s.R s.J s.C s.E b c := by
  obtain ⟨Y,T,car,bb,chart,sel,range⟩ := local_lifts s ad ok b c ba cb pc
  obtain ⟨g,red⟩ := IU4101.reverseToBorel s.P.H s.tower s.trees.ladders s.trees.height
    (.inl (IU4103.subOfLe s.trees.height ba _ cb)) pc raw sel range rev
  exact ⟨Y,T,g,car,bb,chart,red⟩

/-- A conditional consumer only. No internal absoluteness,
well-ordered-family canonizer, or interval geometry is postulated as
a fact about the current public proof. -/
theorem threshold_consumer (ad : IU4102.AD M.omega) (ok : ¬ Failure s)
    {P₀ p : M.obj} (geom : IU4103.PrefixGeometry s.Q s.P.a P₀) (lo : IU4101.Attained s.Q P₀ s.P.a)
    (w : IU4101.Presentation M.omega s.P.X s.R s.J s.P.a s.Q P₀ p)
    (sim : IU4101.Simultaneous M.omega s.P.X s.R s.J s.P.a)
    (relative : IU4101.RelativeTests (targetCharts s) M.omega s.P.a s.L s.P.X s.R s.J s.C s.E) :
    IU4101.Both M.omega s.P.X s.R s.J s.P.a s.Q :=
  ⟨IU4101.cardinalThresholds_of_inputs s.P.H s.P.hw s.tower s.trees.ladders s.trees.height
    geom lo w sim (local_lifts s ad ok) relative,sim⟩

end IU4101Fusion
