import IU4101FusionAssembly

open IU4101UniformRawLeaf IU4101OrdinalAlphabet IU4101PhysicalEdgeRows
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

variable (e : Context M)

/-- A single original input observation around d cannot fix even
one specific numerical coordinate of its canonical preparation. -/
def Unsettled :=
  ∃ d, M.mem d e.P.X ∧ ∃ j : N M, active e.P (lo j) ∧
    ¬ Near e d (fun x =>
      IU4102.row e.P.O (readLeaf e.P j).v (read M e.F d) ↔ IU4102.row e.P.O (readLeaf e.P j).v x)

theorem erase_unused {x i k n m : M.obj} (h : ¬ (IU4102.void i ∨ IU4102.lim i)) :
    RawTest x i k n m ↔ RawTest x i k n (0 : N M).v := by
  constructor <;> rintro ⟨f,r,a,b,(⟨v,_⟩|c)⟩
  · exact (h v).elim
  · exact ⟨f,r,a,b,.inr c⟩
  · exact (h v).elim
  · exact ⟨f,r,a,b,.inr c⟩

theorem control_of_numerical {C : M.obj} (basis : Refined e.P C e.R)
    (source : IU4102.graph e.F (IU4102.el e.P.X) (IU4102.el e.P.X))
    (settled : ¬ Unsettled e) : LeafControl e := by
  intro d hd i k n m
  have src (z : M.obj) (hz : M.mem z e.P.X) := (IU4103.typed source (legal_read_old source hz)).2
  by_cases valid : usable e.P i k n m
  · obtain ⟨ia,kw,nw,typed⟩ := valid
    let v : N M := asN M m
    let q := cp (rankIndex e.P i) (cp (⟨k,kw⟩ : N M) (cp (⟨n,nw⟩ : N M) v))
    have a := rank_index_actual (P:=e.P) ia
    have act : active e.P (lo q) := by simp only [q,lo_cp]; exact a.2
    have ir : IU4102.val e.P.I i (lo q).v := by
      have h : rank e.P.I (lo q) = i := by simp only [q,lo_cp,a.1]
      exact h ▸ (show IU4102.val e.P.I (rank e.P.I (lo q)) (lo q).v from act)
    have seen : Near e d (fun x => IU4102.row e.P.O (readLeaf e.P q).v (read M e.F d) ↔
        IU4102.row e.P.O (readLeaf e.P q).v x) :=
      Classical.byContradiction fun bad => settled ⟨d,hd,q,act,bad⟩
    have exactRead (x : M.obj) (hx : M.mem x e.P.X) :
        IU4102.row e.P.O (readLeaf e.P q).v x ↔ RawTest x i k n m := by
      have h := ((basis.single _ x).1.symm.trans (physical_leaf e.P basis ir hx))
      have h' : IU4102.row e.P.O (readLeaf e.P q).v x ↔ RawTest x i k n v.v := by
        simpa only [q,lo_cp,hi_cp] using h
      by_cases s : IU4102.void i ∨ IU4102.lim i
      · have eq := congrArg N.v (asN_v (⟨m,typed s⟩ : N M))
        exact h'.trans (by rw [show v.v = m from eq])
      · exact h'.trans ((erase_unused s).trans (erase_unused s).symm)
    obtain ⟨r,h,g⟩ := seen
    exact ⟨r,h,fun z hz a => (exactRead _ (src d hd)).symm.trans ((g z hz a).trans (exactRead _ (src z hz)))⟩
  · obtain ⟨r,h,_⟩ := near_true e basis hd (p:=fun _ => True) (fun _ => trivial)
    exact ⟨r,h,fun z hz _ =>
      ⟨fun u => (valid (actual_test_typed (src d hd) u)).elim,
       fun u => (valid (actual_test_typed (src z hz) u)).elim⟩⟩

variable (s : Setting M)

def Blocked (D₀ : M.obj) :=
  ∃ h : Batch M, Actual s h D₀ ∧
    (¬ PhysicalStep (contextOf s h) ∨ Unsettled (contextOf s h) ∨ RecordFault (bookOf s h))

/-- An unconditional alternative for every Core, in the same presentation.
The obstruction has only the pointwise step, single-coordinate, and
record-level forms. -/
theorem range_or_local_block {D₀ : M.obj} (core : IU4101.Core M.omega s.P.X s.R D₀) :
    Blocked s D₀ ∨
    ∃ g, IU4102.graph g (IU4102.el s.P.X) (IU4102.el D₀) ∧ IU4101.Borel M.omega s.R s.R g ∧
      ∀ b, IU4102.le b s.P.a → ∀ d t u v, IU4102.val g d u → IU4102.val g t v →
        (IU4102.meet s.J b d t ↔ IU4102.meet s.J b u v) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro ok
  obtain ⟨h,a⟩ := make_batch s core
  exact all_cuts_graph s h a
    (Classical.byContradiction fun f => ok ⟨h,a,.inl f⟩)
    (control_of_numerical _ s.basis a.graph (fun f => ok ⟨h,a,.inr (.inl f)⟩))
    (fun f => ok ⟨h,a,.inr (.inr f)⟩)

def LocalBlock := ∃ D₀, IU4101.Core M.omega s.P.X s.R D₀ ∧ Blocked s D₀

theorem no_failure (ok : ¬ LocalBlock s) : ¬ Failure s := by
  rintro ⟨D₀,core,h,a,f|f|f⟩
  · exact ok ⟨D₀,core,h,a,.inl f⟩
  · exact f (control_of_numerical _ s.basis a.graph (fun bad => ok ⟨D₀,core,h,a,.inr (.inl bad)⟩))
  · exact ok ⟨D₀,core,h,a,.inr (.inr f)⟩

/-- A specific surviving coded reduction, including the actual cutoff,
its short residual tail, the offending arbitrary target, and the
absence of a defect in every valid realization of the very same code.
This does not supply a valid realization. -/
def SurvivingCode :=
  ∃ b t c Z Y T g A₀ N₀ O, ¬ IU4102.void b ∧ IU4102.le b s.P.a ∧ IU4101.Threshold s.P.a b t ∧
    IU4102.tail t s.P.a c ∧ M.mem c b ∧ ¬ IU4102.void c ∧ IU4101.Every s.Q s.P.a b Z ∧
    IU4102.emb (IU4102.row s.Q t) (IU4102.el Z) ∧ targetCharts s c T ∧
    (∀ y, M.mem y Y ↔ IU4102.row s.C c y) ∧ IU4101.Basic M.omega Y T ∧
    IU4101.Reduction M.omega s.P.X s.R s.J b s.C s.E c T g ∧
    IU4101.Matrix M.omega A₀ ∧ IU4101.Matrix M.omega N₀ ∧ IU4101.Matrix M.omega O ∧
    IU4101.Founded M.omega A₀ ∧ IU4101.OnCode M.omega s.R T g A₀ N₀ O ∧
    ∀ d : IU4101.Pin M.omega s.P.a s.L s.P.X s.R s.J b s.C s.E c T A₀ N₀ O, d.Valid → ¬ d.Bad

/-- No physical, finite-observation, record or relative success
hypothesis. The external interval/presentation and family inputs
remain explicitly named. This is a diagnostic alternative. -/
theorem threshold_or_block (ad : IU4102.AD M.omega)
    {P₀ p : M.obj} (geom : IU4103.PrefixGeometry s.Q s.P.a P₀) (lo : IU4101.Attained s.Q P₀ s.P.a)
    (w : IU4101.Presentation M.omega s.P.X s.R s.J s.P.a s.Q P₀ p)
    (sim : IU4101.Simultaneous M.omega s.P.X s.R s.J s.P.a) :
    IU4101.Both M.omega s.P.X s.R s.J s.P.a s.Q ∨ LocalBlock s ∨ SurvivingCode s := by
  by_cases bad : LocalBlock s
  · exact .inr (.inl bad)
  rcases IU4101.testsOrCircuit s.P.H s.P.hw s.tower s.trees.ladders s.trees.height
    geom lo w sim (local_lifts s ad (no_failure s bad)) with h|f
  · exact .inl ⟨h,sim⟩
  · exact .inr (.inr f)

end IU4101Fusion
