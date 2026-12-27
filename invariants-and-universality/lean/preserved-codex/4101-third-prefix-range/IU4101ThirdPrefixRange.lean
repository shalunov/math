import IU4101ThreeSortStageBorel
import IU4101ThreeSortOutput
import IU4101SecondPrefixRange

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101NumericBorel
open IU4101NumericBorelTrace IU4101CircuitExtension IU4101SignedBasis IU4101RawPayload
open IU4101ThreeSortStage IU4101ThreeSortRun IU4101ThreeSortStageBorel IU4101ThreeSortRowBorel IU4101ThreeSortOutput
open IU4101ThirdKernel IU4101ThirdEquivalence IU4101RectangleGuard IU4101BottomRecords IU4101ResidualScript
open IU4101InternalEnumeration IU4101LookupPoolAlignment IU4101DualSuccessorPlacement
open IU4101CanonicalUpperBorel IU4101AlignedCore IU4102.Native Classical
noncomputable section
namespace IU4101ThirdPrefixRange
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 30000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem actual_least_start (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (h : Coordinates e.P e.z e.i e.j) :
    Presented e.B e.P.X (fun x q => hi q = leastStart e x (lo q)) := by
  refine (actual_choice e.P basis (actual_start e basis raw h.zero_mem h.first_mem h.second_mem
    h.zero_void h.first_succ h.second_succ)).congr (fun x _ q => ?_)
  simp only [lo_cp,hi_cp]
  exact choice_iff (starts_code e (V.const x) (Num.const (lo q)) (Num.norm (V.root M))) (hi q)

theorem actual_least_step (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (h : Coordinates e.P e.z e.i e.j) :
    Presented e.B e.P.X (fun x q => hi q = leastStep e x (lo (lo q)) (hi (lo q))) := by
  refine (actual_choice e.P basis (actual_step e basis raw h.zero_mem h.first_mem h.second_mem
    h.zero_void h.first_succ h.second_succ)).congr (fun x _ q => ?_)
  simp only [lo_cp,hi_cp]
  exact choice_iff (transition_code e (V.const x) (Num.const (lo (lo q))) (Num.const (hi (lo q)))
    (Num.norm (V.root M))) (hi q)

theorem actual_run_value (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (h : Coordinates e.P e.z e.i e.j) :
    Presented e.B e.P.X (fun x q => hi (hi q) = run e x (leastStart e x (lo q)) (lo (hi q))) := by
  have i := actual_least_start e basis raw h
  have s := (actual_least_step e basis raw h).pull
    (f:=fun q => cp (cp (lo (hi q)) (lo (hi (hi q)))) (hi (hi (hi q))))
    (fun d => (d.hi.lo.cp d.hi.hi.lo).cp d.hi.hi.hi)
  refine (trace_projection e.P basis i s).congr (fun x _ q => ?_)
  change _ ↔ hi (hi q) = iter (leastStart e x (lo q)) (leastStep e x) (lo (hi q))
  apply trace_correct
  · exact fun a b => least_step_code e (V.const x) a b
  · intro j
    simp
  · intro n a b
    simp [sequenceIndex]

def observationStage (e : Params M) (j : N M) := S (stageBound e.P (HasPaths e.P) j)

theorem actual_row_at_stage (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (h : Coordinates e.P e.z e.i e.j) :
    Presented e.B e.P.X (fun x q =>
      IU4102.row e.B (hi q).v (image e x (run e x (leastStart e x (lo q)) (observationStage e (hi q))))) := by
  let observe (j : N M) := cp (lo (lo j)) (cp (observationStage e (hi (lo j))) (hi j))
  let ask (j : N M) := cp (hi j) (hi (lo j))
  have a := (actual_run_value e basis raw h).pull (f:=observe)
    (fun d => d.lo.lo.cp ((stage_bound_code e.P (HasPaths e.P) d.lo.hi).s.cp d.hi))
  have b := (actual_candidate_row e basis raw h.zero_mem h.first_mem h.second_mem h.zero_void
    h.first_succ h.second_succ).pull (f:=ask) (fun d => d.hi.cp d.lo.hi)
  refine ((a.and b).exists_where (Rel:=fun a b => a = lo b) (fun a b => a.eq b.lo)).congr (fun x _ q => ?_)
  simp only [observe,ask,lo_cp,hi_cp]
  constructor
  · rintro ⟨v,eq,run,yes⟩
    subst q
    rwa [run] at yes
  · intro h
    let i := run e x (leastStart e x (lo q)) (observationStage e (hi q))
    refine ⟨cp q i,(lo_cp _ _).symm,?_⟩
    simpa only [lo_cp,hi_cp,i] using And.intro (rfl : i = i) h

theorem actual_result_presented (e : Params M) {C G c D Q K : M.obj}
    (basis : Refined e.P C e.B) (h : Coordinates e.P e.z e.i e.j)
    (chart : Chart e.P.X e.B G c) (dense : DenseChart G)
    (bank : RowBank e.P e.B e.z G c D e.O Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned e.p))
    (raw : IU311Internal.Raw M e.p K) (hL : HasPaths e.P → Unbounded e.P.L)
    (lookup : UniformLookup e.table) (sectors : e.r ≠ e.s)
    {q : M.obj} (qx : M.mem q e.P.X) (w : N M) (qw : IU4102.row e.B w.v q) :
    Presented e.B e.P.X (fun x j => IU4102.row e.B j.v (result e w x)) := by
  refine ((actual_row_at_stage e basis raw h).pull (f:=cp w)
    (fun d => (Num.const w).cp d)).congr (fun x _ j => ?_)
  simp only [lo_cp,hi_cp]
  obtain ⟨_,_,st,steps⟩ := actual_three_run (x:=x) e basis h.zero_mem h.first_mem h.second_mem h.zero_void
    h.first_succ h.second_succ chart dense bank sections raw hL lookup sectors qx w qw
  have atStage := limit_row_at e basis raw h.zero_mem h.first_mem h.second_mem h.zero_void
    h.first_succ h.second_succ st steps hL j
  have atLimit := rendered_row_iff_limit e basis raw h.zero_mem h.first_mem h.second_mem h.zero_void
    h.first_succ h.second_succ st steps hL j
  exact atStage.symm.trans atLimit.symm

theorem actual_third_prefix_graph (e : Params M)
    {L C E Q W T A G K' M' B F' J Y q₀ a₃ C' G' c D Q' K : M.obj}
    (diagram : FixedDiagram M.omega e.P.a L C E Q W T A G K' M' e.P.X B F' J Y q₀ e.P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega e.P.a e.z r)
    (tw : IU4102.tower M.omega e.P.a L C E Q) (lad : IU4102.ladder M.omega e.P.a L) (ha : IU4102.ord e.P.a)
    (basis : Refined e.P C' e.B) (h : Coordinates e.P e.z e.i e.j) (s₃ : IU4102.succ e.j a₃)
    (chart : Chart e.P.X e.B G' c) (dense : DenseChart G')
    (bank : RowBank e.P e.B e.z G' c D e.O Q')
    (sections : IU311Internal.RawGoodSections M M.omega Q' (Aligned e.p))
    (raw : IU311Internal.Raw M e.p K) (hL : HasPaths e.P → Unbounded e.P.L)
    (lookup : UniformLookup e.table) (sectors : e.r ≠ e.s)
    {q : M.obj} (qx : M.mem q e.P.X) (w : N M) (qw : IU4102.row e.B w.v q) :
    IU4101.RangeInto M.omega e.P.X e.B J a₃ D := by
  obtain ⟨g,gg,vg,data⟩ := actual_model_graph e basis h chart dense bank sections raw hL lookup sectors qx w qw
  have borel := IU4101SecondPrefixRange.Borel_of_presented (fun x y a => (vg x y).mp a)
    (actual_result_presented e basis h chart dense bank sections raw hL lookup sectors qx w qw)
  refine ⟨g,gg,borel,fun x y u v xu yv => ?_⟩
  have c₁ := (data x u xu).2
  have c₂ := (data y v yv).2
  rw [(vg x u).mp xu |>.2,(vg y v).mp yv |>.2,data_renders,data_renders]
  exact rendered_third_prefix_iff diagram scheduled tw lad ha h s₃ (aligned_raw raw).1
    c₁ c₂ e.r e.s e.table lookup sectors

/-- Actual third positive prefix, fixed original physical ordinal chart and
    arbitrary original dense Core. One same-carrier model Borel graph into
    the Core preserves and reflects the literal third-prefix meet. The
    common lookup and semantic pool are constructed, not supplied as axioms. -/
theorem actual_third_prefix_range_into (P : RawPlan M)
    {L C E Q W T A G K' M' B F' J Y q₀ z i j a₃ C' R G' c D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K' M' P.X B F' J Y q₀ P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (basis : Refined P C' R) (h : Coordinates P z i j) (s₃ : IU4102.succ j a₃)
    (chart : Chart P.X R G' c) (dense : DenseChart G')
    (core : IU4101.Core M.omega P.X R D) (hL : HasPaths P → Unbounded P.L)
    {q : M.obj} (qx : M.mem q P.X) (w : N M) (qw : IU4102.row R w.v q) :
    IU4101.RangeInto M.omega P.X R J a₃ D := by
  obtain ⟨O,Q',bank⟩ := actual_row_bank P basis h.zero_mem h.zero_void chart dense core
  obtain ⟨ι,_,hi⟩ := IU311Internal.map_exists M.omega (V.root M)
  have a (a : M.obj) (h : M.mem a M.omega) : read M ι a = a := hi a h
  obtain ⟨p,K,_,pool,sections⟩ := IU311Internal.actual_raw_good_sections
    (fun j k jh kh eq => (a j jh).symm.trans (eq.trans (a k kh)))
    (fun j h => (a j h).symm ▸ h) bank.tests
  obtain ⟨table,lookup⟩ := shared_lookup_exists M
  let e : Params M := ⟨P,R,z,i,j,p,O,0,1,table⟩
  exact actual_third_prefix_graph e diagram scheduled tw lad ha basis h s₃ chart dense bank
    (aligned_good_sections sections) pool.raw hL lookup nz.symm qx w qw

end IU4101ThirdPrefixRange
