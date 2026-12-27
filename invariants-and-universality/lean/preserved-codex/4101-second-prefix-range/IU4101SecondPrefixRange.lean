import IU4101TwoSortRunBorel
import IU4101TwoSortOutputRows

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101NumericBorel
open IU4101TwoSortStageBorel IU4101TwoSortRunBorel IU4101TwoSortRun IU4101TwoSortFamily
open IU4101TwoSortOutputRows IU4101ResidualScript IU4101InternalEnumeration IU4102.Native
open IU4101RectangleGuard IU4101BottomRecords IU4101AlignedCore IU4101LookupPoolAlignment
open IU4101DualSuccessorPlacement IU4101FirstSuccessorPlacement IU4101TwoSortSeparation Classical
noncomputable section
namespace IU4101SecondPrefixRange
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 25000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def observationStage (e : Params M) (j : N M) := S (stageBound e.P (HasPaths e.P) j)

theorem actual_row_at_computed_stage (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s) :
    Presented e.B e.P.X (fun x q =>
      let e' := withSource e x
      let i := run e' (canonicalTarget e') (leastInitial e' (lo q)) (observationStage e (hi q))
      IU4102.row e.B (hi q).v (image e' i)) := by
  let observe (j : N M) := cp (lo (lo j)) (cp (observationStage e (hi (lo j))) (hi j))
  let ask (j : N M) := cp (hi j) (hi (lo j))
  have ar := (actual_run_value e basis raw za sa zv one).pull (f:=observe)
    (fun d => d.lo.lo.cp ((stage_bound_code e.P (HasPaths e.P) d.lo.hi).s.cp d.hi))
  have row := (candidate_row e basis raw za sa zv one).pull (f:=ask) (fun d => d.hi.cp d.lo.hi)
  refine ((ar.and row).exists_where (Rel:=fun a b => a = lo b) (fun a b => a.eq b.lo)).congr (fun x _ q => ?_)
  simp only [observe,ask,lo_cp,hi_cp]
  constructor
  · rintro ⟨v,eq,run,yes⟩
    subst q
    rwa [run] at yes
  · intro h
    let e' := withSource e x
    let i := run e' (canonicalTarget e') (leastInitial e' (lo q)) (observationStage e (hi q))
    refine ⟨cp q i,(lo_cp _ _).symm,?_⟩
    simpa only [lo_cp,hi_cp,i,e'] using And.intro (rfl : i = i) h

theorem presented_actual_output (e : Params M) {C G c D Q K : M.obj}
    (basis : Refined e.P C e.B) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s)
    (chart : Chart e.P.X e.B G c) (dense : DenseChart G)
    (bank : RowBank e.P e.B e.z G c D e.U Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned e.p))
    (raw : IU311Internal.Raw M e.p K) (hL : HasPaths e.P → Unbounded e.P.L)
    (up : UpperArm e.table) (dn : LowerArm e.table)
    (q : M.obj) (qx : M.mem q e.P.X) (w : N M) (qw : IU4102.row e.B w.v q) :
    Presented e.B e.P.X (fun x j => IU4102.row e.B j.v (internalOutput e w x)) := by
  refine ((actual_row_at_computed_stage e basis raw za sa zv one).pull
    (f:=cp w) (fun d => (Num.const w).cp d)).congr (fun x _ j => ?_)
  simp only [lo_cp,hi_cp]
  let e' := withSource e x
  have start : ∃ a, InitialSafe e' w a := by
    obtain ⟨a,h,s,_,_,_⟩ := actual_canonical_run e' basis za sa zv one chart dense bank sections
      raw hL up dn q qx w qw
    exact ⟨a,h,s⟩
  let v := leastInitial e' w
  have safe := IU4101TwoSortFamily.actual_least_initial e' start
  let t := canonicalTarget e'
  have tt : Inside t := canonical_inside e'
  obtain ⟨good,steps⟩ := run_actual e' tt safe.1
    (stage_exists e' basis za sa zv one chart dense bank sections raw hL up dn _ (canonical_valid e'))
  have d := limit_row_at e' basis raw za sa zv one tt v good steps hL j
  have r := rendered_row_iff_limit e' basis raw za sa zv one tt v good steps hL j
  exact d.symm.trans r.symm

theorem Borel_of_presented {X R B g : M.obj} {f : M.obj → M.obj}
    (read : ∀ x y, IU4102.val g x y → M.mem x X ∧ y = f x)
    (h : Presented R X (fun x j => IU4102.row B j.v (f x))) :
    IU4101.Borel M.omega R B g := by
  obtain ⟨E,L,k,dk,me,ml,well,run⟩ := h
  obtain ⟨G,mg,gr⟩ := IU4101Dictionary.actual_matrix (fun i j : N M => j = k i)
    (fun a b => b.eq (dk a))
  refine ⟨E,L,G,me,ml,mg,well,fun x y h => ?_⟩
  obtain ⟨xx,rfl⟩ := read _ _ h
  obtain ⟨t,eval,out⟩ := run x xx
  refine ⟨t,eval,fun j jh => ?_⟩
  let i : N M := ⟨j,jh⟩
  refine (out i).symm.trans ?_
  constructor
  · intro h
    exact ⟨(k i).v,(k i).ok,(gr i (k i)).mpr rfl,h⟩
  · rintro ⟨z,z0,p,ht⟩
    let a : N M := ⟨z,z0⟩
    have eq : a = k i := (gr i a).mp p
    exact congrArg N.v eq ▸ ht

theorem actual_second_prefix_graph (e : Params M)
    {L C E Q W T A G K' M' B F' Meet Y q₀ t C' G' c D Q' K : M.obj}
    (diagram : FixedDiagram M.omega e.P.a L C E Q W T A G K' M' e.P.X B F' Meet Y q₀ e.P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega e.P.a e.z r)
    (tw : IU4102.tower M.omega e.P.a L C E Q) (lad : IU4102.ladder M.omega e.P.a L) (ha : IU4102.ord e.P.a)
    (basis : Refined e.P C' e.B) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s) (two : IU4102.succ e.s t)
    (chart : Chart e.P.X e.B G' c) (dense : DenseChart G')
    (bank : RowBank e.P e.B e.z G' c D e.U Q')
    (sections : IU311Internal.RawGoodSections M M.omega Q' (Aligned e.p))
    (raw : IU311Internal.Raw M e.p K) (hL : HasPaths e.P → Unbounded e.P.L)
    (up : UpperArm e.table) (dn : LowerArm e.table)
    (q : M.obj) (qx : M.mem q e.P.X) (w : N M) (qw : IU4102.row e.B w.v q) :
    IU4101.RangeInto M.omega e.P.X e.B Meet t D := by
  obtain ⟨g,gg,read,rel⟩ := actual_internal_second_graph e diagram scheduled tw lad ha basis za sa zv one two
    chart dense bank sections raw hL up dn q qx w qw
  exact ⟨g,gg,Borel_of_presented (fun x y h => (read x y).mp h)
    (presented_actual_output e basis za sa zv one chart dense bank sections raw hL up dn q qx w qw),rel⟩

/-- Same original fixed physical carrier and designated second prefix:
    one actual Borel map, preserving and reflecting the specified equivalence,
    with image inside the arbitrary original
    Core, not a separately chosen family of pointwise chart witnesses.
    The explicit fixed ladder class is the one of the two-sort chart. -/
theorem actual_second_prefix_range_into (P : RawPlan M)
    {L C E Q W T A G K' M' B F' Meet Y q₀ z s t C' R G' c D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K' M' P.X B F' Meet Y q₀ P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (basis : Refined P C' R) (za : M.mem z P.a) (sa : M.mem s P.a)
    (zv : IU4102.void z) (one : IU4102.succ z s) (two : IU4102.succ s t)
    (chart : Chart P.X R G' c) (dense : DenseChart G')
    (core : IU4101.Core M.omega P.X R D) (hL : HasPaths P → Unbounded P.L)
    (q : M.obj) (qx : M.mem q P.X) (w rank : N M) (qw : IU4102.row R w.v q) :
    IU4101.RangeInto M.omega P.X R Meet t D := by
  obtain ⟨U,Q',bank⟩ := actual_row_bank P basis za zv chart dense core
  obtain ⟨ι,_,hi⟩ := IU311Internal.map_exists M.omega (V.root M)
  have i (a : M.obj) (h : M.mem a M.omega) : read M ι a = a := hi a h
  obtain ⟨p,K,_,pool,sections⟩ := IU311Internal.actual_raw_good_sections
    (fun j k jh kh eq => (i j jh).symm.trans (eq.trans (i k kh)))
    (fun j h => (i j h).symm ▸ h) bank.tests
  obtain ⟨table,up,dn⟩ := actual_shared_two_sort_placement M
  let e : Params M := ⟨P,R,z,s,p,q,U,rank,table⟩
  exact actual_second_prefix_graph e diagram scheduled tw lad ha basis za sa zv one two chart dense bank
    (aligned_good_sections sections) pool.raw hL up dn q qx w qw

end IU4101SecondPrefixRange
