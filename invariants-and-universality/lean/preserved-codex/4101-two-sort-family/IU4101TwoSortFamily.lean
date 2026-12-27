import IU4101TwoSortPoint

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101FiniteBasis IU4101BottomRecords IU4101FirstSuccessorRecords IU4101FirstSuccessorRestriction
open IU4101TwoSortPhysical IU4101TwoSortStage IU4101RectangleRows IU4101RectangleGuard
open IU4101TwoSortOpenStep IU4101ResidualScript IU4101TwoSortCoverage IU4101TwoSortRun IU4101TwoSortLimit
open IU4101TwoSortPoint IU4101InternalEnumeration IU4101LookupPoolAlignment IU4102.Native Classical
open IU4101DualSuccessorPlacement IU4101TwoSortSemantics
noncomputable section
namespace IU4101TwoSortFamily
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 22000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def withSource (e : Params M) (x : M.obj) : Params M := {e with x := x}

theorem image_family (e : Params M) {x : Γ → M.obj} (dx : V A x) {v : Γ → N M} (dv : Num A v) :
    V A (fun t => image (withSource e (x t)) (v t)) :=
  render_code (V.const e.P.a) (V.const e.z) (V.const e.s) (V.const (Aligned e.p)) dx
    (residual_code e.P dv.hi.hi.hi.lo dv.hi.hi.hi.hi) (Num.const e.rank) (RV.const e.table)
    (frontier_code dv.lo) (frontier_code dv.hi.lo)

private theorem row_code {B n x : Γ → M.obj} (dB : V A B) (dn : V A n) (dx : V A x) :
    IU823FO.D A (fun t => IU4102.row (B t) (n t) (x t)) := by
  apply IU823FO.D.congr (p:=fun t => ∃ U, M.atPair (B t) (n t) U ∧ M.mem (x t) U)
  · apply IU823FO.D.ex
    exact ((dn.up.ord (V.last A)).mem dB.up).and (dx.up.mem (V.last A))
  · intro t
    unfold IU4102.row
    exact exists_congr fun _ => and_congr_left' (val_iff _ _ _).symm

private theorem stage_exact_family (e : Params M) {x : Γ → M.obj} (dx : V A x)
    {v : Γ → N M} (dv : Num A v) :
    IU823FO.D A (fun t => Exact (Aligned e.p) e.z e.s (x t) (image (withSource e (x t)) (v t))
      e.rank e.table (stageL (v t)) (stageU (v t))) := by
  let r := image_family e dx dv
  have loose := matches_code (V.const (Aligned e.p)) (V.const e.z)
    (V.const e.s) dx (lower_of_code (V.const e.z) r)
    (r.rd (V.const e.s)) (Num.const e.rank) (Num.const 0) (RV.const e.table) dv.lo dv.hi.lo
  have pinned : IU823FO.D A (fun t => ∀ j : N M, j < lo (stageL (v t)) →
      read M (lowerOf e.z (image (withSource e (x t)) (v t))) j.v =
        outputAt (Aligned e.p) e.z (x t) (look (stageL (v t)) j)) := by
    apply IU823FO.D.allN
    let j := Num.norm (V.last A)
    exact (j.lt dv.up.lo.lo).imp
      (((lower_of_code (V.const e.z) r.up).rd j.v).eq
        (output_at_code (V.const (Aligned e.p)) (V.const e.z) dx.up (dv.up.lo.look j)))
  exact (loose.and pinned).congr (fun _ => ⟨fun h =>
    ⟨h.1.lower_diff,h.1.upper_diff,h.1.upper_valid,h.2,h.1.edge⟩,
    fun h => ⟨h.matches 0,h.lower_read⟩⟩)

theorem legal_family (e : Params M) {x : Γ → M.obj} (dx : V A x) {v : Γ → N M} (dv : Num A v) :
    IU823FO.D A (fun t => Legal (withSource e (x t)) (v t)) :=
  (stage_exact_family e dx dv).and (row_code (V.const e.B) dv.hi.hi.lo.v (image_family e dx dv))

private theorem lower_occurs_family (e : Params M) {x : Γ → M.obj} (dx : V A x) {L j : Γ → N M}
    (dl : Num A L) (dj : Num A j) :
    IU823FO.D A (fun t => Occurs (outputAt (Aligned e.p) e.z (x t)) (L t) (j t)) := by
  apply IU823FO.D.exN
  let k := Num.norm (V.last A)
  exact (k.lt dl.up.lo).and
    ((output_at_code (V.const (Aligned e.p)) (V.const e.z) dx.up (dl.up.look k)).eq
      (output_at_code (V.const (Aligned e.p)) (V.const e.z) dx.up dj.up))

private theorem upper_occurs_family (e : Params M) {x : Γ → M.obj} (dx : V A x) {U j : Γ → N M}
    (du : Num A U) (dj : Num A j) :
    IU823FO.D A (fun t => Occurs (packedRecord e.z e.s (x t)) (U t) (j t)) := by
  apply IU823FO.D.exN
  let k := Num.norm (V.last A)
  exact (k.lt du.up.lo).and
    ((packed_record_code (V.const e.z) (V.const e.s) dx.up (du.up.look k)).eq
      (packed_record_code (V.const e.z) (V.const e.s) dx.up dj.up))

private theorem secure_family (e : Params M) {x : Γ → M.obj} (dx : V A x) {v i : Γ → N M}
    (dv : Num A v) (di : Num A i) :
    IU823FO.D A (fun t => Secures (P:=e.P) e.B (image (withSource e (x t)) (v t))
      (HasPaths e.P) (i t) (stageRow (v t))) := by
  refine (row_code (V.const e.B) dv.hi.hi.lo.v (image_family e dx dv)).and ?_
  apply IU823FO.D.all
  exact (row_code (V.const e.B) dv.up.hi.hi.lo.v (V.last A)).imp
    (agree_code e.P (HasPaths e.P) (image_family e dx.up dv.up) (V.last A) di.up)

theorem transition_family (e : Params M) {x : Γ → M.obj} (dx : V A x)
    {tar : Γ → Fn M} {n v w : Γ → N M}
    (dt : FnV A tar) (dn : Num A n) (dv : Num A v) (dw : Num A w) :
    IU823FO.D A (fun t => Transition (withSource e (x t)) (tar t) (n t) (v t) (w t)) := by
  refine (legal_family e dx dw).and ((initial_code dv.lo dw.lo).and
    ((initial_code dv.hi.lo dw.hi.lo).and ((dn.le dw.lo.lo).and ((dn.le dw.hi.lo.lo).and
      ((lower_occurs_family e dx dw.lo dn).and ((upper_occurs_family e dx dw.hi.lo (dt.call dn)).and
        ((secure_family e dx dw dn).and ?_)))))))
  apply IU823FO.D.all
  let y := V.last A
  exact (row_code (V.const e.B) dw.up.hi.hi.lo.v y).imp
    ((row_code (V.const e.B) dv.up.hi.hi.lo.v y).and (y.mem ((V.const e.U).rd dn.up.v)))

theorem least_stage_family (e : Params M) {x : Γ → M.obj} (dx : V A x)
    {tar : Γ → Fn M} {n v : Γ → N M} (dt : FnV A tar) (dn : Num A n) (dv : Num A v) :
    Num A (fun t => leastStage (withSource e (x t)) (tar t) (n t) (v t)) := by
  unfold leastStage TraceP.Least
  apply Num.pick
  let w := Num.norm (V.last A)
  apply IU823FO.D.and (transition_family e dx.up dt.up dn.up dv.up w)
  apply IU823FO.D.allN
  let k := Num.norm (V.last A.up)
  exact (k.lt w.up).imp (transition_family e dx.up.up dt.up.up dn.up.up dv.up.up k).neg

theorem target_family (e : Params M) {x : Γ → M.obj} (dx : V A x) :
    FnV A (fun t => canonicalTarget (withSource e (x t))) :=
  enum_code (first_indices_code (V.const e.z) (V.const e.s) dx.up) (Num.norm (V.last A))

theorem run_family (e : Params M) {x : Γ → M.obj} (dx : V A x) {v : Γ → N M} (dv : Num A v) :
    FnV A (fun t => run (withSource e (x t)) (canonicalTarget (withSource e (x t))) (v t)) := by
  change Num A.up (fun t => run (withSource e (x t.1)) (canonicalTarget (withSource e (x t.1)))
    (v t.1) (asN M t.2))
  exact Num.iter (s:=fun (t : Γ × M.obj) =>
    leastStage (withSource e (x t.1)) (canonicalTarget (withSource e (x t.1)))) dv.up
    (Num.norm (V.last A))
    (least_stage_family e dx.up.up.up (target_family e dx.up.up.up)
      (Num.norm (V.last A.up)).up (Num.norm (V.last A.up.up)))

def InitialSafe (e : Params M) (w v : N M) :=
  Legal e v ∧ ∀ y, IU4102.row e.B (stageRow v).v y → IU4102.row e.B w.v y

theorem initial_family (e : Params M) {x : Γ → M.obj} (dx : V A x) {w v : Γ → N M}
    (dw : Num A w) (dv : Num A v) :
    IU823FO.D A (fun t => InitialSafe (withSource e (x t)) (w t) (v t)) := by
  refine (legal_family e dx dv).and ?_
  apply IU823FO.D.all
  let y := V.last A
  exact (row_code (V.const e.B) dv.up.hi.hi.lo.v y).imp (row_code (V.const e.B) dw.up.v y)

def leastInitial (e : Params M) (w : N M) := pick 0 (TraceP.Least (InitialSafe e w))

theorem least_initial_family (e : Params M) {x : Γ → M.obj} (dx : V A x) {w : Γ → N M}
    (dw : Num A w) : Num A (fun t => leastInitial (withSource e (x t)) (w t)) := by
  unfold leastInitial TraceP.Least
  apply Num.pick
  let v := Num.norm (V.last A)
  apply IU823FO.D.and (initial_family e dx.up dw.up v)
  apply IU823FO.D.allN
  let u := Num.norm (V.last A.up)
  exact (u.lt v.up).imp (initial_family e dx.up.up dw.up.up u).neg

theorem actual_least_initial (e : Params M) {w : N M} (h : ∃ v, InitialSafe e w v) :
    InitialSafe e w (leastInitial e w) := by
  obtain ⟨v,hv⟩ := TraceP.least_exists
    (initial_family e (V.const e.x) (Num.const w) (Num.norm (V.root M))) (by
      simpa only [withSource] using h)
  have hv' : TraceP.Least (InitialSafe e w) v := by simpa only [withSource] using hv
  have eq : leastInitial e w = v :=
    pick_spec hv' (fun _ b => anti (TraceP.Least.le b hv'.1) (TraceP.Least.le hv' b.1))
  exact eq.symm ▸ hv'.1

theorem final_lower_family (e : Params M) {x : Γ → M.obj} (dx : V A x) {v : Γ → N M}
    (dv : Num A v) :
    FnV A (fun t => finalLower (withSource e (x t)) (canonicalTarget (withSource e (x t))) (v t)) := by
  let j := Num.norm (V.last A)
  exact (((run_family e dx.up dv.up).call j.s.s).lo.look j)

theorem final_upper_family (e : Params M) {x : Γ → M.obj} (dx : V A x) {v : Γ → N M}
    (dv : Num A v) :
    FnV A (fun t => finalUpper (withSource e (x t)) (canonicalTarget (withSource e (x t))) (v t)) := by
  let j := Num.norm (V.last A)
  exact (((run_family e dx.up dv.up).call j.s.s).hi.lo.look j)

theorem limit_family (e : Params M) {x : Γ → M.obj} (dx : V A x) {v : Γ → N M}
    (dv : Num A v) :
    V A (fun t => limit (withSource e (x t)) (canonicalTarget (withSource e (x t))) (v t)) := by
  let j := Num.norm (V.last A)
  let q := image_family e dx.up ((run_family e dx.up dv.up).call j.s.s)
  let n := (natural_payload_code q (V.const e.P.I) (V.const e.P.L)).call j
  let b := (binary_payload_code q (V.const e.P.I) (V.const e.P.B)).bit.call j
  exact rebuild_code (V.const e.P.a) (V.const e.P.I) (V.const e.P.B) (V.const e.P.L)
    (show FnV A (fun t => diagonalN (withSource e (x t)) (canonicalTarget (withSource e (x t))) (v t)) from n).graph
    (show FnV A (fun t => diagonalBit (withSource e (x t)) (canonicalTarget (withSource e (x t))) (v t)) from b).tape

def internalOutput (e : Params M) (w : N M) (x : M.obj) :=
  let e' := withSource e x
  let v := leastInitial e' w
  render e.P.a e.z e.s (Aligned e.p) x (limit e' (canonicalTarget e') v) e.rank e.table
    (finalLower e' (canonicalTarget e') v) (finalUpper e' (canonicalTarget e') v)

theorem internal_output_code (e : Params M) {w : Γ → N M} (dw : Num A w)
    {x : Γ → M.obj} (dx : V A x) :
    V A (fun t => internalOutput e (w t) (x t)) := by
  let v := least_initial_family e dx dw
  exact render_code (V.const e.P.a) (V.const e.z) (V.const e.s) (V.const (Aligned e.p)) dx
    (limit_family e dx v) (Num.const e.rank) (RV.const e.table) (final_lower_family e dx v) (final_upper_family e dx v)

theorem actual_output_family (e : Params M) {C G c D Q K : M.obj}
    (basis : Refined e.P C e.B) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s)
    (chart : Chart e.P.X e.B G c) (dense : DenseChart G)
    (bank : RowBank e.P e.B e.z G c D e.U Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned e.p))
    (raw : IU311Internal.Raw M e.p K) (hL : HasPaths e.P → Unbounded e.P.L)
    (up : UpperArm e.table) (dn : LowerArm e.table)
    (q : M.obj) (qx : M.mem q e.P.X) (w : N M) (qw : IU4102.row e.B w.v q) (x : M.obj) :
    M.mem (internalOutput e w x) D ∧ IU4102.row e.B w.v (internalOutput e w x) ∧
      ∃ (base : M.obj) (lower upper : Fn M), M.mem base e.P.X ∧ Inside lower ∧ Inside upper ∧
        LowerComplete (Aligned e.p) e.z x lower ∧ UpperComplete e.z e.s x upper ∧
        internalOutput e w x = render e.P.a e.z e.s (Aligned e.p) x base e.rank e.table lower upper := by
  let e' := withSource e x
  have init : ∃ v, InitialSafe e' w v := by
    obtain ⟨v,h,k,_,_,_⟩ := actual_canonical_run e' basis za sa zv one chart dense bank sections
      raw hL up dn q qx w qw
    exact ⟨v,h,k⟩
  let v := leastInitial e' w
  have actual := actual_least_initial e' init
  obtain ⟨st,steps⟩ := run_actual e' (canonical_inside e') actual.1
    (stage_exists e' basis za sa zv one chart dense bank sections raw hL up dn _ (canonical_valid e'))
  have h := rendered_limit_core e' basis bank raw za sa zv one (canonical_inside e') v st steps hL
  refine ⟨h.2.1,actual.2 _ ?_,limit e' (canonicalTarget e') v,
    finalLower e' (canonicalTarget e') v,finalUpper e' (canonicalTarget e') v,
    limit_in_X e' _ _,final_lower_inside e' (canonical_inside e') v,
    final_upper_inside e' (canonical_inside e') v,
    final_lower_complete e' (canonical_inside e') v steps,
    final_upper_complete e' (canonical_inside e') v st steps (canonical_complete e'),rfl⟩
  have step : Step (leastStage e' (canonicalTarget e')) :=
    fun n m => least_stage_code e' (FnV.fixed (canonical_inside e')) n m
  have zv' : run e' (canonicalTarget e') v 0 = v := iter_zero v step
  have h' := h.2.2 0
  rw [zv'] at h'
  exact h'

/-- One actual model graph on the entire original carrier, produced by the
    uniform internally numerical family rather than selecting independent
    pointwise witnesses externally. Borel certification is separate. -/
theorem actual_model_graph (e : Params M) {C G c D Q K : M.obj}
    (basis : Refined e.P C e.B) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s)
    (chart : Chart e.P.X e.B G c) (dense : DenseChart G)
    (bank : RowBank e.P e.B e.z G c D e.U Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned e.p))
    (raw : IU311Internal.Raw M e.p K) (hL : HasPaths e.P → Unbounded e.P.L)
    (up : UpperArm e.table) (dn : LowerArm e.table)
    (q : M.obj) (qx : M.mem q e.P.X) (w : N M) (qw : IU4102.row e.B w.v q) :
    ∃ g, IU4102.graph g (IU4102.el e.P.X) (IU4102.el D) ∧
      (∀ x y, IU4102.val g x y ↔ M.mem x e.P.X ∧ y = internalOutput e w x) ∧
      (∀ x y, IU4102.val g x y → IU4102.row e.B w.v y ∧
        ∃ (base : M.obj) (lower upper : Fn M), M.mem base e.P.X ∧ Inside lower ∧ Inside upper ∧
          LowerComplete (Aligned e.p) e.z x lower ∧ UpperComplete e.z e.s x upper ∧
          y = render e.P.a e.z e.s (Aligned e.p) x base e.rank e.table lower upper) := by
  let f := actual_output_family e basis za sa zv one chart dense bank sections raw hL up dn q qx w qw
  obtain ⟨g,gg,vg⟩ := graph_exact e.P.X (P:=IU4102.el D)
    (internal_output_code e (Num.const w) (V.root M)) (fun x _ => (f x).1)
  exact ⟨g,gg,vg,fun x y h => ((vg x y).mp h).2.symm ▸ (f x).2⟩

/-- The exact second-cut meet is preserved and reflected by one *internal*
    source-to-Core graph. This does not assert the original Borel predicate. -/
theorem actual_internal_second_graph (e : Params M)
    {L C E Q W T A G K' M' B F' S Y q₀ t C' G' c D Q' K : M.obj}
    (diagram : FixedDiagram M.omega e.P.a L C E Q W T A G K' M' e.P.X B F' S Y q₀ e.P.O)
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
    ∃ g, IU4102.graph g (IU4102.el e.P.X) (IU4102.el D) ∧
      (∀ x y, IU4102.val g x y ↔ M.mem x e.P.X ∧ y = internalOutput e w x) ∧
      (∀ x y u v, IU4102.val g x u → IU4102.val g y v →
        (IU4102.meet S t x y ↔ IU4102.meet S t u v)) := by
  obtain ⟨g,gg,vg,head⟩ := actual_model_graph e basis za sa zv one chart dense bank sections raw hL up dn q qx w qw
  refine ⟨g,gg,vg,fun x y u v xu yv => ?_⟩
  have xX := (IU4103.typed gg xu).1
  have yX := (IU4103.typed gg yv).1
  obtain ⟨_,baseX,lx,ux,bx,li,ui,lc,uc,rfl⟩ := head x u xu
  obtain ⟨_,baseY,ly,uy,by',lj,uj,ld,ud,rfl⟩ := head y v yv
  exact IU4101TwoSortSeparation.rendered_second_prefix_iff diagram scheduled tw lad ha
    e.rank dn li ui lj uj (aligned_raw raw).1 za sa zv one two xX yX bx by' lc ld uc ud

end IU4101TwoSortFamily
