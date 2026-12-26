import IU862NativeBorelContinuityAbove

/-! Literal same-model degree output from the actual raw countable
product, with all event pullbacks and finite restrictions preserved. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6300000
set_option maxRecDepth 6800

def DegreeGraph (M : Model.{u}) (I r : M.obj) :=
  InternalGraph M I (fun i => degree (view M (read M r i)))

theorem degreeGraph_graph (I r : M.obj) :
    GraphOn M I (DegreeGraph M I r) (fun i => degree (view M (read M r i))) :=
  internal_graph_spec (V.degree (RV.view ((V.const r).rd (V.root M))))

theorem degreeGraph_read (r : M.obj) {I i : M.obj} (h : M.mem i I) :
    read M (DegreeGraph M I r) i = degree (view M (read M r i)) :=
  at_read (degreeGraph_graph I r) h

theorem degreeGraph_arrays (I r : M.obj) :
    M.mem (DegreeGraph M I r) (Arrays M I) :=
  (arrays_spec _ _).mpr (maps_of_graph (degreeGraph_graph _ _)
    (fun _ _ => (deg_spec _).mpr ⟨_,rfl⟩))

theorem degreeGraph_represents {I p r : M.obj} (h : RepresentsRows M I p r)
    (a : M.mem p (Arrays M I)) : DegreeGraph M I r = p := by
  apply maps_eq_at ((arrays_spec _ _).mp (degreeGraph_arrays I r)) ((arrays_spec _ _).mp a)
  intro i hi
  rw [degreeGraph_read r hi]
  exact h.2 _ hi

variable {Γ : Type u} {C : Ctx M Γ}

theorem vDegreeGraph {I r : Γ → M.obj} (di : V C I) (dr : V C r) :
    V C (fun t => DegreeGraph M (I t) (r t)) := by
  apply V.spec (r:=fun t f => GraphOn M (I t) f (fun i => degree (view M (read M (r t) i))))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last C).up)
    apply D.ex
    let i := V.last C.up.up
    exact (i.mem di.up.up.up).and
      ((V.last C.up).up.eq (i.ord (V.degree (RV.view (dr.up.up.up.rd i)))))
  · exact fun t f => ⟨fun h => M.ext _ _ fun z => (h z).trans (degreeGraph_graph _ _ z).symm,
      by rintro rfl; exact degreeGraph_graph _ _⟩

def TapeDegrees (M : Model.{u}) (x : Real M) :=
  DegreeGraph M M.omega (Unflatten M x)

theorem vTapeDegrees {x : Γ → Real M} (dx : RV C x) :
    V C (fun t => TapeDegrees M (x t)) := vDegreeGraph (V.const M.omega) (vUnflatten dx)

theorem tapeDegrees_arrays (x : Real M) : M.mem (TapeDegrees M x) (Arrays M M.omega) :=
  degreeGraph_arrays _ _

theorem tapeDegrees_onto (ad : AD M) {p : M.obj} (h : M.mem p (Arrays M M.omega)) :
    ∃ x : Real M, TapeDegrees M x = p := by
  obtain ⟨R,r⟩ := representative_bank_of_ad ad (fun _ h => h) ((arrays_spec _ _).mp h)
  refine ⟨Flatten M R,?_⟩
  unfold TapeDegrees
  rw [unflatten_flatten ((rawSpace_spec _ _).mpr r.1),degreeGraph_represents r h]

theorem degreeGraph_restrict {I J : M.obj} (s : M.sub I J) (r : M.obj) :
    Restrict M I (DegreeGraph M J r) = DegreeGraph M I (Restrict M I r) := by
  apply graphOn_eq (restrict_graph _ _) (degreeGraph_graph _ _)
  intro i hi
  rw [degreeGraph_read _ (s _ hi),at_read (restrict_graph _ _) hi]

def DegreePullback (M : Model.{u}) (A : M.obj) :=
  collect M fun x => M.mem x (IU882.C M) ∧ M.mem (TapeDegrees M (view M x)) A

theorem degreePullback_spec (A x : M.obj) : M.mem x (DegreePullback M A) ↔
    M.mem x (IU882.C M) ∧ M.mem (TapeDegrees M (view M x)) A :=
  collect_spec _ (sep _ ((vTapeDegrees (RV.view (V.root M))).mem (V.const A))) _

theorem degreePullback_real (A : M.obj) (x : Real M) :
    M.mem x.v (DegreePullback M A) ↔ M.mem (TapeDegrees M x) A := by
  rw [degreePullback_spec,view_eq,and_iff_right ((C_spec _).mpr ⟨x,rfl⟩)]

theorem vDegreePullback {A : Γ → M.obj} (da : V C A) :
    V C (fun t => DegreePullback M (A t)) := by
  apply V.spec (r:=fun t E => ∀ x, M.mem x E ↔ M.mem x (IU882.C M) ∧ M.mem (TapeDegrees M (view M x)) (A t))
  · apply D.all
    let x := V.last C.up
    exact (x.mem (V.last C).up).iff ((x.mem (V.const _)).and ((vTapeDegrees (RV.view x)).mem da.up.up))
  · exact fun t E => ⟨fun h => M.ext _ _ fun x => (h x).trans (degreePullback_spec _ x).symm,
      by rintro rfl; exact degreePullback_spec _⟩

theorem degreePullback_sub (A : M.obj) : M.sub (DegreePullback M A) (IU882.C M) :=
  fun x h => ((degreePullback_spec A x).mp h).1

theorem degreePullback_empty (M : Model.{u}) : DegreePullback M M.empty = M.empty := by
  apply M.ext
  intro _x
  rw [degreePullback_spec]
  exact ⟨fun ⟨_,h⟩ => (M.empty_spec _ h).elim,fun h => (M.empty_spec _ h).elim⟩

theorem degreePullback_full (M : Model.{u}) : DegreePullback M (Arrays M M.omega) = IU882.C M := by
  apply M.ext
  intro x
  rw [degreePullback_spec]
  exact ⟨And.left,fun h => ⟨h,tapeDegrees_arrays _⟩⟩

theorem degreePullback_mono {A B : M.obj} (h : M.sub A B) : M.sub (DegreePullback M A) (DegreePullback M B) := by
  intro x p
  rw [degreePullback_spec] at p ⊢
  exact ⟨p.1,h _ p.2⟩

theorem degreePullback_diff (A B : M.obj) :
    DegreePullback M (ClopenDiff M A B) = ClopenDiff M (DegreePullback M A) (DegreePullback M B) := by
  apply M.ext
  intro _x
  simp only [degreePullback_spec,clopenDiff_spec]
  exact ⟨fun ⟨c,a,b⟩ => ⟨⟨c,a⟩,fun h => b h.2⟩,
    fun ⟨⟨c,a⟩,b⟩ => ⟨c,a,fun h => b ⟨c,h⟩⟩⟩

theorem degreePullback_union (A B : M.obj) :
    DegreePullback M (TapeUnion M A B) = TapeUnion M (DegreePullback M A) (DegreePullback M B) := by
  apply M.ext
  intro x
  simp only [degreePullback_spec,tapeUnion_spec]
  exact ⟨fun ⟨c,d⟩ => d.elim (fun a => .inl ⟨c,a⟩) (fun b => .inr ⟨c,b⟩),
    fun d => d.elim (fun ⟨c,a⟩ => ⟨c,.inl a⟩) (fun ⟨c,b⟩ => ⟨c,.inr b⟩)⟩

theorem degreePullback_comp (A : M.obj) :
    DegreePullback M (ClopenDiff M (Arrays M M.omega) A) = ClopenDiff M (IU882.C M) (DegreePullback M A) := by
  rw [degreePullback_diff,degreePullback_full]

theorem degreePullback_reflects_sub (ad : AD M) {A B : M.obj}
    (a : M.sub A (Arrays M M.omega)) (h : M.sub (DegreePullback M A) (DegreePullback M B)) :
    M.sub A B := by
  intro p hp
  obtain ⟨x,e⟩ := tapeDegrees_onto ad (a _ hp)
  have ha := (degreePullback_real A x).mpr (e.symm ▸ hp)
  exact e ▸ (degreePullback_real B x).mp (h _ ha)

def ProductPush (M : Model.{u}) (laws A : M.obj) :=
  OuterCandidate M (ProductClopen M laws) (DegreePullback M A)

theorem vProductPush (laws : M.obj) {A : Γ → M.obj} (da : V C A) :
    V C (fun t => ProductPush M laws (A t)) :=
  vOuterCandidate (V.const (ProductClopen M laws)) (vDegreePullback da)

def DegreePushGraph (M : Model.{u}) (laws : M.obj) :=
  InternalGraph M (M.power (Arrays M M.omega)) (ProductPush M laws)

theorem degreePushGraph_graph (laws : M.obj) :
    GraphOn M (M.power (Arrays M M.omega)) (DegreePushGraph M laws) (ProductPush M laws) :=
  internal_graph_spec (vProductPush laws (V.root M))

theorem degreePushGraph_maps (laws : M.obj) :
    Maps M (M.power (Arrays M M.omega)) (NumberCuts M) (DegreePushGraph M laws) :=
  maps_of_graph (degreePushGraph_graph _) (fun _ _ => outer_candidate_mem _ _)

theorem degreePushGraph_read (laws : M.obj) {A : M.obj} (h : M.sub A (Arrays M M.omega)) :
    read M (DegreePushGraph M laws) A = ProductPush M laws A :=
  at_read (degreePushGraph_graph laws) ((M.power_spec _ _).mpr h)

theorem productPush_mem (laws A : M.obj) : M.mem (ProductPush M laws A) (NumberCuts M) :=
  outer_candidate_mem _ _

theorem productPush_mono (laws : M.obj) {A B : M.obj} (h : M.sub A B) :
    M.sub (ProductPush M laws A) (ProductPush M laws B) :=
  outer_candidate_mono (degreePullback_mono h)

theorem productPush_zero {Borel laws : M.obj} (μ : CodedRowProbabilities M Borel laws) :
    ProductPush M laws M.empty = M.empty := by
  have w := numeric_product_content μ
  rw [ProductPush,degreePullback_empty,outer_agrees_clopen w (clopen_empty M),w.2.1]

theorem productPush_one {Borel laws : M.obj} (μ : CodedRowProbabilities M Borel laws) :
    ProductPush M laws (Arrays M M.omega) = CutOne M := by
  have w := numeric_product_content μ
  rw [ProductPush,degreePullback_full,outer_agrees_clopen w (clopen_full M),w.2.2.1]

end IU862.Native.Arithmetic
end
