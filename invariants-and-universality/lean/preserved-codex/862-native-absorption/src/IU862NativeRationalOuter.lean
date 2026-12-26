import IU862NativeRationalCutAlgebra

/-! The canonical physical outer-content candidate of the actual clopen
premeasure. It is normalized and agrees with the computed mass of every
model-open set. Countable subadditivity is a separate next obligation. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5300000
set_option maxRecDepth 6200

def ProductWeight (M : Model.{u}) (laws : M.obj) :=
  CylinderWeightGraph M (NumberCuts M) (CutOne M) (CutOperator M true) laws

def ProductClopen (M : Model.{u}) (laws : M.obj) :=
  ClopenLaw M (NumberCuts M) M.empty (CutOperator M false) (ProductWeight M laws)

def CodedRowProbabilities (M : Model.{u}) (Borel laws : M.obj) :=
  RowCylinderMeasures M Borel (NumberCuts M) (CutOne M) (CutOperator M false) laws

theorem numeric_product_weights {Borel laws : M.obj} (μ : CodedRowProbabilities M Borel laws) :
    ProjectiveCylinders M (NumberCuts M) (CutOne M) (CutOperator M false) (ProductWeight M laws) :=
  independent_projective_cylinders (numerical_product M) μ

theorem numeric_product_content {Borel laws : M.obj} (μ : CodedRowProbabilities M Borel laws) :
    ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) (ProductClopen M laws) :=
  projective_clopen_content (numerical_additive M) (numeric_product_weights μ)

def ClopenDiff (M : Model.{u}) (E F : M.obj) := collect M fun x => M.mem x E ∧ ¬ M.mem x F

theorem clopenDiff_spec (E F x : M.obj) : M.mem x (ClopenDiff M E F) ↔ M.mem x E ∧ ¬ M.mem x F :=
  collect_spec _ (sep _ ((V.root M).mem (V.const _)).neg) _

theorem clopenDiff_clopen {E F : M.obj} (e : InternallyClopen M E) (f : InternallyClopen M F) :
    InternallyClopen M (ClopenDiff M E F) := by
  obtain ⟨r,n,e⟩ := e
  obtain ⟨_,k,f⟩ := f
  refine ⟨fun x hx => r _ ((clopenDiff_spec _ _ _).mp hx).1,plus n k,?_⟩
  intro x y l
  rw [clopenDiff_spec,clopenDiff_spec,tapeLocal_mono e (leP n k) x y l,
    tapeLocal_mono f (leQ n k) x y l]

theorem numeric_content_mono {v E F : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (e : InternallyClopen M E) (f : InternallyClopen M F) (d : M.sub E F) :
    M.sub (read M v E) (read M v F) := by
  have c := clopenDiff_clopen f e
  have part : Partition2 M F E (ClopenDiff M F E) := by
    constructor
    · intro x
      rw [clopenDiff_spec]
      exact ⟨fun hx => by
        by_cases h : M.mem x E
        · exact .inl h
        · exact .inr ⟨hx,h⟩,
        fun h => h.elim (d _) And.left⟩
    · rintro x ⟨xp,xe⟩
      exact ((clopenDiff_spec _ _ _).mp xe).2 xp
  have eV := w.1.2 _ ((clopenSpace_spec _).mpr e)
  have cV := w.1.2 _ ((clopenSpace_spec _).mpr c)
  rw [w.2.2.2 F E _ part e c,cutOperator_read false eV cV]
  exact cut_add_increasing eV cV

theorem numeric_open_mem {v E : M.obj}
    (vmap : Maps M (ClopenSpace M) (NumberCuts M) v) :
    M.mem (CanonicalOpenMass M v E) (NumberCuts M) := by
  apply lowerCut_union
  intro k
  rw [values_read]
  exact vmap.2 _ ((clopenSpace_spec _).mpr (openTileBank_clopen E k))

theorem open_content_has (v E x : M.obj) :
    M.mem x (CanonicalOpenMass M v E) ↔ ∃ n : N M, M.mem x (read M v (OpenTile M E n)) := by
  simp only [CanonicalOpenMass,unionValues_spec,values_read,openTileBank_read]

theorem openTile_mono {E F : M.obj} (l : M.sub E F) (n : N M) :
    M.sub (OpenTile M E n) (OpenTile M F n) := by
  intro x h
  rw [openTile_spec] at h ⊢
  exact ⟨h.1,fun a c => l _ (h.2 a c)⟩

theorem numeric_open_mono {v E F : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (l : M.sub E F) : M.sub (CanonicalOpenMass M v E) (CanonicalOpenMass M v F) := by
  intro q h
  rw [open_content_has] at h ⊢
  obtain ⟨n,d⟩ := h
  exact ⟨n,numeric_content_mono w (openTile_clopen E n) (openTile_clopen F n) (openTile_mono l n) _ d⟩

theorem openTile_exact {E : M.obj} {n : N M} (sub : M.sub E (C M)) (loc : TapeLocal M E n) :
    OpenTile M E n = E := by
  apply M.ext
  intro x
  constructor
  · exact openTile_sub E n x
  · intro e
    have hx := sub _ e
    obtain ⟨r,rfl⟩ := (C_spec _).mp hx
    apply (openTile_spec _ _ _).mpr
    exact ⟨hx,by rw [view_eq]; exact fun y l => (loc _ _ l).mp e⟩

theorem numeric_open_clopen {v E : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (e : InternallyClopen M E) :
    CanonicalOpenMass M v E = read M v E := by
  apply M.ext
  intro q
  rw [open_content_has]
  constructor
  · rintro ⟨n,h⟩
    exact numeric_content_mono w (openTile_clopen E n) e (openTile_sub E n) _ h
  · intro h
    obtain ⟨n,hn⟩ := e.2
    exact ⟨n,by rwa [openTile_exact e.1 hn]⟩

def ModelOpen (M : Model.{u}) (E : M.obj) :=
  M.sub E (C M) ∧ TapeOpen M (fun x => M.mem x.v E)

def OpenAbove (M : Model.{u}) (E U : M.obj) := ModelOpen M U ∧ M.sub E U

theorem dModelOpen {E : Γ → M.obj} (dE : V A E) : D A (fun t => ModelOpen M (E t)) := by
  apply D.and (dSub dE (V.const _))
  apply IU821FO.allR
  let x := RV.view (V.last A)
  apply D.imp (x.v.mem dE.up)
  apply D.exN
  let n := Num.norm (V.last A.up)
  exact dInsideCylinder dE.up.up n x.up

theorem dOpenContentHas {v U x : Γ → M.obj} (dv : V A v) (dU : V A U) (dx : V A x) :
    D A (fun t => M.mem (x t) (CanonicalOpenMass M (v t) (U t))) := by
  apply D.congr (p:=fun t => ∃ n : N M, M.mem (x t) (read M (v t) (OpenTile M (U t) n)))
  · apply D.exN
    let n := Num.norm (V.last A)
    exact dx.up.mem (dv.up.rd (vOpenTile dU.up n))
  · exact fun t => (open_content_has _ _ _).symm

def OuterTest (M : Model.{u}) (v E x : M.obj) :=
  ∃ r, M.mem r (PositiveQ M) ∧ BeforeCut M (FractionOrder M) x r ∧
    ∀ U, OpenAbove M E U → M.mem r (CanonicalOpenMass M v U)

def OuterCandidate (M : Model.{u}) (v E : M.obj) :=
  collect M fun x => M.mem x (PositiveQ M) ∧ OuterTest M v E x

theorem dOuterTest {v E x : Γ → M.obj} (dv : V A v) (dE : V A E) (dx : V A x) :
    D A (fun t => OuterTest M (v t) (E t) (x t)) := by
  apply D.ex
  let r := V.last A
  apply D.and (r.mem (V.const _))
  apply D.and (dBeforeCut (V.const _) dx.up r)
  apply D.all
  let U := V.last A.up
  exact ((dModelOpen U).and (dSub dE.up.up U)).imp (dOpenContentHas dv.up.up U r.up)

theorem outer_spec (v E x : M.obj) : M.mem x (OuterCandidate M v E) ↔
    M.mem x (PositiveQ M) ∧ OuterTest M v E x :=
  collect_spec _ (sep _ (dOuterTest (V.const v) (V.const E) (V.root M))) _

theorem vOuterCandidate {v E : Γ → M.obj} (dv : V A v) (dE : V A E) :
    V A (fun t => OuterCandidate M (v t) (E t)) := by
  apply V.spec (r:=fun t B => ∀ x, M.mem x B ↔ M.mem x (PositiveQ M) ∧ OuterTest M (v t) (E t) x)
  · apply D.all
    let x := V.last A.up
    exact (x.mem (V.last A).up).iff ((x.mem (V.const _)).and (dOuterTest dv.up.up dE.up.up x))
  · exact fun t B => ⟨fun h => M.ext _ _ fun x => (h x).trans (outer_spec _ _ x).symm,
      by rintro rfl; exact outer_spec _ _⟩

theorem outer_candidate_mem (v E : M.obj) : M.mem (OuterCandidate M v E) (NumberCuts M) := by
  apply (numerical_cut_spec _).mpr
  let d := fractionOrder_dense M
  refine ⟨fun _ h => ((outer_spec _ _ _).mp h).1,?_,?_⟩
  · intro a b qa mb ab
    obtain ⟨qb,r,qr,br,all⟩ := (outer_spec _ _ _).mp mb
    exact (outer_spec _ _ _).mpr ⟨qa,r,qr,d.trans_rel _ _ _ qa qb qr ab br,all⟩
  · intro a ea
    obtain ⟨qa,r,qr,ar,all⟩ := (outer_spec _ _ _).mp ea
    obtain ⟨b,qb,ab,br⟩ := d.dense_rel _ _ qa qr ar
    exact ⟨b,(outer_spec _ _ _).mpr ⟨qb,r,qr,br,all⟩,ab⟩

theorem outer_directed_lower {v E U : M.obj} (vm : Maps M (ClopenSpace M) (NumberCuts M) v)
    (cover : OpenAbove M E U) : M.sub (OuterCandidate M v E) (CanonicalOpenMass M v U) := by
  intro a h
  obtain ⟨qa,r,_,ar,all⟩ := (outer_spec _ _ _).mp h
  exact ((numerical_cut_spec _).mp (numeric_open_mem vm)).2.1 _ _ qa (all U cover) ar

theorem outer_directed_greatest {v E L : M.obj} (lc : M.mem L (NumberCuts M))
    (b : ∀ U, OpenAbove M E U → M.sub L (CanonicalOpenMass M v U)) :
    M.sub L (OuterCandidate M v E) := by
  have c := (numerical_cut_spec _).mp lc
  intro x h
  obtain ⟨r,hr,lt⟩ := c.2.2 _ h
  exact (outer_spec _ _ _).mpr ⟨c.1 x h,r,c.1 r hr,lt,fun U e => b U e _ hr⟩

theorem outer_candidate_mono {v E F : M.obj} (h : M.sub E F) :
    M.sub (OuterCandidate M v E) (OuterCandidate M v F) := by
  intro x p
  obtain ⟨q,r,qr,lr,all⟩ := (outer_spec _ _ _).mp p
  exact (outer_spec _ _ _).mpr ⟨q,r,qr,lr,fun U c => all U ⟨c.1,fun a x => c.2 _ (h _ x)⟩⟩

theorem outer_agrees_open {v E : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (e : ModelOpen M E) :
    OuterCandidate M v E = CanonicalOpenMass M v E := by
  apply M.ext
  intro x
  exact ⟨outer_directed_lower w.1 ⟨e,fun _ v => v⟩ x,
    outer_directed_greatest (numeric_open_mem w.1) (fun _ h => numeric_open_mono w h.2) x⟩

theorem outer_agrees_clopen {v E : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (e : InternallyClopen M E) : OuterCandidate M v E = read M v E :=
  (outer_agrees_open w ⟨e.1,tapeLocal_open e.2.choose_spec⟩).trans (numeric_open_clopen w e)

def OuterLaw (M : Model.{u}) (v : M.obj) :=
  InternalGraph M (M.power (C M)) (OuterCandidate M v)

theorem outerLaw_graph (v : M.obj) : GraphOn M (M.power (C M)) (OuterLaw M v) (OuterCandidate M v) :=
  internal_graph_spec (vOuterCandidate (V.const v) (V.root M))

theorem outerLaw_maps (v : M.obj) : Maps M (M.power (C M)) (NumberCuts M) (OuterLaw M v) :=
  maps_of_graph (outerLaw_graph _) (fun E _ => outer_candidate_mem v E)

theorem numerical_outer_extends {v E : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (e : InternallyClopen M E) : read M (OuterLaw M v) E = read M v E := by
  rw [at_read (outerLaw_graph v) ((M.power_spec _ _).mpr e.1),outer_agrees_clopen w e]

end IU862.Native.Arithmetic
end
