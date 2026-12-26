import IU862NativeRationalCaratheodoryCountable

/-! Actual internal Borel sigma algebra and countably additive probability
extending the independently weighted cylinders on the same model. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 6900

variable {Γ : Type u} {C : Ctx M Γ}

theorem vRosterUnion {G : Γ → M.obj} (dG : V C G) :
    V C (fun t => RosterUnion M (G t)) := by
  apply V.spec (r:=fun t A => ∀ x, M.mem x A ↔ M.mem x (IU882.C M) ∧ ∃ i : N M, M.mem x (read M (G t) i.v))
  · apply D.all
    let x := V.last C.up
    apply D.iff (x.mem (V.last C).up)
    apply D.and (x.mem (V.const _))
    apply D.exN
    exact x.up.mem (dG.up.up.up.rd (Num.norm (V.last C.up.up)).v)
  · exact fun t A => ⟨fun h => M.ext _ _ fun x => (h x).trans (rosterUnion_spec _ x).symm,
      by rintro rfl; exact rosterUnion_spec _⟩

def ModelSigma (M : Model.{u}) (S : M.obj) :=
  M.sub S (M.power (IU882.C M)) ∧ M.mem (IU882.C M) S ∧
  (∀ A, M.mem A S → M.mem (ClopenDiff M (IU882.C M) A) S) ∧
  ∀ G, Maps M M.omega S G → M.mem (RosterUnion M G) S

def OpenSigma (M : Model.{u}) (S : M.obj) :=
  ModelSigma M S ∧ ∀ E, ModelOpen M E → M.mem E S

theorem dModelSigma {S : Γ → M.obj} (ds : V C S) : D C (fun t => ModelSigma M (S t)) := by
  apply D.and (dSub ds (V.const _))
  apply D.and ((V.const _).mem ds)
  apply D.and
  · apply D.all
    let a := V.last C
    exact (a.mem ds.up).imp ((vClopenDiff (V.const _) a).mem ds.up)
  · apply D.all
    let g := V.last C
    exact (dMapsVar (V.const M.omega) ds.up g).imp ((vRosterUnion g).mem ds.up)

theorem dOpenSigma {S : Γ → M.obj} (ds : V C S) : D C (fun t => OpenSigma M (S t)) := by
  apply D.and (dModelSigma ds)
  apply D.all
  let e := V.last C
  exact (dModelOpen e).imp (e.mem ds.up)

def InBorel (M : Model.{u}) (A : M.obj) :=
  M.sub A (IU882.C M) ∧ ∀ S, OpenSigma M S → M.mem A S

theorem dInBorel {A : Γ → M.obj} (da : V C A) : D C (fun t => InBorel M (A t)) := by
  apply D.and (dSub da (V.const _))
  apply D.all
  let s := V.last C
  exact (dOpenSigma s).imp (da.up.mem s)

def ActualBorel (M : Model.{u}) := collect M (InBorel M)

theorem actualBorel_spec (E : M.obj) : M.mem E (ActualBorel M) ↔ InBorel M E := by
  apply collect_spec
  obtain ⟨B,h⟩ := sep (M.power (IU882.C M)) (dInBorel (V.root M))
  exact ⟨B,fun x => (h x).trans ⟨And.right,fun d => ⟨(M.power_spec _ _).mpr d.1,d⟩⟩⟩

theorem actualBorel_open {E : M.obj} (e : ModelOpen M E) : M.mem E (ActualBorel M) :=
  (actualBorel_spec E).mpr ⟨e.1,fun _ s => s.2 E e⟩

theorem actualBorel_sigma (M : Model.{u}) : ModelSigma M (ActualBorel M) := by
  refine ⟨fun A a => (M.power_spec _ _).mpr ((actualBorel_spec A).mp a).1,?_ ,?_,?_⟩
  · exact (actualBorel_spec _).mpr ⟨fun _ h => h,fun _ e => e.1.2.1⟩
  · intro A a
    have h := (actualBorel_spec A).mp a
    exact (actualBorel_spec _).mpr ⟨tapeDiff_sub (fun _ h => h),fun S s => s.1.2.2.1 A (h.2 S s)⟩
  · intro G g
    refine (actualBorel_spec _).mpr ⟨fun x e => ((rosterUnion_spec _ _).mp e).1,?_⟩
    intro S s
    exact s.1.2.2.2 G ⟨g.1,fun i hi => ((actualBorel_spec _).mp (g.2 i hi)).2 S s⟩

def CarathSpace (M : Model.{u}) (o : M.obj) := collect M (Caratheodory M o)

theorem carathSpace_spec (o A : M.obj) :
    M.mem A (CarathSpace M o) ↔ Caratheodory M o A := by
  apply collect_spec
  obtain ⟨B,h⟩ := sep (M.power (IU882.C M)) (dCaratheodory (V.const o) (V.root M))
  exact ⟨B,fun x => (h x).trans ⟨And.right,fun d => ⟨(M.power_spec _ _).mpr d.1,d⟩⟩⟩

theorem carath_actual_sigma (ad : AD M) {v : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v) :
    OpenSigma M (CarathSpace M (OuterLaw M v)) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x h
    exact (M.power_spec _ _).mpr ((carathSpace_spec _ _).mp h).1
  · exact (carathSpace_spec _ _).mpr (clopen_caratheodory w (clopen_full M))
  · intro A a
    exact (carathSpace_spec _ _).mpr (carath_complement ((carathSpace_spec _ _).mp a))
  · intro G g
    exact (carathSpace_spec _ _).mpr (carath_roster_union ad w (fun i =>
      (carathSpace_spec _ _).mp (g.2 _ i.ok)))
  · intro E e
    have union : RosterUnion M (OpenTileBank M E) = E := by
      apply M.ext
      intro x
      simp only [rosterUnion_spec,openTileBank_read]
      exact ⟨fun ⟨_,h⟩ => (openTile_union e.1 e.2 x).mpr h,
        fun h => ⟨e.1 _ h,(openTile_union e.1 e.2 x).mp h⟩⟩
    rw [← union]
    exact (carathSpace_spec _ _).mpr (carath_roster_union ad w
      (fun i => clopen_caratheodory w (openTileBank_clopen E i)))

theorem every_borel_caratheodory (ad : AD M) {v E : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (h : M.mem E (ActualBorel M)) : Caratheodory M (OuterLaw M v) E :=
  (carathSpace_spec _ _).mp (((actualBorel_spec E).mp h).2 _ (carath_actual_sigma ad w))

def ActualMeasure (M : Model.{u}) (v : M.obj) :=
  InternalGraph M (ActualBorel M) (OuterCandidate M v)

theorem actualMeasure_graph (v : M.obj) :
    GraphOn M (ActualBorel M) (ActualMeasure M v) (OuterCandidate M v) :=
  internal_graph_spec (vOuterCandidate (V.const v) (V.root M))

theorem actualMeasure_maps (v : M.obj) :
    Maps M (ActualBorel M) (NumberCuts M) (ActualMeasure M v) :=
  maps_of_graph (actualMeasure_graph _) (fun A _ => outer_candidate_mem v A)

theorem actualMeasure_read (v : M.obj) {A : M.obj} (h : M.mem A (ActualBorel M)) :
    read M (ActualMeasure M v) A = OuterCandidate M v A :=
  at_read (actualMeasure_graph v) h

theorem actualMeasure_values {v G : M.obj} (g : Maps M M.omega (ActualBorel M) G) :
    Values M (ActualMeasure M v) G = OuterMassBank M v G := by
  apply graphOn_eq (internal_graph_spec ((V.const (ActualMeasure M v)).rd ((V.const G).rd (V.root M))))
    (outerMassBank_graph v G)
  intro i hi
  rw [actualMeasure_read _ (g.2 i hi)]

def BorelProbability (M : Model.{u}) (μ : M.obj) :=
  Maps M (ActualBorel M) (NumberCuts M) μ ∧ read M μ M.empty = M.empty ∧
  read M μ (IU882.C M) = CutOne M ∧
  ∀ G, Maps M M.omega (ActualBorel M) G → DisjointRoster M G →
    read M μ (RosterUnion M G) = CountableCutSum M (Values M μ G)

theorem actual_borel_probability (ad : AD M) {v : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v) :
    BorelProbability M (ActualMeasure M v) := by
  refine ⟨actualMeasure_maps v,?_,?_,?_⟩
  · rw [actualMeasure_read v (actualBorel_open
      ⟨(clopen_empty M).1,tapeLocal_open (clopen_empty M).2.choose_spec⟩),outer_agrees_clopen w (clopen_empty M),w.2.1]
  · rw [actualMeasure_read v (actualBorel_sigma M).2.1,outer_agrees_clopen w (clopen_full M),w.2.2.1]
  · intro G g d
    rw [actualMeasure_read v ((actualBorel_sigma M).2.2.2 G g),actualMeasure_values g]
    exact outer_additive_on_disjoint_roster ad w
      ⟨g.1,fun i hi => (M.power_spec _ _).mpr ((actualBorel_spec _).mp (g.2 i hi)).1⟩
      (fun i => every_borel_caratheodory ad w (g.2 _ i.ok)) d

theorem actual_borel_probability_clopen {v E : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v) (e : InternallyClopen M E) :
    read M (ActualMeasure M v) E = read M v E := by
  rw [actualMeasure_read v (actualBorel_open ⟨e.1,tapeLocal_open e.2.choose_spec⟩),outer_agrees_clopen w e]

theorem actual_borel_product_probability (ad : AD M) {Borel laws : M.obj}
    (μ : CodedRowProbabilities M Borel laws) :
    BorelProbability M (ActualMeasure M (ProductClopen M laws)) ∧
    ∀ n : N M, ∀ x : Real M, read M (ActualMeasure M (ProductClopen M laws)) (TapeCylinder M n x) =
      PrefixWeight M (NumberCuts M) (CutOne M) (CutOperator M true) laws n x := by
  have w := numeric_product_content μ
  have p := numeric_product_weights μ
  refine ⟨actual_borel_probability ad w,?_⟩
  intro n x
  have c := tapeCylinder_clopen n x
  rw [actual_borel_probability_clopen w c,ProductClopen,
    at_read (clopenLaw_graph _ _ _ _) ((clopenSpace_spec _).mpr c),
    clopen_mass_cylinder (numerical_additive M) p,ProductWeight,cylinderWeight_read]

end IU862.Native.Arithmetic
end
