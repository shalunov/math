import IU862NativeBorelContinuityBelow

/-! The countably additive law's decreasing-limit receiver. The only
remaining scalar input is exact cancellation of a bounded common cut. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 7000

def BoundedCutCancel (M : Model.{u}) :=
  ∀ L R T, M.mem L (NumberCuts M) → M.mem R (NumberCuts M) → M.mem T (NumberCuts M) →
    M.sub L (CutOne M) → M.sub R (CutOne M) → M.sub T (CutOne M) →
    M.sub (CutAdd M L T) (CutAdd M R T) → M.sub L R

theorem cut_add_union_upper {G L R : M.obj}
    (g : Maps M M.omega (NumberCuts M) G) (l : M.mem L (NumberCuts M))
    (h : ∀ i : N M, M.sub (CutAdd M L (read M G i.v)) R) :
    M.sub (CutAdd M L (UnionValues M G)) R := by
  let U := UnionValues M G
  have u := lowerCut_union (fun i => g.2 _ i.ok)
  intro z hz
  have qz := qCode_read (((numerical_cut_spec _).mp (cutAdd_mem l u)).1 _ hz)
  let q := qRead M z
  have zz : cutHas (CutAdd M L U) q := by rwa [cutHas,qz]
  rcases (cutAdd_has l u q).mp zz with left|right|⟨a,b,ha,hb,e⟩
  · exact h 0 _ (by
      have z := (cutAdd_has l (g.2 _ (0 : N M).ok) q).mpr (.inl left)
      rwa [cutHas,qz] at z)
  · obtain ⟨i,hi⟩ := (unionValues_spec _ _).mp right
    exact h i _ (by
      have z := (cutAdd_has l (g.2 _ i.ok) q).mpr (.inr (.inl hi))
      rwa [cutHas,qz] at z)
  · obtain ⟨i,hi⟩ := (unionValues_spec _ _).mp hb
    exact h i _ (by
      have z := (cutAdd_has l (g.2 _ i.ok) q).mpr (.inr (.inr ⟨a,b,ha,hi,e⟩))
      rwa [cutHas,qz] at z)

def ComplementRoster (M : Model.{u}) (G : M.obj) :=
  InternalGraph M M.omega (fun n => ClopenDiff M (IU882.C M) (read M G n))

theorem complementRoster_graph (G : M.obj) :
    GraphOn M M.omega (ComplementRoster M G) (fun n => ClopenDiff M (IU882.C M) (read M G n)) :=
  internal_graph_spec (vClopenDiff (V.const _) ((V.const G).rd (V.root M)))

theorem complementRoster_read (G : M.obj) (n : N M) :
    read M (ComplementRoster M G) n.v = ClopenDiff M (IU882.C M) (read M G n.v) :=
  at_read (complementRoster_graph G) n.ok

theorem complementRoster_maps {G : M.obj} (g : Maps M M.omega (ActualBorel M) G) :
    Maps M M.omega (ActualBorel M) (ComplementRoster M G) :=
  maps_of_graph (complementRoster_graph _) (fun _ hi => (actualBorel_sigma M).2.2.1 _ (g.2 _ hi))

theorem complementRoster_increases {G : M.obj} (d : Decreasing M G) :
    Increasing M (ComplementRoster M G) := by
  intro i j h x e
  simp only [complementRoster_read,clopenDiff_spec] at e ⊢
  exact ⟨e.1,fun l => e.2 (d i j h _ l)⟩

theorem complementRoster_union {G E : M.obj}
    (h : ∀ x, M.mem x E ↔ ∀ i : N M, M.mem x (read M G i.v)) (x : M.obj) :
    M.mem x (ClopenDiff M (IU882.C M) E) ↔ ∃ i : N M, M.mem x (read M (ComplementRoster M G) i.v) := by
  simp only [complementRoster_read,clopenDiff_spec,h]
  exact ⟨fun ⟨a,b⟩ => let ⟨i,hi⟩ := not_forall.mp b; ⟨i,a,hi⟩,fun ⟨i,c,b⟩ => ⟨c,fun h => b (h i)⟩⟩

theorem outer_complement_sum {v E : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (e : Caratheodory M (OuterLaw M v) E) :
    CutAdd M (OuterCandidate M v E) (OuterCandidate M v (ClopenDiff M (IU882.C M) E)) = CutOne M := by
  have h := outer_split_eq w e (fun _ a => a)
  have me : TapeMeet M (IU882.C M) E = E := M.ext _ _ fun x =>
    (tapeMeet_spec _ _ _).trans ⟨And.right,fun u => ⟨e.1 _ u,u⟩⟩
  rw [me,outer_agrees_clopen w (clopen_full M),w.2.2.1] at h
  exact h.symm

theorem complement_measure_sum {v E : M.obj} (ad : AD M)
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (e : M.mem E (ActualBorel M)) :
    CutAdd M (read M (ActualMeasure M v) E)
      (read M (ActualMeasure M v) (ClopenDiff M (IU882.C M) E)) = CutOne M := by
  rw [actualMeasure_read v e,actualMeasure_read v ((actualBorel_sigma M).2.2.1 _ e)]
  exact outer_complement_sum w (every_borel_caratheodory ad w e)

theorem numeric_borel_continuity_above (ad : AD M) {v : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (cancel : BoundedCutCancel M) :
    MeasureAbove M (ActualBorel M) (NumberCuts M) (ActualMeasure M v) := by
  intro G E g e dec eq
  let μ := ActualMeasure M v
  let H := ComplementRoster M G
  let B := ClopenDiff M (IU882.C M) E
  let J := Values M μ H
  have hm : Maps M M.omega (ActualBorel M) H := complementRoster_maps g
  have b : M.mem B (ActualBorel M) := (actualBorel_sigma M).2.2.1 _ e
  have sup : CutSup M (NumberCuts M) J (read M μ B) :=
    numeric_borel_continuity_below ad w H B hm b (complementRoster_increases dec) (complementRoster_union eq)
  have jm : Maps M M.omega (NumberCuts M) J := by
    have t := internal_graph_spec (I:=M.omega) ((V.const μ).rd ((V.const H).rd (V.root M)))
    exact maps_of_graph t (fun i hi => (actualMeasure_maps v).2 _ (hm.2 _ hi))
  have un : UnionValues M J = read M μ B :=
    cutSup_unique (bounded_cuts_supremum (fun i => jm.2 _ i.ok)) sup
  have subE : M.sub E (IU882.C M) := ((actualBorel_spec _).mp e).1
  have B1 : M.sub (read M μ B) (CutOne M) := by
    rw [actualMeasure_read v b]
    exact outer_candidate_bounded w (tapeDiff_sub (fun _ h => h))
  have E1 : M.sub (read M μ E) (CutOne M) := by
    rw [actualMeasure_read v e]
    exact outer_candidate_bounded w subE
  have en := (actualMeasure_maps v).2 _ e
  have bn := (actualMeasure_maps v).2 _ b
  refine ⟨en,?_,?_⟩
  · intro i
    have gi := g.2 _ i.ok
    rw [values_read,actualMeasure_read v gi,actualMeasure_read v e]
    exact outer_candidate_mono (fun x hx => (eq x).mp hx i)
  · intro L ln lo
    have L1 : M.sub L (CutOne M) := by
      intro x h
      have g0 := g.2 _ (0 : N M).ok
      have z := lo 0 x h
      rw [values_read,actualMeasure_read v g0] at z
      exact outer_candidate_bounded w ((actualBorel_spec _).mp g0).1 _ z
    apply cancel L _ _ ln en bn L1 E1 B1
    change M.sub (CutAdd M L (read M μ B)) (CutAdd M (read M μ E) (read M μ B))
    rw [complement_measure_sum ad w e,← un]
    apply cut_add_union_upper jm ln
    intro i
    have ti := lo i
    rw [values_read] at ti
    have mi := (actualMeasure_maps v).2 _ (g.2 _ i.ok)
    have hi := jm.2 _ i.ok
    have t := cut_add_mono ln hi mi hi ti (fun _ h => h)
    change M.sub (CutAdd M L (read M J i.v)) (CutOne M)
    have same : CutAdd M (read M μ (read M G i.v)) (read M J i.v) = CutOne M := by
      change CutAdd M (read M μ (read M G i.v)) (read M (Values M μ H) i.v) = CutOne M
      rw [values_read]
      change CutAdd M (read M μ (read M G i.v)) (read M μ (read M (ComplementRoster M G) i.v)) = _
      rw [complementRoster_read]
      exact complement_measure_sum ad w (g.2 _ i.ok)
    rwa [same] at t

theorem numeric_product_continuity_above (ad : AD M) {Borel laws : M.obj}
    (μ : CodedRowProbabilities M Borel laws) (cancel : BoundedCutCancel M) :
    MeasureAbove M (ActualBorel M) (NumberCuts M) (ActualMeasure M (ProductClopen M laws)) :=
  numeric_borel_continuity_above ad (numeric_product_content μ) cancel

end IU862.Native.Arithmetic
end
