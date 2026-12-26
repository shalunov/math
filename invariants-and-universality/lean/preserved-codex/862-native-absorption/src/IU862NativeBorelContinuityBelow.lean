import IU862NativeRationalBorelProduct

/-! Continuity from below of the actual countably additive Borel product.
The disjointization, finite prefix cuts and limit all use internal omega. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6300000
set_option maxRecDepth 6600

theorem carath_diff {v A B : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (a : Caratheodory M (OuterLaw M v) A) (b : Caratheodory M (OuterLaw M v) B) :
    Caratheodory M (OuterLaw M v) (ClopenDiff M A B) := by
  have p := carath_complement (carath_union w (carath_complement a) b)
  have e : ClopenDiff M (IU882.C M)
      (TapeUnion M (ClopenDiff M (IU882.C M) A) B) = ClopenDiff M A B := by
    apply M.ext
    intro x
    simp only [clopenDiff_spec,tapeUnion_spec]
    exact ⟨fun ⟨cx,n⟩ => ⟨Classical.byContradiction (fun no => n (.inl ⟨cx,no⟩)),fun b => n (.inr b)⟩,
      fun ⟨h,k⟩ => ⟨a.1 x h,fun t => t.elim (fun ⟨_,d⟩ => d h) k⟩⟩
  rwa [e] at p

theorem carath_disjointized {v G : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (g : ∀ i : N M, Caratheodory M (OuterLaw M v) (read M G i.v)) (n : N M) :
    Caratheodory M (OuterLaw M v) (read M (Disjointize M G) n.v) := by
  rw [disjointize_read]
  exact carath_diff w (g n) (carath_prefix_union w g n)

theorem disjointize_maps {G : M.obj} (g : ∀ i : N M, M.sub (read M G i.v) (IU882.C M)) :
    Maps M M.omega (M.power (IU882.C M)) (Disjointize M G) := by
  apply maps_of_graph (disjointize_graph G)
  intro x h
  let i : N M := ⟨x,h⟩
  exact (M.power_spec _ _).mpr (tapeDiff_sub (g i))

theorem prefixUnion_sub (G : M.obj) (n : N M) : M.sub (PrefixUnion M G n) (IU882.C M) :=
  fun _ h => ((prefixUnion_spec _ _ _).mp h).1

theorem prefixUnion_measure_sum {v G : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v)
    (g : ∀ i : N M, Caratheodory M (OuterLaw M v) (read M G i.v)) (d : DisjointRoster M G)
    (n : N M) :
    OuterCandidate M v (PrefixUnion M G n) = SumTo M (OuterMassBank M v G) n := by
  let P := PrefixUnion M G n
  have h := finite_outer_partition w (prefixUnion_sub G n) g d n
  have pe : ClopenDiff M P P = M.empty := by
    apply M.ext
    intro x
    rw [clopenDiff_spec]
    exact ⟨fun ⟨a,b⟩ => (b a).elim,fun h => (M.empty_spec _ h).elim⟩
  have z : OuterCandidate M v M.empty = M.empty := (outer_agrees_clopen w (clopen_empty M)).trans w.2.1
  change OuterCandidate M v P =
    CutAdd M (SumTo M (OuterMassBank M v (MeetRoster M P G)) n) (OuterCandidate M v (ClopenDiff M P P)) at h
  rw [pe,z,cut_add_zero (sumTo_mem (outerMassBank_maps _ _) n)] at h
  rw [h]
  apply fold_congr (cut_additive_fold M) (outerMassBank_maps _ _) (outerMassBank_maps _ _)
  intro i lt
  rw [outerMassBank_read,outerMassBank_read,meetRoster_read]
  have eq : TapeMeet M P (read M G i.v) = read M G i.v := by
    apply M.ext
    intro x
    rw [tapeMeet_spec]
    exact ⟨And.right,fun a => ⟨(prefixUnion_spec _ _ _).mpr ⟨(g i).1 _ a,i,lt,a⟩,a⟩⟩
  rw [eq]

theorem numeric_borel_continuity_below (ad : AD M) {v : M.obj}
    (w : ClopenContent M (NumberCuts M) M.empty (CutOne M) (CutOperator M false) v) :
    MeasureBelow M (ActualBorel M) (NumberCuts M) (ActualMeasure M v) := by
  intro G A g a inc cov
  let D := Disjointize M G
  have gC (i : N M) : Caratheodory M (OuterLaw M v) (read M G i.v) :=
    every_borel_caratheodory ad w (g.2 _ i.ok)
  have dC (i : N M) : Caratheodory M (OuterLaw M v) (read M D i.v) := carath_disjointized w gC i
  have dM := disjointize_maps (fun i => (gC i).1)
  have dd := disjointize_disjoint (fun i => (gC i).1)
  have union : RosterUnion M D = A := by
    change RosterUnion M (Disjointize M G) = A
    rw [disjointize_union G]
    exact M.ext _ _ fun x => (rosterUnion_spec _ x).trans
      ⟨fun h => (cov x).mpr h.2,fun h => ⟨((actualBorel_spec _).mp a).1 _ h,(cov x).mp h⟩⟩
  have law := outer_additive_on_disjoint_roster ad w dM dC dd
  rw [union] at law
  rw [actualMeasure_values g,actualMeasure_read v a]
  have cuts := outer_candidate_mem v A
  refine ⟨cuts,?_ ,?_⟩
  · intro i
    rw [outerMassBank_read]
    exact outer_candidate_mono (fun y h => (cov _).mpr ⟨i,h⟩)
  · intro B _ upp x hx
    rw [law,countableCutSum_has] at hx
    obtain ⟨n,hn⟩ := hx
    have less : M.sub (PrefixUnion M D n) (read M G n.v) := by
      intro y u
      obtain ⟨_,i,l,h⟩ := (prefixUnion_spec _ _ _).mp u
      change M.mem y (read M (Disjointize M G) i.v) at h
      rw [disjointize_read] at h
      exact inc i n (.inr l) _ ((clopenDiff_spec _ _ _).mp h).1
    rw [← prefixUnion_measure_sum w dC dd n] at hn
    apply upp n x
    rw [outerMassBank_read]
    exact outer_candidate_mono less x hn

theorem numeric_product_continuity_below (ad : AD M) {Borel laws : M.obj}
    (μ : CodedRowProbabilities M Borel laws) :
    MeasureBelow M (ActualBorel M) (NumberCuts M) (ActualMeasure M (ProductClopen M laws)) :=
  numeric_borel_continuity_below ad (numeric_product_content μ)

end IU862.Native.Arithmetic
end
