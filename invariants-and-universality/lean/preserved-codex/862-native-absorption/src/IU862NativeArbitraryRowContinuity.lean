import IU862NativeBorelFinite

/-! Continuity of the arbitrary given row probabilities themselves.
The compact-section threshold argument can therefore use the
original row measure, without assuming equality with an extension
from its clopen values. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6600000
set_option maxRecDepth 6800

theorem prefixUnion_borel {G : M.obj} (g : Maps M M.omega (ActualBorel M) G) (n : N M) :
    M.mem (PrefixUnion M G n) (ActualBorel M) := by
  apply D.ind (r:=fun j => M.mem (PrefixUnion M G j) (ActualBorel M)) _ _ _ n
  · exact (vPrefixUnion (V.const G) (Num.norm (V.root M))).mem (V.const _)
  · rw [prefixUnion_zero]; exact borel_empty M
  · intro j ih
    have e : PrefixUnion M G (S j) = TapeUnion M (PrefixUnion M G j) (read M G j.v) :=
      M.ext _ _ (fun x => (prefixUnion_succ G j ((actualBorel_spec _).mp (g.2 _ j.ok)).1 x).trans
        (tapeUnion_spec _ _ x).symm)
    rw [e]; exact borel_union_two ih (g.2 _ j.ok)

theorem disjointize_borel {G : M.obj} (g : Maps M M.omega (ActualBorel M) G) :
    Maps M M.omega (ActualBorel M) (Disjointize M G) := by
  have graph := disjointize_graph G
  apply maps_of_graph graph
  intro i hi
  let n : N M := ⟨i,hi⟩
  have e : asN M i = n := by change asN M n.v = n; exact asN_v n
  rw [e]
  exact borel_diff_two (g.2 _ n.ok) (prefixUnion_borel g n)

theorem probability_values_maps {μ G : M.obj} (m : BorelProbability M μ)
    (g : Maps M M.omega (ActualBorel M) G) : Maps M M.omega (NumberCuts M) (Values M μ G) := by
  have h := internal_graph_spec (I:=M.omega) ((V.const μ).rd ((V.const G).rd (V.root M)))
  exact maps_of_graph h (fun _ e => m.1.2 _ (g.2 _ e))

theorem probability_prefix_sum {μ G : M.obj} (m : BorelProbability M μ)
    (g : Maps M M.omega (ActualBorel M) G) (d : DisjointRoster M G) (n : N M) :
    read M μ (PrefixUnion M G n) = SumTo M (Values M μ G) n := by
  have L := probability_values_maps m g
  apply D.ind (r:=fun n => read M μ (PrefixUnion M G n) = SumTo M (Values M μ G) n) _ _ _ n
  · let j := Num.norm (V.root M)
    exact ((V.const μ).rd (vPrefixUnion (V.const G) j)).eq (vSumTo (V.const _) j)
  · rw [prefixUnion_zero,m.2.1,sumTo_zero L]
  · intro j ih
    have w : PrefixUnion M G (S j) = TapeUnion M (PrefixUnion M G j) (read M G j.v) :=
      M.ext _ _ fun x => (prefixUnion_succ G j ((actualBorel_spec _).mp (g.2 _ j.ok)).1 x).trans
        (tapeUnion_spec _ _ x).symm
    have disj : ∀ x, ¬ (M.mem x (PrefixUnion M G j) ∧ M.mem x (read M G j.v)) := by
      rintro x ⟨a,b⟩
      obtain ⟨_,i,l,h⟩ := (prefixUnion_spec _ _ _).mp a
      exact d i j l x ⟨h,b⟩
    rw [w,probability_add_two m (prefixUnion_borel g j) (g.2 _ j.ok) disj,
      ih,sumTo_succ L,values_read]

theorem probability_continuity_below {μ : M.obj} (m : BorelProbability M μ) :
    MeasureBelow M (ActualBorel M) (NumberCuts M) μ := by
  intro G A g a inc cov
  let D := Disjointize M G
  have raw (i : N M) := ((actualBorel_spec _).mp (g.2 _ i.ok)).1
  have db := disjointize_borel g
  have dd := disjointize_disjoint raw
  have union : RosterUnion M D = A := by
    change RosterUnion M (Disjointize M G) = A
    rw [disjointize_union G]
    exact M.ext _ _ fun x => (rosterUnion_spec _ x).trans
      ⟨fun h => (cov x).mpr h.2,fun h => ⟨((actualBorel_spec _).mp a).1 _ h,(cov x).mp h⟩⟩
  have law := m.2.2.2 D db dd
  rw [union] at law
  refine ⟨m.1.2 _ a,?_ ,?_⟩
  · intro i
    rw [values_read]
    exact probability_mono m (g.2 _ i.ok) a (fun y h => (cov _).mpr ⟨i,h⟩)
  · intro B _ upp x hx
    rw [law,countableCutSum_has] at hx
    obtain ⟨n,hn⟩ := hx
    have less : M.sub (PrefixUnion M D n) (read M G n.v) := by
      intro y u
      obtain ⟨_,i,l,h⟩ := (prefixUnion_spec _ _ _).mp u
      change M.mem y (read M (Disjointize M G) i.v) at h
      rw [disjointize_read] at h
      exact inc i n (.inr l) _ ((clopenDiff_spec _ _ _).mp h).1
    rw [← probability_prefix_sum m db dd n] at hn
    apply upp n x
    rw [values_read]
    exact probability_mono m (prefixUnion_borel db n) (g.2 _ n.ok) less x hn

theorem probability_cut_bounded {μ A : M.obj} (m : BorelProbability M μ)
    (e : M.mem A (ActualBorel M)) : M.sub (read M μ A) (CutOne M) := by
  rw [← m.2.2.1]
  exact probability_mono m e (actualBorel_sigma M).2.1 ((actualBorel_spec _).mp e).1

theorem probability_continuity_above {μ : M.obj} (m : BorelProbability M μ)
    (cancel : BoundedCutCancel M) :
    MeasureAbove M (ActualBorel M) (NumberCuts M) μ := by
  intro G E g e dec eq
  let H := ComplementRoster M G
  let B := ClopenDiff M (IU882.C M) E
  let J := Values M μ H
  have hm : Maps M M.omega (ActualBorel M) H := complementRoster_maps g
  have b : M.mem B (ActualBorel M) := (actualBorel_sigma M).2.2.1 _ e
  have sup : CutSup M (NumberCuts M) J (read M μ B) :=
    probability_continuity_below m H B hm b (complementRoster_increases dec) (complementRoster_union eq)
  have jm := probability_values_maps m hm
  have un : UnionValues M J = read M μ B :=
    cutSup_unique (bounded_cuts_supremum (fun i => jm.2 _ i.ok)) sup
  have en := m.1.2 _ e
  have bn := m.1.2 _ b
  refine ⟨en,?_,?_⟩
  · intro i
    rw [values_read]
    exact probability_mono m e (g.2 _ i.ok) (fun x h => (eq x).mp h i)
  · intro L ln lo
    have L1 : M.sub L (CutOne M) := by
      intro x h
      have y := lo 0 x h
      rw [values_read] at y
      exact probability_cut_bounded m (g.2 _ (0 : N M).ok) x y
    apply cancel L _ _ ln en bn L1 (probability_cut_bounded m e) (probability_cut_bounded m b)
    change M.sub (CutAdd M L (read M μ B)) (CutAdd M (read M μ E) (read M μ B))
    rw [probability_complement_sum m e,← un]
    apply cut_add_union_upper jm ln
    intro i
    have ti := lo i
    rw [values_read] at ti
    have mi := m.1.2 _ (g.2 _ i.ok)
    have hi := jm.2 _ i.ok
    have t := cut_add_mono ln hi mi hi ti (fun _ h => h)
    change M.sub (CutAdd M L (read M J i.v)) (CutOne M)
    have same : CutAdd M (read M μ (read M G i.v)) (read M J i.v) = CutOne M := by
      change CutAdd M (read M μ (read M G i.v)) (read M (Values M μ H) i.v) = CutOne M
      rw [values_read]
      change CutAdd M (read M μ (read M G i.v)) (read M μ (read M (ComplementRoster M G) i.v)) = _
      rw [complementRoster_read]
      exact probability_complement_sum m (g.2 _ i.ok)
    rwa [same] at t

end IU862.Native.Arithmetic
end
