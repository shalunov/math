import StageWeight16410
import DefSets16410
/-! The full restricted product and simultaneous small subfamilies of
the full product, both formed entirely in the given ZFCModel. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace IU16410.Stage
open ZFCModel DouchaRoster
variable {M : ZFCModel.{0}} {I : M.obj}

/-- All guests, including the exact weight K case, are represented
simultaneously. This product has no asserted upper size bound of K. -/
theorem full_product (gch : M.GCH) :
    ∃ (P : GroupCode M) (t e : M.obj), BiMetric P t e ∧
      ∀ (G : GroupCode M) (s d : M.obj), BiMetric G s d → WeightLE G s M.K →
        Isometric G P d e := by
  obtain ⟨V,w⟩ := M.cut (tower M 13 M.K) (push M.omega (push M.empty (M.env M.one)))
    (fun s => ValidMetricDiagram M (s 0) (s 1) (s 2) (s 3)) (dValidMetricDiagram M 0 1 2 3)
  change ∀ p, M.mem p V ↔ M.mem p (tower M 13 M.K) ∧
    ValidMetricDiagram M p M.omega M.empty M.one at w
  obtain ⟨I,q⟩ := M.defineSet V (fun p => M.sub (dom M p) M.K) (by stage16410)
  let D : Family M := ⟨I,M.K,fun _ m => ((q _).mp m).2,
    fun _ m => valid_decode ((w _).mp ((q _).mp m).1).2⟩
  obtain ⟨S⟩ := D.space_exists
  obtain ⟨T⟩ := S.table
  obtain ⟨t,e,m,b⟩ := T.metric
  refine ⟨T.group,t,e,m,fun G s d u h => ?_⟩
  obtain ⟨H,r,l,a,j,y,z⟩ := normalized u
    (metrizable_closed_size u.sin h (M.ground_sequences gch)) M.laws.K_spec.1
  refine j.comp (T.axis_iso b ?_)
  refine (q _).mpr ⟨(w _).mpr ⟨small_diagram M.laws.K_spec.1 l a,?_⟩,?_⟩
  · exact ⟨_,_,_,_,_,⟨_,_,_,rfl,rfl,rfl,rfl⟩,group_table_of H,y,z⟩
  rw [(decode H r).1];exact l

/-- One size-K and weight-K host handles any prescribed internal list
of at most K diagrams of weight at most K, and every smaller guest. -/
theorem prescribed_product (gch : M.GCH) (size : M.AtMost I M.K)
    (val : ∀ p, M.mem p I → ∃ (G : GroupCode M) (s d : M.obj),
      p=Diagram M G.carrier G.mul G.id G.inv d ∧ BiMetric G s d ∧ WeightLE G s M.K) :
    ∃ (H : GroupCode M) (t e : M.obj),
      BiMetric H t e ∧ WeightEq H t M.K ∧ M.Equinum H.carrier M.K ∧
        (∀ (G : GroupCode M) (d : M.obj),
          M.mem (Diagram M G.carrier G.mul G.id G.inv d) I → Isometric G H d e) ∧
        (∀ (G : GroupCode M) (s d k : M.obj), BiMetric G s d → M.mem k M.K →
          WeightLE G s k → Isometric G H d e) := by
  obtain ⟨J,u,y,m,wt,card,all,_,_⟩ := contains_smaller gch
  let j := Diagram M J.carrier J.mul J.id J.inv y
  let R := Construct.join M I (M.singleton j)
  have a := M.laws.K_spec.1
  have b : M.AtMost R M.K := Construct.join_bound a size (finite_low (M.finite_single _) a)
  have v (p) (h : M.mem p R) : ∃ (G : GroupCode M) (s d : M.obj),
      p=Diagram M G.carrier G.mul G.id G.inv d ∧ BiMetric G s d ∧ WeightLE G s M.K := by
    rcases (Construct.join_iff _ _ _ _).mp h with t|t
    · exact val _ t
    exact ⟨J,u,y,(M.singleton_iff_mem _ _).mp t,m,wt.1⟩
  obtain ⟨A,w,r⟩ := total_domain a b (by
    intro p hp
    obtain ⟨G,_,d,rfl,h,g⟩ := v _ hp
    rw [(decode G d).1]
    exact metrizable_closed_size h.sin g (M.ground_sequences gch))
  let D : Family M := ⟨R,A,r,fun p hp => by
    obtain ⟨G,s,d,e,h,_⟩ := v p hp
    exact ⟨G,s,d,e,h⟩⟩
  obtain ⟨H,t,e,q,k,z⟩ := D.combined a b w
  have iso := z J y ((Construct.join_iff M I _ j).mpr
    (.inr ((M.singleton_iff_mem _ _).mpr rfl)))
  have low : M.AtMost M.K H.carrier := by
    obtain ⟨f,g,h⟩ := iso
    exact ZFCModel.trans (sym_bound card) ⟨f,g.1,(m.topEmbedding q g h).1.2⟩
  refine ⟨H,t,e,q,⟨weight_of_size q.sin a k,?_⟩,antisymm k low,
    fun G d p => z G d ((Construct.join_iff _ _ _ _).mpr (.inl p)),
    fun G s d l g h u => (all G s d g l h u).comp iso⟩
  intro l _ h p
  obtain ⟨c,s,v⟩ := below_size gch q.sin h p
  exact smaller a.1 s (ZFCModel.trans low v)
end IU16410.Stage
