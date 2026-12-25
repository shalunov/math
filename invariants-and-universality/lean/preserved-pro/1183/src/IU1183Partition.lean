module
public import IU1183Zero
import all MeasureGeometry
@[expose] public section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open MeasureTheory Set Function
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal
set_option maxHeartbeats 700000

/-- In a marked chart with identity base maps, a deterministic law is exactly
a partition of its base law among the labels, modulo null sets. -/
theorem eventTrace_iff_pairwise {S X I J : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {p : S → X} (hp : Measurable p)
    {G : I → Measure S} [∀ i, IsFiniteMeasure (G i)]
    {R : J → Measure X} [∀ j, IsFiniteMeasure (R j)]
    (L : MarkedPositiveCoordinates (Z := fun _ : J => X) G R p (fun _ => id))
    (u : SourcePositiveL1 G) :
    EventTrace p u.1 ↔
      Pairwise (fun i j => ((L.equiv u).1 i).MutuallySingular ((L.equiv u).1 j)) := by
  classical
  have hsum (w : SourcePositiveL1 G) : Measure.sum (L.equiv w).1 = w.1.map p := by
    simpa only [Measure.map_id] using L.marked w
  constructor
  · intro ht i j hij
    let f (k : J) := if k = i then (L.equiv u).1 k else 0
    let g (k : J) := if k = i then 0 else (L.equiv u).1 k
    have hf (k : J) : f k ≤ (L.equiv u).1 k := by
      unfold f
      split
      · exact le_rfl
      · exact Measure.zero_le _
    have hg (k : J) : g k ≤ (L.equiv u).1 k := by
      unfold g
      split
      · exact Measure.zero_le _
      · exact le_rfl
    have lift (r : J → Measure X) (hr : ∀ k, r k ≤ (L.equiv u).1 k) :
        ∃ a, (L.equiv a).1 = r := by
      let v : CoordinatePositiveL1 (Z := fun _ : J => X) R :=
        ⟨r,fun k => (hr k).absolutelyContinuous.trans ((L.equiv u).2.1 k),
          ne_top_of_le_ne_top (L.equiv u).2.2 (ENNReal.tsum_le_tsum fun k => hr k univ)⟩
      exact ⟨L.equiv.symm v, congrArg Subtype.val (L.equiv.apply_symm_apply v)⟩
    obtain ⟨a,ha⟩ := lift f hf
    obtain ⟨b,hb⟩ := lift g hg
    have hadd : a.add b = u := by
      apply L.equiv.injective
      apply Subtype.ext
      rw [L.add,ha,hb]
      funext k
      change f k + g k = (L.equiv u).1 k
      by_cases h : k = i
      · subst k
        simp [f,g]
      · simp [f,g,h]
    have hab : a.1 + b.1 = u.1 := congrArg Subtype.val hadd
    have hs : a.1.MutuallySingular b.1 := by
      apply (L.disjoint a b).mpr
      rw [ha,hb]
      intro k
      by_cases h : k = i
      · rw [show g k = 0 from ite_eq_left h]
        exact Measure.MutuallySingular.zero_right
      · rw [show f k = 0 from ite_eq_right h]
        exact Measure.MutuallySingular.zero_left
    have hm := (map_singular_with_event_trace hp ht
      ((Measure.le_add_right le_rfl).trans_eq hab).absolutelyContinuous
      ((Measure.le_add_left le_rfl).trans_eq hab).absolutelyContinuous).mpr hs
    rw [← hsum,← hsum,ha,hb] at hm
    exact hm.mono (by simpa only [f, ite_eq_left rfl] using Measure.le_sum f i)
      (by simpa only [g, ite_eq_right hij.symm] using Measure.le_sum g j)
  · intro h C hC
    let := u.2.1
    let a : SourcePositiveL1 G :=
      ⟨u.1.restrict C, inferInstance, u.2.2.mono Measure.restrict_le_self⟩
    let b : SourcePositiveL1 G :=
      ⟨u.1.restrict Cᶜ, inferInstance, u.2.2.mono Measure.restrict_le_self⟩
    have hadd : a.add b = u := Subtype.ext (Measure.restrict_add_restrict_compl hC)
    have hcoord := L.add a b
    rw [hadd] at hcoord
    have hs : a.1.MutuallySingular b.1 := by
      refine ⟨Cᶜ,hC.compl,?_,?_⟩
      · change u.1.restrict C Cᶜ = 0
        rw [Measure.restrict_apply hC.compl,compl_inter_self,measure_empty]
      · change u.1.restrict Cᶜ Cᶜᶜ = 0
        rw [compl_compl,Measure.restrict_apply hC,inter_compl_self,measure_empty]
    have hfinite (w : SourcePositiveL1 G) : IsFiniteMeasure (Measure.sum (L.equiv w).1) := by
      rw [hsum]
      let := w.2.1
      infer_instance
    let := hfinite a
    let := hfinite b
    have hm := finite_sum_has_coordinate_separation (L.equiv u).1 h
      (u := (L.equiv a).1) (v := (L.equiv b).1)
      (fun i => ((Measure.le_add_right le_rfl).trans_eq (congrFun hcoord i).symm).absolutelyContinuous)
      (fun i => ((Measure.le_add_left le_rfl).trans_eq (congrFun hcoord i).symm).absolutelyContinuous)
      ((L.disjoint a b).mp hs)
    rw [hsum,hsum] at hm
    exact eventTrace_set_of_disjoint p hp u.1 (Measure.mutuallySingular_iff_disjoint.mp hm)

#print axioms eventTrace_iff_pairwise
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
