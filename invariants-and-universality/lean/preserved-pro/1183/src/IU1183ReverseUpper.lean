module
public import IU1183ControlDefs
public import IU1183Bundle
public import IU1183ReverseSlice
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open _root_.InvariantsAndUniversality.MeasureGeometry.Atomless1183.Bundle
universe u w
set_option maxHeartbeats 1800000

/-- On the reverse projection, place the entire rim at the retained
section and pull the collapsed bundle back by the relative approximation.
The resulting map has controlled horizontal displacement and gives the
neighborhood basis over the embedded copy. -/
theorem reverse_upper {Y : Type u} [MetricSpace Y] [IsCompletelyMetrizableSpace Y] [Nonempty Y]
    (h : ControlledCollapse.{w} Y) (y₀ : Y) :
    let E := BoundaryHilbert Y
    let : Nonempty (MetricCone E) := ⟨coneVertex E⟩
    let : IsCompletelyMetrizableSpace (MetricCone E) := Collapse.cone_complete E
    (∀ D : Set (E × E), (∀ x, D ∈ 𝓝 (x,x)) →
      ∃ g : (E × Y) × E → E, IsClosedEmbedding g ∧ (∀ p, (p.1.1,g p) ∈ D) ∧
        StrongZ (range g)) →
    (∀ K : Set E, StrongZ K → K.Nonempty →
      ShrinksFix (project (Z := Y × MetricCone E) K) {p | p.2 = (y₀,coneVertex E)}) →
    Vertical.UpperControl (Prod.fst : E × Y → E) E := by
  intro E n c embed shrink
  unfold Vertical.UpperControl
  intro A R hR
  obtain ⟨S,ds,two⟩ := diagonal_two_steps R hR
  obtain ⟨D,hD,move⟩ := reverse_slice h y₀ (Prod.swap ⁻¹' S)
    (fun x => continuous_swap.continuousAt (ds x))
  obtain ⟨g,hg,close,hk⟩ := embed D hD
  obtain ⟨T,et,ct⟩ := move g hg close
  let K := range g
  let B := Space K (Y × MetricCone E)
  let j := Homeomorph.prodAssoc E Y (MetricCone E)
  let π : A → B := project K ∘ j
  have shr := shrink K hk (range_nonempty g)
  have nh : NearHomeo π := by
    refine ⟨(continuous_project K).comp j.continuous,fun V hV => ?_⟩
    obtain ⟨a,ha,_⟩ := shr.approx (continuous_project K) (onto K) V hV
    exact ⟨j.trans a,fun p => ha (j p)⟩
  let test : B × B → E × E := fun z => (pr z.2,pr z.1)
  have ctest : Continuous test := (continuous_pr.comp continuous_snd).prodMk
    (continuous_pr.comp continuous_fst)
  obtain ⟨a,ha,fa⟩ := shr.approx (continuous_project K) (onto K) (test ⁻¹' S)
    (fun z => ctest.continuousAt (ds _))
  let Φ : A ≃ₜ B := (T.trans j).trans a
  let r : A → E := pr ∘ Φ
  have rim (p : (E × Y) × E) : r (upper (E × Y) E p) = g p := by
    change pr (a (j (T (upper (E × Y) E p)))) = g p
    rw [et,fa (show j ((g p,y₀),coneVertex E) ∈
      {p : E × Y × MetricCone E | p.2 = (y₀,coneVertex E)} from rfl)]
    rfl
  have ctrl (z : B) : (pr z,(Φ.symm z).1.1) ∈ R := by
    obtain ⟨q,rfl⟩ := Φ.surjective z
    rw [Φ.symm_apply_apply]
    exact two _ (T q).1.1 _ (ha (j (T q))) (ct q)
  refine ⟨Φ.symm ∘ π,K,r,nh.post Φ.symm,?_,?_,fun z => ctrl (π z)⟩
  · refine ⟨hk.1,continuous_pr.comp Φ.continuous,?_,?_⟩
    · intro p hp
      obtain ⟨w,hw⟩ := Squeeze.ceiling_rim p.2
      have eq : p = upper (E × Y) E (p.1,w) :=
        Prod.ext rfl ((Squeeze.point_eq ⟨zero_le_one,le_rfl⟩ hp.symm).symm.trans hw)
      rw [eq,rim]
      exact mem_range_self _
    · rintro _ ⟨p,rfl⟩
      let z := upper (E × Y) E p
      have hz : pr (Φ z) ∈ K := ⟨p,(rim p).symm⟩
      refine ⟨z,rfl,fun V hV => ?_⟩
      have h' : Φ.symm ⁻¹' V ∈ 𝓝 (Φ z) :=
        Φ.symm.continuous.continuousAt (by rw [Φ.symm_apply_apply]; exact hV)
      obtain ⟨U,hu,sub⟩ := over _ hz _ h'
      refine ⟨U,?_,fun q hq => ?_⟩
      · rwa [← rim p]
      have hv : Φ.symm (Φ q) ∈ V := sub (show Φ q ∈ pr ⁻¹' U from hq)
      rwa [Φ.symm_apply_apply] at hv
  · intro z
    change pr (Φ (Φ.symm (π z))) = _
    rw [Φ.apply_symm_apply]
    rfl

#check reverse_upper
#print axioms reverse_upper
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
