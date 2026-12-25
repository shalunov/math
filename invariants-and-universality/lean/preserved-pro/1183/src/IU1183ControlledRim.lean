module
public import IU1183ConeCollapse
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

variable {Y : Type u} [TopologicalSpace Y]

/-- The same witnesses for all clauses of RimAvoidance and the ambient
extension, with arbitrary horizontal control independently of the cover. -/
def ControlledRim (Y : Type u) [TopologicalSpace Y] (K : Set Y) : Prop :=
  let E := BoundaryHilbert Y
  IsClosedEmbedding (upper Y E) ∧ StrongZ (range (upper Y E)) ∧
    ∀ R : Set (Y × Y), (∀ y, R ∈ 𝓝 (y,y)) →
    ∀ U : Set (Set Y), (∀ V ∈ U, IsOpen V) → ⋃₀ U = univ →
      ∃ N : Set Y, IsClosed N ∧ K ⊆ interior N ∧
        ∃ v : Y × E → Y × MetricCone E, IsClosedEmbedding v ∧ StrongZ (range v) ∧
          Disjoint (range v) (N ×ˢ univ) ∧
          ∃ G : (Y × MetricCone E) ≃ₜ (Y × MetricCone E),
            G ∘ v = upper Y E ∧ (∀ p, (p.1,(G p).1) ∈ R) ∧
            (∀ p, p.2.val.1 ≤ 1/3 → G p = p) ∧
            (∀ y t, (y,Cone.rim t) ∉ G '' (N ×ˢ univ)) ∧
          ∃ F : (Y × E) × unitInterval → Y × MetricCone E, Continuous F ∧
            (∀ p, F (p,0) = upper Y E p) ∧ (∀ p, F (p,1) = v p) ∧
            (∀ p t, (F (p,t)).2 = Cone.rim p.2) ∧
            ∀ p, ∃ V ∈ U, ∀ t, (F (p,t)).1 ∈ V

theorem RecognitionData.controlled_rim (h : RecognitionData.{w} Y) (m : LocalMotion Y) {K : Set Y} (hk : StrongZ K) :
    ControlledRim Y K := by
  let : IsCompletelyMetrizableSpace Y := h.1.2.1
  let E := BoundaryHilbert Y
  obtain ⟨he,hz⟩ := upper_strong (E := E) (Homeomorph.refl Y).isClosedEmbedding
  refine ⟨he,hz,fun R hR U ho hc => ?_⟩
  obtain ⟨L,hL,h0,h1,S,hS,hsmall⟩ := small_homotopy (HilbertCriteria.domains.{w,u} h.1).2.2 U ho hc
  obtain ⟨a,N,G,ha,_,hn,hi,hd,hc',hv,hvz,heq,ctrl,hf,miss⟩ :=
    h.controlled_avoidance m K hk (R ∩ S) (fun y => inter_mem (hR y) (hS y))
  refine ⟨N,hn,hi,_,hv,hvz,?_,G,funext heq,fun p => (ctrl p).1,hf,miss,
    fun p => (L ((p.1.1,a p.1.1),p.2),Cone.rim p.1.2),?_,
    fun p => Prod.ext (h0 _ _) rfl,fun p => Prod.ext (h1 _ _) rfl,fun _ _ => rfl,
    fun p => hsmall _ (hc' p.1).2⟩
  · apply disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ hN
    exact disjoint_left.mp hd (mem_range_self p.1) hN.1
  · exact (hL.comp ((continuous_fst.fst.prodMk (ha.continuous.comp continuous_fst.fst)).prodMk
      continuous_snd)).prodMk (Cone.rim_closed.continuous.comp continuous_fst.snd)

/-- All the hypotheses here are discharged on the original carriers.
The two motions are retained to allow use of the relative projection
in any compatible metric. -/
def ControlledCollapse (Y : Type u) [TopologicalSpace Y] : Prop :=
  RecognitionData.{w} Y ∧ LocalMotion Y ∧ PairMotion Y ∧ RimControl Y ∧
    (∀ K : Set Y, StrongZ K → ControlledRim Y K) ∧ ConeCollapse Y

theorem RecognitionData.controlled (h : RecognitionData.{w} Y) (m : LocalMotion Y)
    (n : PairMotion Y) : ControlledCollapse.{w} Y :=
  ⟨h,m,n,h.unknot m,fun _ hk => h.controlled_rim m hk,h.cone_collapse m n⟩

theorem ControlledCollapse.relative {Z : Type u} [MetricSpace Z] (h : ControlledCollapse.{w} Z)
    {K : Set Z} (hk : StrongZ K) (hn : K.Nonempty) :
    Collapse.RelativeCollapse K (BoundaryHilbert Z) :=
  Collapse.relative_collapse h.1 h.2.1 hk hn

#print axioms RecognitionData.controlled_rim
#print axioms RecognitionData.controlled
#print axioms ControlledCollapse.relative
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

