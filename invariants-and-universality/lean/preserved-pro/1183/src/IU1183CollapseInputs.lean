module
public import IU1183Printed
public import IU1183Cone
public import IU1183AvoidEmbedding
public import IU1183HilbertEmbedding
@[expose] public section
open Set Function Topology TopologicalSpace
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000
variable {Y : Type u} [TopologicalSpace Y]

/-- The inclusion of the upper slice. -/
def upper (Y : Type u) (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Y × E → Y × MetricCone E := Prod.map id Cone.rim

theorem upper_strong [MetrizableSpace Y] {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Y → Y} (ha : IsClosedEmbedding a) :
    IsClosedEmbedding (Prod.map a (Cone.rim (E := E))) ∧
    StrongZ (range (Prod.map a (Cone.rim (E := E)))) := by
  have he := ha.prodMap (Cone.rim_closed (E := E))
  refine ⟨he,he.isClosed_range,fun R hR => ?_⟩
  obtain ⟨f,hf,hc,hd⟩ := (Cone.strong_rim (Y := Y) (E := E)).2 R hR
  refine ⟨f,hf,hc,hd.mono_right ?_⟩
  rintro _ ⟨x,rfl⟩
  rfl

/-- Data for the complete-space case of the correction, B1, before
the controlled ambient homeomorphism extension. The map v on the top
slice keeps its second coordinate and misses N times the entire cone. -/
def RimAvoidance (Y : Type u) [TopologicalSpace Y] (K : Set Y) : Prop :=
  let E := BoundaryHilbert Y
  IsClosedEmbedding (upper Y E) ∧ StrongZ (range (upper Y E)) ∧
    ∀ U : Set (Set Y), (∀ V ∈ U, IsOpen V) → ⋃₀ U = univ →
      ∃ N : Set Y, IsClosed N ∧ K ⊆ interior N ∧
        ∃ v : Y × E → Y × MetricCone E, IsClosedEmbedding v ∧ StrongZ (range v) ∧
          Disjoint (range v) (N ×ˢ univ) ∧
          ∃ F : (Y × E) × unitInterval → Y × MetricCone E, Continuous F ∧
            (∀ p, F (p,0) = upper Y E p) ∧ (∀ p, F (p,1) = v p) ∧
            (∀ p t, (F (p,t)).2 = Cone.rim p.2) ∧
            ∀ p, ∃ V ∈ U, ∀ t, (F (p,t)).1 ∈ V

theorem rim_avoidance (h : HilbertCriteria.{u} Y) {K : Set Y} (hk : StrongZ K) :
    RimAvoidance Y K := by
  let : IsCompletelyMetrizableSpace Y := h.2.1
  let E := BoundaryHilbert Y
  obtain ⟨he,hz⟩ := upper_strong (E := E) (Homeomorph.refl Y).isClosedEmbedding
  refine ⟨he,hz,fun U ho hc => ?_⟩
  obtain ⟨L,hL,h0,h1,R,hR,hsmall⟩ := small_homotopy h.2.2.2.1 U ho hc
  obtain ⟨a,N,ha,hn,hi,hc',hd,_⟩ := avoid_embedding h K hk R hR
  obtain ⟨hv,hvz⟩ := upper_strong (E := E) ha
  refine ⟨N,hn,hi,_,hv,hvz,?_,fun p => (L ((p.1.1,a p.1.1),p.2),Cone.rim p.1.2),?_,
    fun p => Prod.ext (h0 _ _) rfl,fun p => Prod.ext (h1 _ _) rfl,fun _ _ => rfl,
    fun p => hsmall _ (hc' p.1)⟩
  · apply disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ hN
    exact disjoint_left.mp hd (mem_range_self p.1) hN.1
  · exact (hL.comp ((continuous_fst.fst.prodMk (ha.continuous.comp continuous_fst.fst)).prodMk
      continuous_snd)).prodMk (Cone.rim_closed.continuous.comp continuous_fst.snd)

/-- Both constructions in order. K is exactly the image of the controlled
projection embedding. The second construction accepts any finer cover. -/
theorem RecognitionData.collapse_inputs (h : RecognitionData.{w} Y) :
    ∀ U : Set (Set Y), (∀ V ∈ U, IsOpen V) → ⋃₀ U = univ →
      ∃ g : Y × BoundaryHilbert Y → Y, IsClosedEmbedding g ∧ StrongZ (range g) ∧
        RimAvoidance Y (range g) ∧
        ∃ H : (Y × BoundaryHilbert Y) × unitInterval → Y, Continuous H ∧
          (∀ p, H (p,0) = p.1) ∧ (∀ p, H (p,1) = g p) ∧
          ∀ p, ∃ V ∈ U, ∀ t, H (p,t) ∈ V := by
  intro U ho hc
  obtain ⟨g,hg,hz,sm⟩ := h.2.2.2.2.2.1 U ho hc
  have hy := h.1
  have c : HilbertCriteria.{u} Y := ⟨hy.1,hy.2.1,hy.2.2.1,
    (HilbertCriteria.domains.{w,u} hy).2.2,hy.2.2.2.2⟩
  exact ⟨g,hg,hz,rim_avoidance c hz,sm⟩

theorem RecognitionData.retract (h : RecognitionData.{w} Y) :
    ∃ I : Type u, Infinite I ∧ #I = metricDensity Y ∧ metricDensity ℓ²(I, ℝ) = metricDensity Y ∧
      ∃ e : Y → ℓ²(I, ℝ), IsClosedEmbedding e ∧
        ∃ r : ℓ²(I, ℝ) → Y, Continuous r ∧ LeftInverse r e := by
  have hy := h.1
  have c : HilbertCriteria.{u} Y := ⟨hy.1,hy.2.1,hy.2.2.1,
    (HilbertCriteria.domains.{w,u} hy).2.2,hy.2.2.2.2⟩
  exact c.ambient_retract h.2.2.2.1

#check RecognitionData.collapse_inputs
#check RecognitionData.retract
#print axioms upper_strong
#print axioms rim_avoidance
#print axioms RecognitionData.collapse_inputs
#print axioms RecognitionData.retract
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

