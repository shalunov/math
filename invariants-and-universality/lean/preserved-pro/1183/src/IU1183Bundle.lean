module
public import IU1183Sphere
public import IU1183CollapseSpace
public import IU1183HilbertEmbedding
import Mathlib.Topology.Sequences
@[expose] public section
noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped lp
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Bundle
open Collapse
set_option maxHeartbeats 1400000
universe u v
variable {X : Type u} [MetricSpace X] {Z : Type v} [TopologicalSpace Z]
    [IsCompletelyMetrizableSpace Z] [Nonempty Z] {K : Set X}

abbrev Ambient (Z : Type v) := ℓ²(ℕ × (↑(univ : Set Z)), ℝ)

theorem unit_embedding (Z : Type v) [TopologicalSpace Z]
    [IsCompletelyMetrizableSpace Z] [Nonempty Z] :
    ∃ b : Z → Ambient Z, IsClosedEmbedding b ∧ ∀ z, ‖b z‖ = 1 := by
  let := upgradeIsCompletelyMetrizable Z
  obtain ⟨a,ha⟩ := hilbert_closed_embedding (dense_univ (X := Z))
  obtain ⟨s⟩ := sphere_homeo (ℕ × (↑(univ : Set Z)))
  exact ⟨fun z => (s (a z)).val,
    isClosed_sphere.isClosedEmbedding_subtypeVal.comp (s.isClosedEmbedding.comp ha),
    fun z => mem_sphere_zero_iff_norm.mp (s (a z)).property⟩

def code (Z : Type v) [TopologicalSpace Z] [IsCompletelyMetrizableSpace Z]
    [Nonempty Z] : Z → Ambient Z :=
  (unit_embedding Z).choose

theorem code_closed (Z : Type v) [TopologicalSpace Z] [IsCompletelyMetrizableSpace Z]
    [Nonempty Z] : IsClosedEmbedding (code Z) :=
  (unit_embedding Z).choose_spec.1

theorem code_norm (z : Z) : ‖code Z z‖ = 1 :=
  (unit_embedding Z).choose_spec.2 z

/-- Scale the closed unit code by truncated distance to the collapsed set. -/
def scaled (K : Set X) (p : X × Z) : X × Ambient Z :=
  (p.1,radius K p.1 • code Z p.2)

abbrev Space (K : Set X) (Z : Type v) [TopologicalSpace Z]
    [IsCompletelyMetrizableSpace Z] [Nonempty Z] :=
  ↥(range (scaled (Z := Z) K))

def project (K : Set X) : X × Z → Space K Z := rangeFactorization (scaled K)

def pr (z : Space K Z) : X := z.val.1

theorem continuous_pr : Continuous (pr (K := K) (Z := Z)) := continuous_subtype_val.fst

theorem pr_project (K : Set X) (p : X × Z) : pr (project K p) = p.1 := rfl

theorem onto (K : Set X) : Surjective (project (Z := Z) K) := rangeFactorization_surjective

theorem continuous_project (K : Set X) : Continuous (project (Z := Z) K) :=
  (continuous_fst.prodMk (((continuous_radius K).comp continuous_fst).smul
    ((code_closed Z).continuous.comp continuous_snd))).subtype_mk _

theorem constant (x : X) (hx : x ∈ K) (z w : Z) :
    project K (x,z) = project K (x,w) := by
  have h : radius K x = 0 := by rw [radius,infDist_zero_of_mem hx,min_eq_right zero_le_one]
  refine Subtype.ext (Prod.ext rfl ?_)
  change radius K x • code Z z = radius K x • code Z w
  rw [h,zero_smul,zero_smul]

theorem height (z : Space K Z) : ‖z.val.2‖ = radius K (pr z) := by
  obtain ⟨p,rfl⟩ := onto K z
  change ‖radius K p.1 • code Z p.2‖ = radius K p.1
  rw [norm_smul_of_nonneg (radius_nonneg _ _),code_norm,mul_one]

theorem over (z : Space K Z) (hz : pr z ∈ K) (V : Set (Space K Z)) (hV : V ∈ 𝓝 z) :
    ∃ U ∈ 𝓝 (pr z), pr ⁻¹' U ⊆ V := by
  have hv : z.val.2 = 0 := by
    rw [← norm_eq_zero,height,radius,infDist_zero_of_mem hz,min_eq_right zero_le_one]
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨ball (pr z) ε, ball_mem_nhds _ hε, fun p hp => he ?_⟩
  change dist (pr p) (pr z) < ε at hp
  change max (dist (pr p) (pr z)) (dist p.val.2 z.val.2) < ε
  rw [hv,dist_zero_right,height]
  exact max_lt hp (((min_le_right _ _).trans (infDist_le_dist_of_mem hz)).trans_lt hp)

private def unpack (K : Set X) (p : X × Ambient Z) : X × Ambient Z :=
  (p.1,(radius K p.1)⁻¹ • p.2)

omit [TopologicalSpace Z] [IsCompletelyMetrizableSpace Z] [Nonempty Z] in
private theorem unpack_cont (p : X × Ambient Z) (hp : radius K p.1 ≠ 0) :
    ContinuousAt (unpack K) p :=
  continuousAt_fst.prodMk ((((continuous_radius K).comp continuous_fst).continuousAt.inv₀ hp).smul
    continuousAt_snd)

private theorem unpack_scaled (p : X × Z) (hp : radius K p.1 ≠ 0) :
    unpack K (scaled K p) = Prod.map id (code Z) p :=
  Prod.ext rfl (inv_smul_smul₀ hp (code Z p.2))

theorem away (hc : IsClosed K) (hn : K.Nonempty) (z : Space K Z) (hz : pr z ∉ K) :
    ∃ q, project K q = z ∧ ∀ W ∈ 𝓝 q, ∃ V ∈ 𝓝 z, project K ⁻¹' V ⊆ W := by
  obtain ⟨q,rfl⟩ := onto K z
  have hr : radius K q.1 ≠ 0 :=
    (lt_min zero_lt_one ((hc.notMem_iff_infDist_pos hn).mp hz)).ne'
  have hu : ContinuousAt (fun w : Space K Z => unpack K w.val) (project K q) :=
    (unpack_cont (project K q).val hr).comp continuous_subtype_val.continuousAt
  have cr : ContinuousAt (radius K ∘ pr) (project K q) :=
    ((continuous_radius K).comp continuous_pr).continuousAt
  refine ⟨q,rfl,fun W hW => ?_⟩
  have he : IsEmbedding (Prod.map (@id X) (code Z)) :=
    IsEmbedding.id.prodMap (code_closed Z).isEmbedding
  rw [he.isInducing.nhds_eq_comap] at hW
  obtain ⟨T,hT,ht⟩ := Filter.mem_comap.mp hW
  rw [← unpack_scaled q hr] at hT
  refine ⟨{w | unpack K w.val ∈ T} ∩ {w | radius K (pr w) ≠ 0},
    inter_mem (hu.preimage_mem_nhds hT) (cr.eventually_ne hr),?_⟩
  intro p hp
  have h : unpack K (scaled K p) ∈ T := hp.1
  rw [unpack_scaled p hp.2] at h
  exact ht h

/-- Closedness at zero depends only on the uniform norm bound.
At positive radius we recover the second coordinate from the closed code. -/
theorem closed_range (K : Set X) (Z : Type v) [TopologicalSpace Z]
    [IsCompletelyMetrizableSpace Z] [Nonempty Z] : IsClosed (range (scaled (Z := Z) K)) := by
  apply IsSeqClosed.isClosed
  intro u p hu hp
  have he : ‖p.2‖ = radius K p.1 := by
    have h : IsClosed {q : X × Ambient Z | ‖q.2‖ = radius K q.1} :=
      isClosed_eq continuous_snd.norm ((continuous_radius K).comp continuous_fst)
    exact h.mem_of_tendsto hp (Eventually.of_forall (fun n => height (K := K) (Z := Z)
      ⟨u n,hu n⟩))
  by_cases hr : radius K p.1 = 0
  · refine ⟨(p.1,Classical.arbitrary Z),Prod.ext rfl ?_⟩
    change radius K p.1 • _ = p.2
    rw [hr,zero_smul]
    exact (norm_eq_zero.mp (he.trans hr)).symm
  have hne := (((continuous_radius K).comp continuous_fst).continuousAt.eventually_ne
    (x := p) hr)
  have huu : Tendsto (unpack K ∘ u) atTop (𝓝 (unpack K p)) :=
    (unpack_cont p hr).tendsto.comp hp
  have closed : IsClosedEmbedding (Prod.map (@id X) (code Z)) :=
    IsClosedEmbedding.id.prodMap (code_closed Z)
  have hmem : unpack K p ∈ range (Prod.map (@id X) (code Z)) := by
    apply closed.isClosed_range.mem_of_tendsto huu
    filter_upwards [hp.eventually hne] with n hn
    obtain ⟨q,hq⟩ := hu n
    refine ⟨q,?_⟩
    rw [comp_apply,← hq]
    rw [← hq] at hn
    exact (unpack_scaled q hn).symm
  obtain ⟨q,hq⟩ := hmem
  refine ⟨(p.1,q.2),Prod.ext rfl ?_⟩
  have eq : code Z q.2 = (radius K p.1)⁻¹ • p.2 := congrArg Prod.snd hq
  change radius K p.1 • code Z q.2 = p.2
  rw [eq,smul_inv_smul₀ hr]

instance complete [IsCompletelyMetrizableSpace X] : IsCompletelyMetrizableSpace (Space K Z) :=
  (closed_range K Z).isCompletelyMetrizableSpace

#print axioms unit_embedding
#print axioms continuous_pr
#print axioms pr_project
#print axioms onto
#print axioms continuous_project
#print axioms constant
#print axioms over
#print axioms away
#print axioms closed_range
#print axioms complete

/-- Near the collapsed set, horizontal control through a common point suffices
for arbitrary prescribed control in the target, uniformly in the fibre variables. -/
theorem control (K : Set X) (hk : IsClosed K)
    (S : Set (Space K Z × Space K Z)) (hs : ∀ z, S ∈ 𝓝 (z,z)) :
    ∃ (O : Set X) (Q : Set (X × X)), IsOpen O ∧ K ⊆ O ∧ (∀ y, Q ∈ 𝓝 (y,y)) ∧
      ∀ p q : X × Z, ∀ y ∈ O, (p.1,y) ∈ Q → (q.1,y) ∈ Q →
        (project K p, project K q) ∈ S := by
  let W := {p : X × X | ∀ c d : Z,
    (project K (p.1,c),project K (p.2,d)) ∈ S}
  let A := (fun y : X => (y,y)) ⁻¹' interior W
  have ho : IsOpen A := isOpen_interior.preimage (continuous_id.prodMk continuous_id)
  have hA : K ⊆ A := by
    intro k h
    let z := project K (k,Classical.arbitrary Z)
    obtain ⟨V,hV,hv,hsub⟩ := exists_nhds_square (hs z)
    obtain ⟨U,hU,hall⟩ := over z h V (hV.mem_nhds hv)
    have hmem (p : X × Z) (hp : p.1 ∈ U) : project K p ∈ V := hall hp
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (prod_mem_nhds hU hU)
      (fun p hp c d => hsub ⟨hmem (p.1,c) hp.1,hmem (p.2,d) hp.2⟩))
  obtain ⟨O,hO,hKO,hcl⟩ := normal_exists_closure_subset hk ho hA
  let B := (interior W)ᶜ
  by_cases hn : B.Nonempty
  · let d (y : X) := Metric.infDist (y,y) B
    have hd : Continuous d := (Metric.continuous_infDist_pt B).comp
      (continuous_id.prodMk continuous_id)
    have pos (y : X) (hy : y ∈ closure O) : 0 < d y := by
      apply (isOpen_interior.isClosed_compl.notMem_iff_infDist_pos hn).mp
      exact fun hz => hz (hcl hy)
    let Q := {p : X × X | dist p.2 p.1 < d p.2} ∪ univ ×ˢ (closure O)ᶜ
    have hQ : IsOpen Q := (isOpen_lt (continuous_snd.dist continuous_fst)
      (hd.comp continuous_snd)).union (isOpen_univ.prod isClosed_closure.isOpen_compl)
    refine ⟨O,Q,hO,hKO,fun y => hQ.mem_nhds ?_,?_⟩
    · by_cases hy : y ∈ closure O
      · exact Or.inl ((dist_self y).trans_lt (pos y hy))
      · exact Or.inr ⟨mem_univ _,hy⟩
    intro p q y hy hp hq
    have dp : dist y p.1 < d y := Or.resolve_right hp (fun h => h.2 (subset_closure hy))
    have dq : dist y q.1 < d y := Or.resolve_right hq (fun h => h.2 (subset_closure hy))
    have h : dist (y,y) (p.1,q.1) < d y := max_lt dp dq
    have hw : (p.1,q.1) ∈ W := by
      by_contra he
      have hm : (p.1,q.1) ∈ B := fun hz => he (interior_subset hz)
      exact h.not_ge (Metric.infDist_le_dist_of_mem hm)
    exact hw p.2 q.2
  · refine ⟨O,univ,hO,hKO,fun _ => univ_mem,fun p q _ _ _ _ => ?_⟩
    have h : (p.1,q.1) ∈ W := interior_subset
      (Classical.byContradiction fun h => hn ⟨(p.1,q.1),h⟩)
    exact h p.2 q.2

#print axioms control
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Bundle
