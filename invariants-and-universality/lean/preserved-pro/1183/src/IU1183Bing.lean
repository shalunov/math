module
public import IU1183BingStages
import Mathlib.Topology.Sequences
@[expose] public section
open Function Set Topology Filter
open scoped Cardinal lp ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u v
set_option maxHeartbeats 1300000

open TopologicalSpace Metric
namespace Bing
variable {A : Type u} {B : Type v} [MetricSpace A] [MetricSpace B]
  {p : A → B} {s : ℕ → Stage A B}

theorem chain (h : ∀ n, Step p n (s n) (s (n+1))) {n m : ℕ} (hle : n ≤ m) (x : A) :
    (p ((s n).e x),p ((s m).e x)) ∈ (s n).S := by
  exact Nat.decreasingInduction
    (motive := fun j _ => (p ((s j).e x),p ((s m).e x)) ∈ (s j).S)
    (fun j _ hj => (h j).1 x _ hj) (mem_of_mem_nhds ((s m).diag _)) hle

/-- Convergence of the moving projections and retention of every
previously imposed diagonal constraint. -/
theorem limit_stage [CompleteSpace B] (hc : Continuous p)
    (h : ∀ n, Step p n (s n) (s (n+1))) :
    ∃ g : A → B, Continuous g ∧ ∀ n x, (p ((s n).e x),g x) ∈ (s n).S := by
  let F (n : ℕ) (x : A) := p ((s n).e x)
  have cauchy (x : A) : CauchySeq (fun n => F n x) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := mesh_small hε
    refine ⟨N+1,fun n hn => ?_⟩
    rw [dist_comm]
    exact ((h N).2.1 _ _ (chain h hn x)).trans (hN N le_rfl)
  choose g hg using fun x => cauchySeq_tendsto_of_complete (cauchy x)
  have had (n : ℕ) (x : A) : (F n x,g x) ∈ (s n).S :=
    (s n).closed.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds (hg x))
      ((eventually_ge_atTop n).mono fun _ hm => chain h hm x)
  have hu : TendstoUniformly F g atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := mesh_small hε
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    intro x
    obtain _ | n := n
    · omega
    rw [dist_comm]
    exact ((h n).2.1 _ _ (had (n+1) x)).trans (hN n (by omega))
  exact ⟨g, hu.continuous (Eventually.frequently (Eventually.of_forall fun n =>
    hc.comp (s n).e.continuous)),had⟩

/-- The inverse-image diameter estimate for the limit uses neighborhoods
of a target point, even if the point has no known preimage. -/
theorem inverse_small (h : ∀ n, Step p n (s n) (s (n+1))) {g : A → B}
    (had : ∀ n x, (p ((s n).e x),g x) ∈ (s n).S) (z : B) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 z, ∀ x y, g x ∈ U → g y ∈ U → dist x y < ε := by
  obtain ⟨n,hn⟩ := mesh_small hε
  obtain ⟨U,hU,hu,sub⟩ := exists_nhds_square ((s (n+1)).diag z)
  exact ⟨U,hU.mem_nhds hu,fun x y hx hy => ((h n).2.2 x y _ _
    (had _ x) (had _ y) (sub ⟨hx,hy⟩)).trans (hn _ le_rfl)⟩

theorem closed_embedding [CompleteSpace A] {g : A → B} (hc : Continuous g)
    (hinv : ∀ z : B, ∀ ε : ℝ, 0 < ε →
      ∃ U ∈ 𝓝 z, ∀ x y, g x ∈ U → g y ∈ U → dist x y < ε) : IsClosedEmbedding g := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap hc
  · intro x y he
    by_contra hne
    obtain ⟨U,hU,h⟩ := hinv (g x) _ (dist_pos.mpr hne)
    exact (h x y (mem_of_mem_nhds hU) (he ▸ mem_of_mem_nhds hU)).false
  · intro V hV
    apply IsSeqClosed.isClosed
    intro u z hu hz
    choose x hx ex using hu
    have lim : Tendsto (g ∘ x) atTop (𝓝 z) := (show g ∘ x = u from funext ex).symm ▸ hz
    have cauchy : CauchySeq x := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨U,hU,h⟩ := hinv z ε hε
      obtain ⟨N,hN⟩ := eventually_atTop.mp (lim hU)
      exact ⟨N,fun m hm n hn => h _ _ (hN m hm) (hN n hn)⟩
    obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete cauchy
    exact ⟨w,hV.isSeqClosed hx hw,tendsto_nhds_unique ((hc.tendsto w).comp hw) lim⟩

theorem metric_approx [CompleteSpace A] [CompleteSpace B]
    (h : Shrinks p) (hc : Continuous p) (hs : Surjective p)
    (R : Set (B × B)) (hR : ∀ b, R ∈ 𝓝 (b,b)) :
    ∃ f : A ≃ₜ B, ∀ a, (p a,f a) ∈ R := by
  obtain ⟨s,he,hr,hstep⟩ := stages h R hR
  obtain ⟨g,hg,had⟩ := limit_stage hc hstep
  have hem := closed_embedding hg (fun z _ hε => inverse_small hstep had z hε)
  have hd : DenseRange g := by
    intro z
    obtain ⟨x,rfl⟩ := hs z
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := mesh_small hε
    obtain ⟨y,rfl⟩ := (s (n+1)).e.surjective x
    exact ⟨_,mem_range_self y,((hstep n).2.1 _ _ (had (n+1) y)).trans (hn _ le_rfl)⟩
  have surj : Surjective g := fun z => by
    change z ∈ range g
    rw [← hem.isClosed_range.closure_eq]
    exact hd z
  refine ⟨hem.isEmbedding.toHomeomorphOfSurjective surj,fun a => ?_⟩
  have hz := hr (had 0 a)
  rw [he] at hz
  exact hz
end Bing

/-- Complete, surjective case of the shrinking criterion. Only
smallness of preimages of neighborhoods is used, without properness. -/
theorem Shrinks.approx {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    [IsCompletelyMetrizableSpace A] [IsCompletelyMetrizableSpace B] {p : A → B}
    (h : Shrinks p) (hc : Continuous p) (hs : Surjective p)
    (R : Set (B × B)) (hR : ∀ b, R ∈ 𝓝 (b,b)) :
    ∃ f : A ≃ₜ B, ∀ a, (p a,f a) ∈ R := by
  let := upgradeIsCompletelyMetrizable A
  let := upgradeIsCompletelyMetrizable B
  exact Bing.metric_approx h hc hs R hR

#print axioms Bing.limit_stage
#print axioms Bing.inverse_small
#print axioms Bing.closed_embedding
#print axioms Shrinks.approx
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

