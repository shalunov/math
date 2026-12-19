module
public import Gluing
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

namespace Branch
open Polynomial

open scoped OnePoint
namespace System
variable {P : Eqn} (S : System P)
attribute [local instance] top

theorem continuous_projection : Continuous (Sigma.fst : S.Space → Sphere) := by
  refine continuous_iff_continuousAt.mpr fun p => continuousAt_iff_punctured_nhds.mpr ?_
  rw [Tendsto,S.punctured,S.germ_map]
  exact nhdsWithin_le_nhds

theorem finite_fiber (a : Sphere) :
    ((Sigma.fst : S.Space → Sphere) ⁻¹' {a}).Finite := by
  have : Finite (S.A a).Index := (S.A a).fin
  refine (finite_range (fun i : (S.A a).Index => (⟨a,i⟩ : S.Space))).subset ?_
  rintro ⟨b,i⟩ hb
  change b = a at hb
  subst b
  exact mem_range_self i

theorem closed_projection : IsClosedMap (Sigma.fst : S.Space → Sphere) := by
  intro C hc
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro a ha
  have : Finite (S.A a).Index := (S.A a).fin
  rw [← pure_sup_nhdsNE,mem_sup]
  refine ⟨ha,?_⟩
  rw [← sphere_map,mem_map]
  have h : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ i : (S.A a).Index, ∀ u : ℂ,
      u ^ (S.A a).e i = z → S.U ⟨a,i⟩ u ∉ C := by
    apply eventually_all.mpr
    intro i
    have hx : Cᶜ ∈ 𝓝 (Sigma.mk a i : S.Space) :=
      hc.isOpen_compl.mem_nhds (fun hi => ha ⟨⟨a,i⟩,hi,rfl⟩)
    rw [S.neighborhoods,full,mem_map] at hx
    obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ)
      (pow_pos hδ ((S.A a).e i)))] with z hz u hu
    apply hh
    rw [mem_ball_zero_iff]
    by_contra! hn
    have h₀ := mem_ball_zero_iff.mp hz
    rw [← hu,norm_pow] at h₀
    exact h₀.not_ge (pow_le_pow_left₀ hδ.le hn _)
  filter_upwards [h,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0:ℂ) (S.pos a))] with z h₀ hn hz
  rintro ⟨q,hq,he⟩
  obtain ⟨i,u,hu,h⟩ := S.cover a (show z ∈ disk (S.r a) from ⟨hz,hn⟩) he
  exact h₀ i u hu (h.symm ▸ hq)

theorem proper : IsProperMap (Sigma.fst : S.Space → Sphere) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨S.continuous_projection,S.closed_projection,fun a => (S.finite_fiber a).isCompact⟩

theorem compact : CompactSpace S.Space := by
  exact isCompact_univ_iff.mp (S.proper.isCompact_preimage isCompact_univ)

theorem locally_connected : LocallyConnectedSpace S.Space := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro p V hV
  rw [S.neighborhoods,full,mem_map] at hV
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (S.full_local p))
  refine ⟨S.U p '' ball 0 r,?_,(convex_ball (0:ℂ) r).isPreconnected.image _ ?_,
    image_subset_iff.mpr (hu.trans inter_subset_left)⟩
  · rw [S.neighborhoods,full]
    exact image_mem_map (ball_mem_nhds _ hr)
  · intro z hz
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt,Tendsto,S.neighborhoods]
    exact (hu hz).2.le

/-- The constructed finite projection covers the whole sphere, including
infinity. The finite values are covered by the special fibers of the atlas. -/
theorem surjective_projection : Function.Surjective (Sigma.fst : S.Space → Sphere) := by
  intro a
  suffices h : range ((↑) : ℂ → Sphere) ⊆ range (Sigma.fst : S.Space → Sphere) from
    closure_minimal h S.closed_projection.isClosed_range (OnePoint.denseRange_coe a)
  rintro _ ⟨c,rfl⟩
  have d : (spec P c).natDegree = P.natDegree := S.hm.natDegree_map _
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root (spec P c)
    (natDegree_pos_iff_degree_pos.mp (d.symm ▸ S.hd)).ne'
  obtain ⟨i,_⟩ := S.finite_root (show val P c b = 0 from hb)
  exact ⟨⟨(c : Sphere),i⟩,rfl⟩

theorem nonempty : Nonempty S.Space := by
  obtain ⟨p,_⟩ := S.surjective_projection ∞
  exact ⟨p⟩

theorem X_mer (p : S.Space) : MeromorphicAt (S.X p) 0 := by
  unfold X
  generalize p.1 = a
  cases a using OnePoint.rec with
  | infty => exact ((analyticAt_id.pow _).meromorphicAt).inv
  | coe c => exact ((analyticAt_id.pow _).meromorphicAt).add analyticAt_const.meromorphicAt

theorem Y_mer (p : S.Space) : MeromorphicAt (S.Y p) 0 := by
  have h := (S.chart p).analytic 0 (mem_of_mem_nhds (S.atCenter p))
  refine h.meromorphicAt.div ?_
  generalize p.1 = a
  cases a using OnePoint.rec with
  | infty => exact ((analyticAt_id.pow _).meromorphicAt).pow _
  | coe c => exact analyticAt_const.meromorphicAt

theorem meromorphic_t (p : S.Space) : MeromorphicAt (S.t ∘ S.U p) 0 := by
  apply (S.X_mer p).congr
  filter_upwards [S.near p] with z hz
  exact (S.values p hz).2.1.symm
theorem meromorphic_w (p : S.Space) : MeromorphicAt (S.w ∘ S.U p) 0 := by
  apply (S.Y_mer p).congr
  filter_upwards [S.near p] with z hz
  exact (S.values p hz).2.2.symm

theorem generic (p : S.Space) : Tendsto S.t (𝓝[≠] p) cofinite := by
  rw [S.punctured,germ,tendsto_map'_iff]
  have ht : Tendsto (fun z => z ^ S.degree p) (𝓝[≠] (0:ℂ)) cofinite :=
    (pow_map (S.posD p) 0).le.trans (nhdsNE_le_cofinite _)
  apply ((base_inj p.1).tendsto_cofinite.comp ht).congr'
  filter_upwards [S.near p] with z hz
  exact (S.values p hz).2.1.symm

theorem equation (p : S.Space) : ∀ᶠ q in 𝓝[≠] p, val P (S.t q) (S.w q) = 0 := by
  rw [S.punctured,germ,eventually_map]
  filter_upwards [S.near p] with z hz
  rw [(S.values p hz).2.1,(S.values p hz).2.2]
  exact S.eqXY p hz

end System

end Branch
end EAC.ResultI
end
