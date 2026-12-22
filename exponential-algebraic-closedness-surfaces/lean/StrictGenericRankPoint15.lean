module
public import StrictConstantRankArc15
public import StrictGenericPrincipal15
@[expose] public section
noncomputable section
open Set Filter Topology Module Metric
namespace EAC.ResultI.StrictCone
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- Simultaneous nonvanishing propagates from one test point to a dense
set everywhere on a connected analytic patch, also for countably many tests. -/
theorem analytic_open_dense {B : Set E} (op : IsOpen B) (con : IsPreconnected B) {x : E}
    (hx : x∈B) {J : Type} [Countable J] (a : J → E → ℂ) (an : ∀ j, AnalyticOnNhd ℂ (a j) B)
    (good : ∀ j,a j x ≠0) : Dense {v : B | ∀ j,a j v.val ≠0} := by
  letI : BaireSpace B := op.baireSpace
  let U (j:J) := {v : B | a j v.val ≠ 0}
  have uo (j) : IsOpen (U j) := isOpen_ne_fun
    (continuousOn_iff_continuous_domRestrict.mp (an j).continuousOn) continuous_const
  have ud (j) : Dense (U j) := by
    apply dense_iff_inter_open.mpr
    intro T ht ht'
    obtain ⟨v,hv⟩ := ht'
    by_contra! empty
    have eq : a j =ᶠ[𝓝 v.val] fun _=>0 := by
      filter_upwards [(op.isOpenMap_subtype_val _ ht).mem_nhds ⟨v,hv,rfl⟩] with y hy
      obtain ⟨z,hz,rfl⟩ := hy
      by_contra hn
      exact (Set.notMem_empty z) (empty ▸ (show z∈T ∩ U j from ⟨hz,hn⟩))
    exact good j ((an j).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const con v.2 eq hx)
  apply (dense_iInter_of_isOpen uo ud).mono
  exact fun v hv j => mem_iInter.mp hv j

/-- A point of locally maximal complex differential rank can be chosen
inside a countable intersection of analytic nonvanishing opens. -/
theorem generic_maximal_rank {B : Set E} (op : IsOpen B) (con : IsPreconnected B) {x : E}
    (hx : x∈B) {J : Type} [Countable J] (a : J → E → ℂ) (an : ∀ j,AnalyticOnNhd ℂ (a j) B)
    (good : ∀ j,a j x≠0) (f : E → F) (hf : AnalyticOnNhd ℂ f B) :
    ∃ p∈B,(∀j,a j p≠0) ∧ ∀ᶠ z in 𝓝 p,linearRank (fderiv ℂ f z) ≤ linearRank (fderiv ℂ f p) := by
  classical
  let P (k:ℕ) := ∃v∈B,linearRank (fderiv ℂ f v)=k
  have ht (v:E) : linearRank (fderiv ℂ f v) ≤ finrank ℂ E := (fderiv ℂ f v).toLinearMap.finrank_range_le
  have leaf : P (linearRank (fderiv ℂ f x)) := ⟨x,hx,rfl⟩
  obtain ⟨u,hu,he⟩ := Nat.findGreatest_spec (ht x) leaf
  have ub (v) (hv:v∈B) : linearRank (fderiv ℂ f v) ≤ linearRank (fderiv ℂ f u) := by
    rw [he]; exact Nat.le_findGreatest (ht v) ⟨v,hv,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,_,low⟩ := analytic_rank_coordinates (hf u hu)
  obtain ⟨δ,hd,inside⟩ := Metric.mem_nhds_iff.mp ((show ∀ᶠ z in 𝓝 u,z∈B from op.mem_nhds hu).and low)
  let V := (Subtype.val : B → E) ⁻¹' ball u δ
  have ov : IsOpen V := isOpen_ball.preimage continuous_subtype_val
  have nv : V.Nonempty := ⟨⟨u,hu⟩,mem_ball_self hd⟩
  obtain ⟨p,hp,ok⟩ := dense_iff_inter_open.mp (analytic_open_dense op con hx a an good) V ov nv
  refine ⟨p,p.2,ok,(show ∀ᶠ z in 𝓝 p.val,z∈B from op.mem_nhds p.2).mono fun z hz=>(ub z hz).trans (inside hp).2⟩

end EAC.ResultI.StrictCone
end
