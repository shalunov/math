module

public import SKR102ActualMarkedPairModulus
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Order.Filter.Ultrafilter.Defs

@[expose] public section


noncomputable section
open Filter Set Topology
namespace SK

/-- A bounded pair family with an asymptotic common modulus has a
continuous uniform subsequential limit. The finite members need not
already be continuous.  It applies to actual jump-path reads before
time regularity of the limit is known. -/
theorem r102_asymptotic_uniform_compact {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (f : ℕ→X→ℝ) (hb : ∀ n x, |f n x|≤1)
    (hm : ∀ ε>0,∃ δ>0,∀ᶠ n in atTop,∀ x y : X,dist x y<δ→|f n x-f n y|≤ε) :
    ∃ φ : ℕ→ℕ,Tendsto φ atTop atTop ∧ ∃ g : C(X,ℝ),
      TendstoUniformly (fun k=>f (φ k)) g atTop := by
  let L := Ultrafilter.of (atTop : Filter ℕ)
  let Ψ : ℕ→(X→Set.Icc (-1:ℝ) 1) := fun n x=>⟨f n x,abs_le.mp (hb n x)⟩
  let _ : CompactSpace (Icc (-1:ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hC : IsCompact (Set.univ : Set (X→Icc (-1:ℝ) 1)) := isCompact_univ
  obtain ⟨v,_,hv⟩ := hC.ultrafilter_le_nhds (L.map Ψ) (by rw [principal_univ]; exact le_top)
  have hv' : Tendsto Ψ (↑L : Filter ℕ) (𝓝 v) := by
    rwa [Ultrafilter.coe_map] at hv
  let y := fun x=> (v x:ℝ)
  have hy (x : X) : Tendsto (fun n=>f n x) (↑L : Filter ℕ) (𝓝 (y x)) :=
    (continuous_subtype_val.tendsto _).comp ((tendsto_pi_nhds.mp hv') x)
  have pass (ε : ℝ) (hε : 0<ε) :
      ∃ δ>0,(∀ x y' : X,dist x y'<δ→|y x-y y'|≤ε) ∧
        (∀ᶠ n in (↑L : Filter ℕ),∀ x y' : X,dist x y'<δ→|f n x-f n y'|≤ε) := by
    obtain ⟨δ,hδ,hl⟩ := hm ε hε
    have q := hl.filter_mono (Ultrafilter.of_le atTop : (↑L : Filter ℕ)≤atTop)
    refine ⟨δ,hδ,?_,q⟩
    intro x z hdist
    exact le_of_tendsto ((hy x).sub (hy z)).abs (q.mono (fun _ h=>h x z hdist))
  have dy : Continuous y := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨δ,hδ,hc,_⟩ := pass (ε/2) (half_pos hε)
    refine ⟨δ,hδ,fun z hdist=>?_⟩
    rw [Real.dist_eq]
    exact (hc z x hdist).trans_lt (half_lt_self hε)
  have uni (ε : ℝ) (hε : 0<ε) :
      ∀ᶠ n in (↑L : Filter ℕ),∀ x : X,dist (f n x) (y x)<ε := by
    obtain ⟨δ,hδ,hc,hl⟩ := pass (ε/4) (by positivity)
    obtain ⟨A,hA⟩ := (isCompact_univ : IsCompact (univ:Set X)).elim_finite_subcover
      (fun x : X=>Metric.ball x δ) (fun _=>Metric.isOpen_ball)
      (fun x _=>mem_iUnion.mpr ⟨x,Metric.mem_ball_self hδ⟩)
    have hV : ∀ᶠ n in (↑L : Filter ℕ),∀ x∈A,dist (f n x) (y x)<ε/4 := by
      rw [Filter.eventually_all_finset]
      intro x _
      exact (hy x).eventually (Metric.ball_mem_nhds _ (by positivity : 0<ε/4))
    filter_upwards [hl,hV] with n hn hVn
    intro x
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hA (mem_univ x))
    have d1 := hn x z hxz
    have d2 := hc z x (by rwa [dist_comm])
    have d3 := hVn z hz
    rw [Real.dist_eq] at d3 ⊢
    have ab := abs_sub_le (f n x) (f n z) (y x)
    have bc := abs_sub_le (f n z) (y z) (y x)
    linarith
  have ev (k : ℕ) :
      ∃ n : ℕ,k≤n ∧ ∀ x : X, dist (f n x) (y x)<1/((k:ℝ)+1) := by
    have nge : ∀ᶠ n in (↑L : Filter ℕ), k≤n :=
      (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le atTop : (↑L : Filter ℕ)≤atTop)
    exact (nge.and (uni (1/((k:ℝ)+1)) (by positivity))).exists
  choose φ hφ hdist using ev
  refine ⟨φ,tendsto_atTop.mpr (fun k=>(eventually_ge_atTop k).mono (fun n hn=>hn.trans (hφ n))),
    ⟨y,dy⟩,?_⟩
  rw [←tendstoUniformlyOn_univ,Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε)] with k hk
  intro x _
  rw [dist_comm]
  exact (hdist k x).trans hk

#print axioms SK.r102_asymptotic_uniform_compact
end SK

