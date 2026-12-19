module
public import Uniformizers
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

namespace Branch
open Polynomial

open scoped OnePoint
variable {P : Eqn}

theorem punctured_map {f : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ f z)
    (hn : ∀ᶠ x in 𝓝[≠] z, f x ≠ f z) :
    Filter.map f (𝓝[≠] z) = 𝓝[≠] f z := by
  have h : Filter.map f (𝓝 z) = 𝓝 (f z) :=
    le_antisymm ha.continuousAt (ha.eventually_constant_or_nhds_le_map_nhds.resolve_left
      (fun he => (hn.and (he.filter_mono nhdsWithin_le_nhds)).exists.elim (fun _ h => h.1 h.2)))
  apply le_antisymm
  · exact le_inf (by rw [← h]; exact map_mono nhdsWithin_le_nhds)
      (le_principal_iff.mpr (mem_map.mpr hn))
  rw [nhdsWithin,← h,← Filter.map_inf_principal_preimage]
  exact map_mono (nhdsWithin_mono z (fun _ hx he => hx (congrArg f (show _ = z from he))))

theorem pow_map {e : ℕ} (he : 0 < e) (z : ℂ) :
    Filter.map (fun x => x ^ e) (𝓝[≠] z) = 𝓝[≠] (z ^ e) := by
  refine punctured_map (f := fun x => x ^ e) (analyticAt_id.pow _) ?_
  have h := finite_setOfPred_isRoot (X_pow_sub_C_ne_zero he (z ^ e))
  filter_upwards [nhdsNE_le_cofinite z h.compl_mem_cofinite] with x hx
  exact fun he => hx (by simp [Polynomial.IsRoot,he])

theorem base_map (a : Sphere) {z : ℂ} (hz : z ≠ 0) :
    Filter.map (base a) (𝓝[≠] z) = 𝓝[≠] (base a z) := by
  refine punctured_map ?_ ?_
  · cases a using OnePoint.rec with
    | infty => exact analyticAt_id.inv hz
    | coe c => exact analyticAt_id.add analyticAt_const
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => hx (base_inj a h)

theorem sphere_map (a : Sphere) :
    Filter.map (fun z => (base a z : Sphere)) (𝓝[≠] 0) = 𝓝[≠] a := by
  cases a using OnePoint.rec with
  | infty =>
    rw [OnePoint.nhdsNE_infty_eq,coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact,
      ← Filter.inv_nhdsNE_zero]
    exact (Filter.map_map (m := (Inv.inv : ℂ → ℂ)) (m' := (OnePoint.some : ℂ → Sphere))).symm
  | coe c =>
    have h : Filter.map (fun z => z+c) (𝓝[≠] (0:ℂ)) = 𝓝[≠] c := by
      simp
    rw [OnePoint.nhdsWithin_coe,show (OnePoint.some : ℂ → Sphere) ⁻¹' {(c : Sphere)}ᶜ = {c}ᶜ by
      ext; simp,← h,Filter.map_map]
    rfl

namespace System
variable (S : System P)

def germ (p : S.Space) : Filter S.Space := Filter.map (S.U p) (𝓝[≠] 0)
theorem germ_map (p : S.Space) :
    Filter.map Sigma.fst (S.germ p) = 𝓝[≠] p.1 := by
  have hp := pow_map (S.posD p) 0
  rw [zero_pow (S.posD p).ne'] at hp
  rw [germ,Filter.map_map,← sphere_map]
  conv_rhs => rw [← hp,Filter.map_map]
  exact Filter.map_congr ((eventually_mem_set.mpr (S.near p)).mono fun _ h => (S.values p h).1)

theorem Y_cont (p : S.Space) {z : ℂ} (h : z ∈ S.good p) :
    ContinuousAt (S.Y p) z := by
  have hb := ((S.chart p).analytic z h.1).continuousAt
  refine hb.div ?_ (scale_nz P p.1 h.2)
  generalize p.1 = a
  cases a using OnePoint.rec with
  | infty => exact (continuousAt_id.pow _).pow _
  | coe c => exact continuousAt_const

theorem overlap_criterion {q : S.Space} (hq : q.1 = (S.t q : Sphere)) (hr : Regular P (S.t q))
    {F : Filter S.Space}
    (h₁ : Filter.map S.t F = 𝓝[≠] S.t q) (h₂ : Tendsto S.w F (𝓝 (S.w q)))
    (h₃ : ∀ᶠ y in F, y.1 = (S.t y : Sphere)) : F = S.germ q := by
  have hv : Filter.map S.t (S.germ q) = 𝓝[≠] S.t q := by
    have he := S.germ_map q
    rw [hq,OnePoint.nhdsWithin_coe] at he
    rw [show (OnePoint.some : ℂ → Sphere) ⁻¹' {(S.t q : Sphere)}ᶜ = {S.t q}ᶜ by ext; simp] at he
    let j := fun a : Sphere => a.elim (0:ℂ) id
    change Filter.map (j ∘ Sigma.fst) (S.germ q) = _
    rw [← Filter.map_map,he,Filter.map_map]
    exact Filter.map_id
  have hw : Tendsto S.w (S.germ q) (𝓝 (S.w q)) := by
    rw [germ,tendsto_map'_iff]
    have hc := ((S.chart q).analytic 0 (mem_of_mem_nhds (S.atCenter q))).continuousAt
    apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [S.near q] with z hz
    rw [Function.comp_apply,(S.values q hz).2.2,Y,hq]
    exact (div_one _).symm
  have hs : ∀ᶠ y in S.germ q, y.1 = (S.t y : Sphere) := by
    rw [germ,eventually_map]
    filter_upwards [S.near q] with z hz
    rw [(S.values q hz).2.1,(S.values q hz).1]
  obtain ⟨ε,hε,hu⟩ := Metric.mem_nhds_iff.mp (unique_local (hr _ (S.ordinary q hq)))
  let D := {y : S.Space | y.1 = (S.t y : Sphere) ∧ Regular P (S.t y) ∧
    dist (S.t y) (S.t q) < ε ∧ dist (S.w y) (S.w q) < ε}
  have key (G : Filter S.Space) (ht : Filter.map S.t G = 𝓝[≠] S.t q)
      (hw : Tendsto S.w G (𝓝 (S.w q))) (hs : ∀ᶠ y in G, y.1 = (S.t y : Sphere)) : D ∈ G := by
    have ht' : Tendsto S.t G (𝓝[≠] S.t q) := ht.le
    have hg : ∀ᶠ v in 𝓝[≠] S.t q, Regular P v := by
      rw [← show Filter.map (fun z => z + S.t q) (𝓝[≠] (0:ℂ)) = 𝓝[≠] S.t q by
        simp]
      rw [eventually_map]
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds _ (S.pos (S.t q)))] with z hz hz'
      exact S.reg (S.t q) z ⟨hz',hz⟩
    filter_upwards [hs,ht'.eventually hg,(ht'.mono_right nhdsWithin_le_nhds)
      (ball_mem_nhds _ hε),hw (ball_mem_nhds _ hε)] with y hy hreg hy' hy''
    exact ⟨hy,hreg,hy',hy''⟩
  apply (map_eq_map_iff_of_injOn (key F h₁ h₂ h₃) (key _ hv hw hs) ?_).mp (h₁.trans hv.symm)
  intro u hu' v hv' he
  apply S.identify hu'.2.1 hu'.1 (hv'.1.trans (congrArg OnePoint.some he.symm))
  have hmem : (S.t u,S.w u,S.w v) ∈ ball (S.t q,S.w q,S.w q) ε :=
    max_lt hu'.2.2.1 (max_lt hu'.2.2.2 hv'.2.2.2)
  exact hu hmem (S.ordinary u hu'.1) (by change val P (S.t u) (S.w v) = 0; rw [he]; exact S.ordinary v hv'.1)
end System

namespace System
variable (S : System P)

/-- The full overlap identity off the center. Only regularity at the
image of the nonzero parameter is invoked. -/
theorem overlap (p : S.Space) {z : ℂ} (hz : z ∈ S.good p) :
    Filter.map (S.U p) (𝓝[≠] z) = S.germ (S.U p z) := by
  obtain ⟨h₀,h₁,h₂⟩ := S.values p hz
  have ht := ((S.isOpen_good p).mem_nhds hz)
  refine S.overlap_criterion (by rw [h₁,h₀]) (by rw [h₁]; exact S.regular_at p hz) ?_ ?_ ?_
  · have hx : S.t ∘ S.U p =ᶠ[𝓝[≠] z] S.X p :=
      (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds ht)).mono fun _ h => (S.values p h).2.1
    rw [Filter.map_map,Filter.map_congr hx,h₁]
    change Filter.map (base p.1 ∘ fun x => x ^ S.degree p) _ = _
    rw [← Filter.map_map,pow_map (S.posD p),base_map p.1 hz.2]
    rfl
  · rw [h₂,tendsto_map'_iff]
    apply ((S.Y_cont p hz).tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds ht] with x hx
    exact (S.values p hx).2.2.symm
  · rw [eventually_map]
    filter_upwards [mem_nhdsWithin_of_mem_nhds ht] with x hx
    rw [(S.values p hx).2.1,(S.values p hx).1]

def full (p : S.Space) : Filter S.Space := Filter.map (S.U p) (𝓝 0)
theorem full_eq (p : S.Space) : S.full p = pure p ⊔ S.germ p := by
  rw [full,← pure_sup_nhdsNE,Filter.map_sup,Filter.map_pure,S.center]
  rfl

theorem full_local (p : S.Space) : ∀ᶠ z in 𝓝 (0:ℂ),
    Filter.map (S.U p) (𝓝 z) = S.full (S.U p z) := by
  filter_upwards [S.atCenter p] with z hz
  by_cases h : z = 0
  · rw [h,S.center]; rfl
  have he := S.overlap p (show z ∈ S.good p from ⟨hz,pow_ne_zero _ h⟩)
  rw [S.full_eq,← pure_sup_nhdsNE,Filter.map_sup,Filter.map_pure,he]

@[instance_reducible] def topology : TopologicalSpace S.Space := TopologicalSpace.mkOfNhds S.full
local instance top (S : System P) : TopologicalSpace S.Space := S.topology

theorem neighborhoods (p : S.Space) : 𝓝 p = S.full p := by
  refine TopologicalSpace.nhds_mkOfNhds _ _ (fun x => by rw [S.full_eq]; exact le_sup_left) ?_
  intro x s hs
  change S.U x ⁻¹' s ∈ 𝓝 0 at hs
  change ∀ᶠ z in 𝓝 (0:ℂ), s ∈ S.full (S.U x z)
  filter_upwards [S.full_local x,eventually_eventually_nhds.mpr hs] with z hz he
  rw [← hz]
  exact he

theorem punctured (p : S.Space) : 𝓝[≠] p = S.germ p := by
  rw [nhdsWithin,S.neighborhoods,S.full_eq,inf_sup_right]
  have h : {p}ᶜ ∈ S.germ p := by
    have hh : {p.1}ᶜ ∈ Filter.map Sigma.fst (S.germ p) := by
      rw [S.germ_map]; exact self_mem_nhdsWithin
    exact mem_of_superset (mem_map.mp hh) (fun q h he => h (congrArg Sigma.fst (show q = p from he)))
  rw [inf_eq_left.mpr (le_principal_iff.mpr h)]
  simp
  intro s _
  apply mem_of_superset (inter_mem (mem_inf_of_left (show {p} ∈ pure p by exact mem_singleton _))
    (mem_inf_of_right (mem_principal_self {p}ᶜ)))
  exact fun _ hx => (hx.2 hx.1).elim

theorem t1 : T1Space S.Space := by
  constructor
  intro x
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [S.neighborhoods,S.full_eq]
  refine mem_sup.mpr ⟨hy,?_⟩
  have hf : ∀ᶠ v in Filter.map Sigma.fst (S.germ y), v ≠ x.1 := by
    rw [S.germ_map]
    exact nhdsNE_le_cofinite y.1 (finite_singleton x.1).compl_mem_cofinite
  filter_upwards [eventually_map.mp hf] with v h
  exact fun he => h (congrArg Sigma.fst (show v = x from he))

def parameters : Parameters S.Space where
  u := S.U
  center := S.center
  localMap p := by
    filter_upwards [S.atCenter p] with z hz
    rw [S.punctured]
    by_cases h : z = 0
    · rw [h,S.center]; rfl
    · exact S.overlap p (show z ∈ S.good p from ⟨hz,pow_ne_zero _ h⟩)
end System

end Branch
end EAC.ResultI
end
