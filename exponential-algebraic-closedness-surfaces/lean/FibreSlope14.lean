module
public import CutCatalogue14
public import VerticalPower14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo SurfaceCount SurfaceSigns

/-- A bounded affine fibre on a doubled interval cannot have a large slope.
In particular no derivative bound on the horizontal boundary functions is needed. -/
theorem fibre_slope_bdd {B : ℕ} {D : Set (Space 2)} {G : Space 2 → Space 2} {f : Space 2 → ℝ}
    (hG : Triangular G) (hin : ∀ u, twice u → G u ∈ D)
    (hb : ∀ v ∈ D, inBox v)
    (hlocal : ∀ v ∈ D, ∃ h : Space 2 → ℝ, DifferentiableAt ℝ h v ∧ f =ᶠ[𝓝[D] v] h ∧ |SurfaceSigns.part h v 1| ≤ B)
    {a t : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) (ht : t ∈ Ioo (0:ℝ) 2) :
    |deriv (fun y => f (G ![a,y])) t| ≤ 2*B := by
  obtain ⟨A,L,S,rfl⟩ := hG
  let γ : ℝ → Space 2 := fun y => fibre A L S ![a,y]
  have hb1 := abs_le.mp (hb _ (hin _ (twice_vec ha (by norm_num : (1/2:ℝ) ∈ Ioo 0 2))) 1)
  have hb3 := abs_le.mp (hb _ (hin _ (twice_vec ha (by norm_num : (3/2:ℝ) ∈ Ioo 0 2))) 1)
  change -1 ≤ L a+S a*(1/2) ∧ L a+S a*(1/2) ≤ 1 at hb1
  change -1 ≤ L a+S a*(3/2) ∧ L a+S a*(3/2) ≤ 1 at hb3
  have hub : |S a| ≤ 2 := abs_le.mpr ⟨by linarith [hb1.2,hb3.1],by linarith [hb1.1,hb3.2]⟩
  obtain ⟨h,hh,eqg,hs⟩ := hlocal _ (hin _ (twice_vec ha ht))
  have der : HasDerivAt γ ((S a) • SurfaceSigns.axis 1) t := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · change HasDerivAt (fun _ : ℝ => A a) _ t
      simpa [SurfaceSigns.axis,Pi.single_apply] using hasDerivAt_const t (A a)
    change HasDerivAt (fun y : ℝ => L a+S a*y) _ t
    simpa [SurfaceSigns.axis,Pi.single_apply] using ((hasDerivAt_id' t).const_mul (S a)).const_add (L a)
  have hinto : Tendsto γ (𝓝 t) (𝓝[D] (γ t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨der.continuousAt,?_⟩
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact hin _ (twice_vec ha hy)
  have he := hh.hasFDerivAt.comp_hasDerivAt (f := γ) t der
  change |deriv (f ∘ γ) t| ≤ 2*(B:ℝ)
  rw [(eqg.comp_tendsto hinto).deriv_eq,he.deriv,map_smul,smul_eq_mul,abs_mul]
  change |S a| * |SurfaceSigns.part h (γ t) 1| ≤ 2*(B:ℝ)
  exact mul_le_mul hub hs (abs_nonneg _) (by norm_num)
theorem fibre_slope_diff {D : Set (Space 2)} {G : Space 2 → Space 2} {f : Space 2 → ℝ}
    (hG : Triangular G) (hin : ∀ u, twice u → G u ∈ D)
    (hb : ∀ v ∈ D, inBox v)
    (hlocal : ∀ v ∈ D, ∃ h : Space 2 → ℝ, DifferentiableAt ℝ h v ∧ f =ᶠ[𝓝[D] v] h ∧ |SurfaceSigns.part h v 1| ≤ 1)
    {a t : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) (ht : t ∈ Ioo (0:ℝ) 2) :
    |deriv (fun y => f (G ![a,y])) t| ≤ 2 := by simpa using fibre_slope_bdd (B := 1) hG hin hb (by simpa using hlocal) ha ht
theorem fibre_slope {D : Set (Space 2)} {G : Space 2 → Space 2} {f : Space 2 → ℝ}
    (hG : Triangular G) (hin : ∀ u, twice u → G u ∈ D)
    (hb : ∀ v ∈ D, inBox v)
    (hlocal : ∀ v ∈ D, ∃ h : Space 2 → ℝ, AnalyticAt ℝ h v ∧ f =ᶠ[𝓝[D] v] h ∧ |SurfaceSigns.part h v 1| ≤ 1)
    {a t : ℝ} (ha : a ∈ Ioo (0:ℝ) 2) (ht : t ∈ Ioo (0:ℝ) 2) :
    |deriv (fun y => f (G ![a,y])) t| ≤ 2 := by
  apply fibre_slope_diff hG hin hb _ ha ht
  intro v hv
  obtain ⟨h,a,e,d⟩ := hlocal v hv
  exact ⟨h,a.differentiableAt,e,d⟩
end EAC.ResultI.Count.HP.Uniform.Trace14
end
