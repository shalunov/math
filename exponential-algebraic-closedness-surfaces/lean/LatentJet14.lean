module
public import SmoothPatch14
public import VerticalCatalogue14
public import JetMonotone14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo SurfaceCount SurfaceSigns Geo.VerticalPower14

/-- Include the fibre parameter as a separate latent coordinate. Linear and
polynomial vertical dependence is analytic even when its horizontal profiles
are differentiable but not known analytic. -/
def latent (A L S : ℝ → ℝ) (u : Space 2) : Space 4 := ![A (u 0),L (u 0),S (u 0),u 1]
def decode (r : ℕ) (s : Option Bool) (z : Space 4) : Space 2 := ![z 0,z 1+z 2*vert r s (z 3)]

theorem decode_an (r : ℕ) (s : Option Bool) (z : Space 4) : AnalyticAt ℝ (decode r s) z := by
  have H (i : Fin 4) : AnalyticAt ℝ (fun w : Space 4 => w i) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).analyticAt z
  apply analyticAt_pi_iff.mpr;intro i;fin_cases i
  · exact H 0
  change AnalyticAt ℝ (fun w : Space 4 => w 1+w 2*(halfOffset s + halfSlope s*w 3)^r) z
  exact (H 1).add ((H 2).mul ((analyticAt_const.add (analyticAt_const.mul (H 3))).pow r))

theorem latent_update (A L S : ℝ → ℝ) (u : Space 2) (v : ℝ) :
    latent A L S (Function.update u 1 v) = Function.update (latent A L S u) 3 v := by
  funext j;fin_cases j <;> simp [latent,Function.update]

theorem latent_mixed (h : Space 4 → ℝ) (A L S : ℝ → ℝ) (k : ℕ) :
    SurfaceSigns.mixed (h ∘ latent A L S) (List.replicate k 1) =
    (SurfaceSigns.mixed h (List.replicate k 3)) ∘ latent A L S := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext u
    simp only [List.replicate_succ,SurfaceSigns.mixed,ih,delta,Function.comp_apply,latent_update]
    rfl

/-- Joint differentiability of *every* pure vertical derivative in the
post-power square, via analyticity in the latent coordinates, not by
assuming the horizontal profile is twice differentiable. -/
theorem prepared_jet_diff {D : Set (Space 2)} {G : Space 2 → Space 2} {f : Space 2 → ℝ}
    (hG : SmoothTri G) (hin : ∀ u, twice u → G u ∈ D)
    (hlocal : ∀ v ∈ D, ∃ h : Space 2 → ℝ, AnalyticAt ℝ h v ∧ f =ᶠ[𝓝[D] v] h)
    {r : ℕ} (hr : 0 < r) (s : Option Bool) {u : Space 2} (hu : twice u) (k : ℕ) :
    DifferentiableAt ℝ (SurfaceSigns.mixed (f ∘ (G ∘ vparam r s)) (List.replicate k 1)) u := by
  obtain ⟨A,L,S,rfl,h⟩ := hG
  let γ := latent A L S
  let Φ := decode r s
  have HF : fibre A L S ∘ vparam r s = Φ ∘ γ := rfl
  rw [HF]
  have hv := hin _ (vparam_inside hr s hu)
  obtain ⟨H,ha,he⟩ := hlocal _ hv
  have dγ : DifferentiableAt ℝ γ u := by
    obtain ⟨da,dl,ds⟩ := h _ (hu 0)
    apply differentiableAt_pi.mpr;intro i;fin_cases i
    · change DifferentiableAt ℝ (A ∘ (fun z : Space 2 => z 0)) u
      exact da.comp u (coordDiff 0 u)
    · change DifferentiableAt ℝ (L ∘ (fun z : Space 2 => z 0)) u
      exact dl.comp u (coordDiff 0 u)
    · change DifferentiableAt ℝ (S ∘ (fun z : Space 2 => z 0)) u
      exact ds.comp u (coordDiff 0 u)
    exact coordDiff 1 u
  have dΦ := decode_an r s (γ u)
  have hΦ : Tendsto (Φ ∘ γ) (𝓝 u) (𝓝[D] ((Φ ∘ γ) u)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(dΦ.differentiableAt.comp u dγ).continuousAt,?_⟩
    filter_upwards [twice_open.mem_nhds hu] with z hz
    exact hin _ (vparam_inside hr s hz)
  have E := SurfaceSigns.mixed_germ (he.comp_tendsto hΦ) (List.replicate k 1)
  have analytic : AnalyticAt ℝ (H ∘ Φ) (γ u) := ha.comp (f := Φ) (g := H) dΦ
  have J := (SurfaceSigns.mixed_analytic analytic (List.replicate k 3)).differentiableAt.comp u dγ
  apply J.congr_of_eventuallyEq
  change SurfaceSigns.mixed (f ∘ (Φ ∘ γ)) (List.replicate k 1) =ᶠ[𝓝 u]
    (SurfaceSigns.mixed (H ∘ Φ) (List.replicate k 3)) ∘ γ
  rw [← latent_mixed]
  exact E
end EAC.ResultI.Count.HP.Uniform.Trace14
end
