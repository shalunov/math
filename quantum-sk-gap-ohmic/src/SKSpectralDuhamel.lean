module

public import SKSpectralGenerator
public import SKStrongDuhamelCalculus

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace SK.PhysicalRenewal.Mehl
variable {I K E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem heat_time_local {T : Type*} [TopologicalSpace T]
    (b : HilbertBasis I ℝ E) (ell : I→ℝ) {C : ℝ} (hC0 : 0≤C) (hC : ∀i,-C≤ell i)
    {d : T→ℝ} {q : T} (hd : ContinuousAt d q) :
    ∀ᶠ s in 𝓝 q, ‖spectralOrbit b ell hC (d s)‖ ≤ Real.exp ((max (d q) 0+1)*C) := by
  have hlt : d q<max (d q) 0+1 := by have := le_max_left (d q) (0:ℝ); linarith
  filter_upwards [hd.eventually (gt_mem_nhds hlt)] with s hs
  refine (realSpectralHeat_norm_le b ell hC _).trans (Real.exp_le_exp.mpr ?_)
  refine mul_le_mul_of_nonneg_right (max_le hs.le ?_) hC0
  have := le_max_right (d q) (0:ℝ)
  linarith

omit [CompleteSpace E] in
private theorem spectral_moving_continuous
    (b : HilbertBasis I ℝ E) (ell : I→ℝ) {C : ℝ} (hC0 : 0≤C) (hC : ∀i,-C≤ell i)
    {d : ℝ→ℝ} {v : ℝ→E} (hd : Continuous d) (hv : Continuous v) :
    Continuous (fun s => spectralOrbit b ell hC (d s) (v s)) := by
  rw [continuous_iff_continuousAt]
  intro q
  apply strong_eval_tendsto (heat_time_local b ell hC0 hC hd.continuousAt)
  · intro y
    exact ((spectralOrbit_continuous b ell hC0 hC y).comp hd).continuousAt
  · exact hv.continuousAt

/-- Exact Duhamel identity for two arbitrary *genuine* unbounded energy
frames sharing the original domain and differing by one bounded flip.
No semigroup/generator compatibility is assumed independently. -/
theorem spectral_perturbation_duhamel {A₀ A : E →ₗ.[ℝ] E}
    (S : SKFock.CompactRealResolvent A) (hA₀ : A₀.IsFormalAdjoint A₀)
    (hA : A.IsFormalAdjoint A) (b₀ : HilbertBasis K ℝ E) (b : HilbertBasis I ℝ E)
    (ell₀ : K→ℝ) (ell : I→ℝ)
    (hb₀ : ∀ i, ∃ x : A₀.domain, (x:E)=b₀ i ∧ A₀ x=ell₀ i • b₀ i)
    (hb : ∀ i, ∃ x : A.domain, (x:E)=b i ∧ A x=ell i • b i)
    (hdom : A.domain ≤ A₀.domain) (B : E →L[ℝ] E)
    (hact : ∀ x : A.domain, A x = A₀ ⟨x,hdom x.property⟩ + B x)
    {C₀ C β : ℝ} (hC₀0 : 0≤C₀) (hC0 : 0≤C)
    (hC₀ : ∀i,-C₀≤ell₀ i) (hC : ∀i,-C≤ell i) (hβ : 0≤β) (x : A.domain) :
    spectralOrbit b ell hC β (x:E) =
      spectralOrbit b₀ ell₀ hC₀ β (x:E) -
        ∫ s in 0..β, spectralOrbit b₀ ell₀ hC₀ (β-s) (B (spectralOrbit b ell hC s (x:E))) := by
  let U := spectralOrbit b₀ ell₀ hC₀
  let V := spectralOrbit b ell hC
  have hd : Continuous (fun s : ℝ => β-s) := continuous_const.sub continuous_id
  have hV := spectralOrbit_continuous b ell hC0 hC (x:E)
  have hVd (t : ℝ) (ht : 0<t) :
      HasDerivAt (fun s => V s (x:E)) (-(V t (A x))) t :=
    spectralOrbit_hasDerivAt_of_graph b ell hC0 hC _ _
      (actual_energy_coeff hA b ell hb x) ht
  refine duhamel_from_interaction (U:=U) (V:=V) hβ (spectralOrbit_zero b₀ ell₀ hC₀)
    (spectralOrbit_zero b ell hC _) (spectral_moving_continuous b₀ ell₀ hC₀0 hC₀ hd hV).continuousOn ?_ ?_
  · intro t ht
    obtain ⟨y,hy,hay⟩ := spectralOrbit_preserves_domain S hA b ell hb hC t x
    let y₀ : A₀.domain := ⟨y,hdom y.property⟩
    have hrel : V t (A x) = A₀ y₀ + B (V t (x:E)) := by
      rw [←hay,hact,←hy]
    have hvd := hVd t ht.1
    rw [hrel] at hvd
    have hdu := spectralOrbit_hasDerivAt_of_graph b₀ ell₀ hC₀0 hC₀ (y₀:E) (A₀ y₀)
      (actual_energy_coeff hA₀ b₀ ell₀ hb₀ y₀) (sub_pos.mpr ht.2)
    have hclock : HasDerivAt (fun s : ℝ => β-s) (-1) t := by
      exact (hasDerivAt_id t).const_sub β
    have hf := hdu.scomp t hclock
    have hfixed : HasDerivAt (fun s => U (β-s) (V t (x:E))) (U (β-t) (A₀ y₀)) t := by
      have hy₀ : (y₀:E)=V t (x:E) := hy
      simpa only [Function.comp_def,neg_smul,one_smul,neg_neg,hy₀] using hf
    apply interaction_picture_derivative (H₀V:=A₀ y₀)
      (eventually_nhdsWithin_of_eventually_nhds (heat_time_local b₀ ell₀ hC₀0 hC₀ hd.continuousAt)) ?_ hvd hfixed
    intro q
    exact (((spectralOrbit_continuous b₀ ell₀ hC₀0 hC₀ q).comp hd).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  · exact (spectral_moving_continuous b₀ ell₀ hC₀0 hC₀ hd (B.continuous.comp hV)).intervalIntegrable _ _

#print axioms spectral_perturbation_duhamel
end SK.PhysicalRenewal.Mehl
