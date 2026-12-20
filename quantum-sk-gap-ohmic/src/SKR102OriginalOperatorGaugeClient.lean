module

public import SKR102GaugeOriginalPrefixAssembly
public import SKR102RootedGaugeTraceBound
public import SKSpectralHeatSplit

@[expose] public section


noncomputable section
open Micro Set
open scoped InnerProductSpace ENNReal
namespace SK.PhysicalRenewal.Mehl

variable {n : ℕ} {J I K : Type} [Fintype J]

/-- The actual rooted two-tag operator trace inequality, on the true full
finite-mode particle space, prior to any normalized path identification.
This uses the original common Hamiltonian domain and two actual energy
frames, not an assumed staticity or stationarity statement. -/
theorem r102_original_rooted_tagged_operator_trace_le [DecidableEq I]
    (Ω g : J→ℝ) (site : J→Fin n) (V : Cube n→ℝ) (v : Cube n) (h Γ : ℝ)
    (b : HilbertBasis I ℝ (R102SpinBath n J)) (e : I→ℝ) {C : ℝ}
    (lo : ∀ i,-C≤e i) (enc : ℕ≃I)
    (a : HilbertBasis K ℝ (R102SpinBath n J)) (d : K→ℝ)
    {β t : ℝ} (ht : 0<t) (ht' : t<β)
    (hTr : ∀ t,0<t → Summable (fun j=>Real.exp (-t*e j)))
    (hZ : Summable (fun j=>Real.exp (-β*d j)))
    (hMode : ∀ i, ∃ x : (r102OriginalUnperturbedSlabD Ω g site V).domain,
      (x:R102SpinBath n J)=b i ∧
      r102OriginalUnperturbedSlabD Ω g site V x -
        r102OriginalTransverseInsertion Γ (x:R102SpinBath n J)=e i • (x:R102SpinBath n J))
    (hDom : ∀ x : (r102OriginalUnperturbedSlabD Ω g site V).domain,
      ∃ z : (r102SpectralNumber a d).domain, (z:R102SpinBath n J)=x ∧
        r102SpectralNumber a d z=r102OriginalUnperturbedSlabD Ω g site V x -
          r102OriginalTransverseInsertion (Γ*Real.cosh (2*h)) (x:R102SpinBath n J)) :
    let R := r102CommonSpinOccupationBasis (n:=n) (J:=J)
    let U := spectralOrbit b e lo t
    let T := spectralOrbit b e lo (β-t)
    (∑' i,⟪R i,T (r102FilmGaugeOp v (-(2*h)) (U (r102FilmGaugeOp v (2*h) (R i))))⟫_ℝ) ≤
      ∑' j,Real.exp (-β*d j) := by
  intro R U T
  let G := r102FilmGaugeOp (J:=J) v h
  let H := r102FilmGaugeOp (J:=J) v (-h)
  obtain ⟨c,hPrefix⟩ := r102_original_all_prefix_trace_bound Ω g site V v h Γ b e lo enc a d
    (ht.trans ht') ⟨ht.le,ht'.le⟩ hZ hMode hDom
  have hs (r : ℝ) (hr : 0<r) : hsMass c (spectralOrbit b e lo r)≠⊤ := by
    unfold spectralOrbit
    rw [realSpectralHeat_basis_mass,max_eq_left hr.le,
      ←ENNReal.ofReal_tsum_of_nonneg (fun _=>(Real.exp_pos _).le) (hTr _ (add_pos hr hr))]
    exact ENNReal.ofReal_ne_top
  have bound := SK.r102_rooted_tagged_numerator_le_of_actual_prefixes c R U T G H
    (hs t ht) (hs (β-t) (sub_pos.mpr ht'))
    (realSpectralHeat_symmetric b e lo (le_max_right t 0))
    (r102_film_gauge_selfAdjoint v h).isSymmetric (r102_film_gauge_selfAdjoint v (-h)).isSymmetric
    hPrefix
  have hp (x : R102SpinBath n J) : G (G x)=r102FilmGaugeOp v (2*h) x := by
    have he : h+h=2*h := by ring
    have z := congrArg (fun A : R102SpinBath n J→L[ℝ] R102SpinBath n J=>A x)
      (r102_film_gauge_comp v h h)
    simpa only [ContinuousLinearMap.comp_apply,he] using z
  have hq (x : R102SpinBath n J) : H (H x)=r102FilmGaugeOp v (-(2*h)) x := by
    have he : -h+-h=-(2*h) := by ring
    have z := congrArg (fun A : R102SpinBath n J→L[ℝ] R102SpinBath n J=>A x)
      (r102_film_gauge_comp v (-h) (-h))
    simpa only [ContinuousLinearMap.comp_apply,he] using z
  simpa only [hp,hq] using bound

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.r102_original_rooted_tagged_operator_trace_le
