module

public import SKR102GaugePhysicalModes
public import SKR102GaugePhysicalPrefixFrames
public import SKR102GaugePrefixFromActualModes

@[expose] public section


noncomputable section
open Micro Set Submodule
open scoped InnerProductSpace lp
namespace SK.PhysicalRenewal.Mehl

variable {n : ℕ} {J I K : Type} [Fintype J]

/-- The true physical two positive-time heat factors, conjugated by the
same original spin half-gauge (the matter/oscillator Hamiltonian is not
changed in either of these two factors). -/
def r102GaugedPhysicalHeat (b : HilbertBasis I ℝ (R102SpinBath n J))
    (e : I→ℝ) {C : ℝ} (lo : ∀ i,-C≤e i) (v : Cube n) (h t : ℝ) :
    R102SpinBath n J →L[ℝ] R102SpinBath n J :=
  r102FilmGaugeOp v h ∘L spectralOrbit b e lo t ∘L r102FilmGaugeOp v (-h)

/-- True original gauge trace bound on every finite invariant prefix.
The two frames are the original H and the original H at the sole
rate change Γ cosh(2h). The supplied equal-domain graph facts are
exactly those of Pass18 full_heat for the unscaled and scaled rates. -/
theorem r102_original_all_prefix_trace_bound [DecidableEq I]
    (Ω g : J→ℝ) (site : J→Fin n) (V : Cube n→ℝ) (v : Cube n) (h Γ : ℝ)
    (b : HilbertBasis I ℝ (R102SpinBath n J)) (e : I→ℝ) {C : ℝ}
    (lo : ∀ i,-C≤e i) (enc : ℕ≃I)
    (a : HilbertBasis K ℝ (R102SpinBath n J)) (d : K→ℝ)
    {β t : ℝ} (hb : 0<β) (ht : t∈Icc 0 β)
    (hZ : Summable (fun j=>Real.exp (-β*d j)))
    (hMode : ∀ i, ∃ x : (r102OriginalUnperturbedSlabD Ω g site V).domain,
      (x:R102SpinBath n J)=b i ∧
      r102OriginalUnperturbedSlabD Ω g site V x -
        r102OriginalTransverseInsertion Γ (x:R102SpinBath n J)=e i • (x:R102SpinBath n J))
    (hDom : ∀ x : (r102OriginalUnperturbedSlabD Ω g site V).domain,
      ∃ z : (r102SpectralNumber a d).domain, (z:R102SpinBath n J)=x ∧
        r102SpectralNumber a d z=r102OriginalUnperturbedSlabD Ω g site V x -
          r102OriginalTransverseInsertion (Γ*Real.cosh (2*h)) (x:R102SpinBath n J)) :
    ∃ c : HilbertBasis ℕ ℝ (R102SpinBath n J), ∀ k : ℕ,
      (∑ i ∈ Finset.range (2^k),⟪r102GaugedPhysicalHeat b e lo v h t (c i),
        r102GaugedPhysicalHeat b e lo v h (β-t) (c i)⟫_ℝ)≤
        ∑' j,Real.exp (-β*d j) := by
  let D := r102OriginalUnperturbedSlabD Ω g site V
  let G := r102FilmGaugeOp (J:=J) v h
  let R := r102FilmGaugeOp (J:=J) v (-h)
  let F (i : ℕ) := G (b (enc i))
  have hRG : Function.LeftInverse R G := fun x=>by
    simpa only [G,R,neg_neg] using r102_film_gauge_cancel v (-h) x
  have hGR : Function.RightInverse R G := r102_film_gauge_cancel v h
  have hF : LinearIndependent ℝ F :=
    (b.orthonormal.linearIndependent.comp enc enc.injective).map' G.toLinearMap
      (LinearMap.ker_eq_bot.mpr hRG.injective)
  obtain ⟨c,hc⟩ := r102_gauge_adapted_prefix_basis b enc G R hRG hGR
  have fm (i : ℕ) : ∃ y : D.domain, (y:R102SpinBath n J)=F i ∧
      r102GaugedPhysicalDomainMap Ω g site V v h Γ y =
        (-e (enc i)) • (y:R102SpinBath n J) := by
    obtain ⟨x,hx,ex⟩ := hMode (enc i)
    obtain ⟨y,hy,ey⟩ := r102_gauged_physical_mode Ω g site V v h Γ (e (enc i)) x ex
    rw [hx] at hy
    exact ⟨y,hy,ey⟩
  refine ⟨c,?_⟩
  intro k
  obtain ⟨P⟩ := r102_gauge_physical_prefix_frames F c hF c.orthonormal hc k
  have DD : P.S≤D.domain := by
    rw [P.space_eq]
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨q,hq,_⟩ := fm j
    exact hq ▸ q.property
  have DA : P.S≤(r102SpectralNumber a d).domain := by
    intro w hw
    obtain ⟨z,hz,_⟩ := hDom ⟨w,DD hw⟩
    change (z:R102SpinBath n J)=w at hz
    exact hz ▸ z.property
  let L := (r102GaugedPhysicalDomainMap Ω g site V v h Γ).comp (Submodule.inclusion DD)
  let u := r102GaugedPhysicalHeat b e lo v h t
  let w := r102GaugedPhysicalHeat b e lo v h (β-t)
  let ε (i : Cube k) := -e (enc (P.enc i))
  have hL (i : Cube k) : L (P.energy i)=ε i • (P.energy i:R102SpinBath n J) := by
    obtain ⟨q,hq,he⟩ := fm (P.enc i)
    have h0 : Submodule.inclusion DD (P.energy i)=q := Subtype.ext ((P.energy_at i).trans hq.symm)
    change r102GaugedPhysicalDomainMap Ω g site V v h Γ (Submodule.inclusion DD (P.energy i))=_
    rw [h0,he,hq,P.energy_at]
  have hu (i : Cube k) : u (P.energy i:R102SpinBath n J) = Real.exp (t*ε i) • (P.energy i:R102SpinBath n J) := by
    rw [P.energy_at]
    have h0 := r102_gauged_physical_heat_mode b e lo ht.1 v h (enc (P.enc i))
    have he : -t*e (enc (P.enc i))=t*ε i := by unfold ε; ring
    rw [he] at h0
    exact h0
  have hw (i : Cube k) : w (P.energy i:R102SpinBath n J) =
      Real.exp ((β-t)*ε i) • (P.energy i:R102SpinBath n J) := by
    rw [P.energy_at]
    have h0 := r102_gauged_physical_heat_mode b e lo (sub_nonneg.mpr ht.2) v h (enc (P.enc i))
    have he : -(β-t)*e (enc (P.enc i))=(β-t)*ε i := by unfold ε; ring
    rw [he] at h0
    exact h0
  have hForm (y : P.S) : ⟪(y:R102SpinBath n J),L y⟫_ℝ =
      -⟪(y:R102SpinBath n J),r102SpectralNumber a d ⟨(y:R102SpinBath n J),DA y.property⟩⟫_ℝ := by
    let x := Submodule.inclusion DD y
    obtain ⟨z,hz,hAct⟩ := hDom x
    have hh : (⟨(y:R102SpinBath n J),DA y.property⟩:(r102SpectralNumber a d).domain)=z :=
      Subtype.ext hz.symm
    rw [hh,hAct]
    change ⟪(x:R102SpinBath n J),r102GaugedPhysicalDomainMap Ω g site V v h Γ x⟫_ℝ=_
    rw [r102_gauged_physical_domain_map_at]
    have adj := r102_marked_twisted_generator_adjoint Ω g site V v h Γ x x
    have eq := congrArg (inner ℝ (x:R102SpinBath n J))
      (r102_marked_twisted_generator_hermitian_pair Ω g site V v h Γ x)
    have hadj : ⟪(x:R102SpinBath n J),r102MarkedTwistedGenerator Ω g site V v h Γ x⟫_ℝ =
        ⟪(x:R102SpinBath n J),r102MarkedTwistedGenerator Ω g site V v (-h) Γ x⟫_ℝ := by
      calc
        _ = ⟪r102MarkedTwistedGenerator Ω g site V v h Γ x,(x:R102SpinBath n J)⟫_ℝ :=
          real_inner_comm _ _
        _ = _ := adj
    rw [inner_add_right,inner_smul_right,inner_sub_right,←hadj] at eq
    rw [inner_sub_right]
    change ⟪(x:R102SpinBath n J),r102MarkedTwistedGenerator Ω g site V v h Γ x⟫_ℝ =
      -(⟪(x:R102SpinBath n J),D x⟫_ℝ-
        ⟪(x:R102SpinBath n J),r102OriginalTransverseInsertion (Γ*Real.cosh (2*h)) (x:R102SpinBath n J)⟫_ℝ)
    linarith only [eq]
  let _ : FiniteDimensional ℝ P.S := Module.Finite.of_basis P.energy
  have hP := r102_finite_prefix_bound_from_actual_modes hb ht a d hZ P.S DA
    P.ortho P.energy L u w ε hL hu hw hForm
  have hSum : (∑ i ∈ Finset.range (2^k),⟪u (c i),w (c i)⟫_ℝ) =
      ∑ i : Cube k,⟪u (P.ortho i:R102SpinBath n J),w (P.ortho i:R102SpinBath n J)⟫_ℝ := by
    rw [←Fin.sum_univ_eq_sum_range (fun j : ℕ=>⟪u (c j),w (c j)⟫_ℝ) (2^k)]
    exact Fintype.sum_equiv P.enc.symm _ _ (fun j=>by
      simp only [P.ortho_at,Equiv.apply_symm_apply])
  exact hSum.trans_le hP

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.r102_original_all_prefix_trace_bound
