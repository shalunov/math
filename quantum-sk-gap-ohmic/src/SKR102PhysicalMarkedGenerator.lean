module

public import SKR102PhysicalMarkedGaugeDomain

@[expose] public section


noncomputable section
open Micro
open scoped InnerProductSpace lp
namespace SK.PhysicalRenewal.Mehl

variable {n : ℕ} {J : Type*} [Fintype J]

omit [Fintype J] in
theorem r102_film_gauge_cancel (v : Cube n) (h : ℝ) (u : R102SpinBath n J) :
    r102FilmGaugeOp v h (r102FilmGaugeOp v (-h) u)=u := by
  have p := congrArg (fun f : R102SpinBath n J →L[ℝ] R102SpinBath n J =>f u)
    (r102_film_gauge_comp (J:=J) v h (-h))
  simpa only [ContinuousLinearMap.comp_apply,add_neg_cancel,r102_film_gauge_zero,
    ContinuousLinearMap.id_apply] using p

/-- The two opposite gauges applied to the true unbounded generator. D
is the common actual oscillator and spin-diagonal graph. -/
def r102MarkedTwistedGenerator (Ω g : J→ℝ) (site : J→Fin n)
    (E : Cube n→ℝ) (v : Cube n) (h Γ : ℝ)
    (u : (r102OriginalUnperturbedSlabD Ω g site E).domain) : R102SpinBath n J :=
  r102FilmGaugeOp v h (r102OriginalTransverseInsertion Γ
    (r102FilmGaugeOp v (-h) (u:R102SpinBath n J))) -
    r102OriginalUnperturbedSlabD Ω g site E u

theorem r102_marked_twisted_generator_exact (Ω g : J→ℝ) (site : J→Fin n)
    (E : Cube n→ℝ) (v : Cube n) (h Γ : ℝ)
    (u : (r102OriginalUnperturbedSlabD Ω g site E).domain) :
    ∃ u' : (r102OriginalUnperturbedSlabD Ω g site E).domain,
      (u':R102SpinBath n J)=r102FilmGaugeOp v (-h) (u:R102SpinBath n J) ∧
      r102MarkedTwistedGenerator Ω g site E v h Γ u =
        r102FilmGaugeOp v h (r102OriginalTransverseInsertion Γ (u':R102SpinBath n J) -
          r102OriginalUnperturbedSlabD Ω g site E u') := by
  obtain ⟨u',hu',d⟩ := r102_film_gauge_unperturbed_graph Ω g site E v (-h) u
  refine ⟨u',hu',?_⟩
  rw [r102MarkedTwistedGenerator,map_sub,hu',d,r102_film_gauge_cancel]

theorem r102_marked_twisted_generator_adjoint (Ω g : J→ℝ) (site : J→Fin n)
    (E : Cube n→ℝ) (v : Cube n) (h Γ : ℝ)
    (u w : (r102OriginalUnperturbedSlabD Ω g site E).domain) :
    ⟪r102MarkedTwistedGenerator Ω g site E v h Γ u,(w:R102SpinBath n J)⟫_ℝ =
      ⟪(u:R102SpinBath n J),r102MarkedTwistedGenerator Ω g site E v (-h) Γ w⟫_ℝ := by
  have hg (c : ℝ) := (r102_film_gauge_selfAdjoint (J:=J) v c).isSymmetric
  have hΓ := (r102_original_transverse_insertion_selfAdjoint (n:=n) (J:=J) Γ).isSymmetric
  have hd := r102_spectral_number_symmetric (r102OriginalUnperturbedSlabBasis Ω g site)
    (r102OriginalUnperturbedSlabEnergy Ω g E) u w
  have hs : inner ℝ (r102FilmGaugeOp v h (r102OriginalTransverseInsertion Γ
      (r102FilmGaugeOp v (-h) (u:R102SpinBath n J)))) (w:R102SpinBath n J) =
      inner ℝ (u:R102SpinBath n J) (r102FilmGaugeOp v (-h)
        (r102OriginalTransverseInsertion Γ (r102FilmGaugeOp v h (w:R102SpinBath n J)))) :=
    (hg h _ _).trans ((hΓ _ _).trans (hg (-h) _ _))
  unfold r102MarkedTwistedGenerator
  rw [neg_neg,inner_sub_left,inner_sub_right,hs]
  exact congrArg (fun x : ℝ=>_ - x) hd

/-- Exact full-domain Hermitian part of the actual countable
finite-mode generator: only Γ changes, to Γ cosh(2h). -/
theorem r102_marked_twisted_generator_hermitian_pair (Ω g : J→ℝ) (site : J→Fin n)
    (E : Cube n→ℝ) (v : Cube n) (h Γ : ℝ)
    (u : (r102OriginalUnperturbedSlabD Ω g site E).domain) :
    r102MarkedTwistedGenerator Ω g site E v h Γ u +
      r102MarkedTwistedGenerator Ω g site E v (-h) Γ u =
      (2:ℝ) • (r102OriginalTransverseInsertion (Γ*Real.cosh (2*h)) (u:R102SpinBath n J) -
        r102OriginalUnperturbedSlabD Ω g site E u) := by
  unfold r102MarkedTwistedGenerator
  rw [neg_neg,sub_add_sub_comm,r102_film_twisted_transverse_pair,smul_sub]
  simp only [two_smul]

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.r102_marked_twisted_generator_exact
#print axioms SK.PhysicalRenewal.Mehl.r102_marked_twisted_generator_adjoint
#print axioms SK.PhysicalRenewal.Mehl.r102_marked_twisted_generator_hermitian_pair
