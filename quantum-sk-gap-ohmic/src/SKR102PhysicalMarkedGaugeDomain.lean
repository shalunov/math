module

public import SKR102PhysicalMarkedTransverseGauge
public import SKR102OriginalUnperturbedSlabChecked

@[expose] public section


noncomputable section
open Micro Finset
open scoped BigOperators ENNReal InnerProductSpace lp Classical

namespace SK.PhysicalRenewal.Mehl

variable {n : ℕ} {J : Type*}
set_option maxHeartbeats 1000000

variable [Fintype J]

private theorem film_gauge_displaced_mode (Ω g : J→ℝ) (site : J→Fin n)
    (v : Cube n) (h : ℝ) (i : R102SpinOccupation n J) :
    r102FilmGaugeOp v h (r102OriginalUnperturbedSlabBasis Ω g site i) =
      Real.exp (h*r102FilmFieldSum v i.1) • r102OriginalUnperturbedSlabBasis Ω g site i := by
  rw [r102_original_unperturbed_slab_basis_at]
  apply lp.ext
  funext p
  rw [r102_film_gauge_at,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,r102_cube_bath_section_at]
  split_ifs with hi
  · rw [hi]
  · rw [mul_zero,mul_zero]

private theorem film_gauge_displaced_repr (Ω g : J→ℝ) (site : J→Fin n)
    (v : Cube n) (h : ℝ) (u : R102SpinBath n J) (i : R102SpinOccupation n J) :
    (r102OriginalUnperturbedSlabBasis Ω g site).repr (r102FilmGaugeOp v h u) i =
      Real.exp (h*r102FilmFieldSum v i.1)*(r102OriginalUnperturbedSlabBasis Ω g site).repr u i := by
  have sym : ((r102FilmGaugeOp (J:=J) v h).toLinearMap).IsSymmetric :=
    (r102_film_gauge_selfAdjoint (J:=J) v h).isSymmetric
  have hs : inner ℝ (r102FilmGaugeOp v h (r102OriginalUnperturbedSlabBasis Ω g site i)) u =
      inner ℝ (r102OriginalUnperturbedSlabBasis Ω g site i) (r102FilmGaugeOp v h u) :=
    sym (r102OriginalUnperturbedSlabBasis Ω g site i) u
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,←hs,
    film_gauge_displaced_mode,inner_smul_left,RCLike.conj_to_real]

/-- The bounded spin gauge preserves the true unbounded oscillator
operator's maximal domain and commutes with its original action.
Both the graph and vector live in the full occupation Hilbert space. -/
theorem r102_film_gauge_unperturbed_graph (Ω g : J→ℝ) (site : J→Fin n)
    (E : Cube n→ℝ) (v : Cube n) (h : ℝ)
    (u : (r102OriginalUnperturbedSlabD Ω g site E).domain) :
    ∃ z : (r102OriginalUnperturbedSlabD Ω g site E).domain,
      (z : R102SpinBath n J)=r102FilmGaugeOp v h (u:R102SpinBath n J) ∧
      r102OriginalUnperturbedSlabD Ω g site E z =
        r102FilmGaugeOp v h (r102OriginalUnperturbedSlabD Ω g site E u) := by
  let b := r102OriginalUnperturbedSlabBasis Ω g site
  let e := r102OriginalUnperturbedSlabEnergy Ω g E
  have hm : Memℓp (fun i=>e i*b.repr (u : R102SpinBath n J) i) 2 := u.property
  let U : R102SpinBath n J := ⟨fun i=>e i*b.repr (u : R102SpinBath n J) i,hm⟩
  have hh := lp.memℓp (r102FilmGaugeOp v h U)
  have hdom : r102FilmGaugeOp v h (u : R102SpinBath n J) ∈
      (r102OriginalUnperturbedSlabD Ω g site E).domain := by
    change Memℓp (fun i=>e i*b.repr (r102FilmGaugeOp v h (u : R102SpinBath n J)) i) 2
    have z : (fun i=>e i*b.repr (r102FilmGaugeOp v h (u : R102SpinBath n J)) i) =
        (fun i=>r102FilmGaugeOp v h U i) := by
      funext i
      change e i*(r102OriginalUnperturbedSlabBasis Ω g site).repr
          (r102FilmGaugeOp v h (u : R102SpinBath n J)) i=_
      rw [film_gauge_displaced_repr,r102_film_gauge_at]
      change e i*(Real.exp (h*r102FilmFieldSum v i.1)*b.repr (u:R102SpinBath n J) i)=
        Real.exp (h*r102FilmFieldSum v i.1)*(e i*b.repr (u:R102SpinBath n J) i)
      ring
    rw [z]
    exact hh
  let z : (r102OriginalUnperturbedSlabD Ω g site E).domain := ⟨_,hdom⟩
  refine ⟨z,rfl,?_⟩
  apply b.repr.injective
  apply lp.ext
  funext i
  change b.repr (r102SpectralNumber b e z) i =
    (r102OriginalUnperturbedSlabBasis Ω g site).repr
      (r102FilmGaugeOp v h (r102SpectralNumber b e u)) i
  calc
    _ = e i*b.repr (z:R102SpinBath n J) i := r102_spectral_number_repr b e z i
    _ = e i*(Real.exp (h*r102FilmFieldSum v i.1)*b.repr (u:R102SpinBath n J) i) := by
      congr 1
      exact film_gauge_displaced_repr Ω g site v h (u:R102SpinBath n J) i
    _ = Real.exp (h*r102FilmFieldSum v i.1)*(e i*b.repr (u:R102SpinBath n J) i) := by ring
    _ = _ := by
      have hh := film_gauge_displaced_repr Ω g site v h (r102SpectralNumber b e u) i
      exact (congrArg (fun x : ℝ=>Real.exp (h*r102FilmFieldSum v i.1)*x)
        (r102_spectral_number_repr b e u i)).symm.trans hh.symm

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.r102_film_gauge_unperturbed_graph
