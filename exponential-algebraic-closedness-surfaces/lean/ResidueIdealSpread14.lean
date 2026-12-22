module
public import ResidueCoset14
public import Mathlib.RingTheory.Polynomial.Basic
@[expose] public section
noncomputable section
open Set AddMonoidAlgebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {m n : ℕ} {H L : Type} [Field H] [Algebra ℂ H] [Field L] [Algebra ℂ L]

abbrev LaurentOver (R : Type) [CommRing R] (m : ℕ) := AddMonoidAlgebra R (RowZ m)

def coefficientSet (v : LaurentRing H m) : Finset H := v.coeff.support.image v.coeff

theorem lift_coefficients (v : LaurentRing H m) (T : Subalgebra ℂ H)
    (mem : ∀ a ∈ coefficientSet v, a ∈ T) :
    ∃ w : LaurentOver T m, mapAlgHom _ T.val w = v := by
  classical
  let f (a : RowZ m) : T := if h : v.coeff a ∈ T then ⟨v.coeff a,h⟩ else 0
  refine ⟨∑ a ∈ v.coeff.support, single a (f a),?_⟩
  rw [map_sum]
  calc
    _ = ∑ a ∈ v.coeff.support, single a (v.coeff a) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [mapAlgHom_single]
      exact congrArg (single a) (show T.val (f a) = v.coeff a by simp [f,mem _ (Finset.mem_image_of_mem _ ha)])
    _ = v := sum_coeff_single v

private theorem map_laurent_injective (T : Subalgebra ℂ H) :
    Function.Injective (mapAlgHom (RowZ m) T.val) := by
  intro x y h
  ext a
  change T.val (x.coeff a) = T.val (y.coeff a)
  simpa only [coeff_mapAlgHom] using congrArg (fun f : LaurentRing H m => f.coeff a) h

/-- A finite coefficient certificate transfers the entire contracted principal
ideal, not just a fixed finite list of equations. It works in every intermediate
subalgebra with compatible lifts, before its place is chosen. -/
theorem finite_ideal_spread (F : LaurentRing H m) (ξ : Coord n → LaurentRing H m) :
    ∃ Z : Finset H, ∀ T : Subalgebra ℂ H, (∀ a∈Z, a∈T) →
    ∀ (F₀ : LaurentOver T m) (ξ₀ : Coord n → LaurentOver T m),
    mapAlgHom _ T.val F₀ = F → (∀ i, mapAlgHom _ T.val (ξ₀ i) = ξ i) →
    ∀ Q : MvPolynomial (Coord n) ℂ, F ∣ aeval ξ Q → F₀ ∣ aeval ξ₀ Q := by
  classical
  let I := Ideal.comap (aeval (R := ℂ) ξ).toRingHom (Ideal.span ({F} : Set (LaurentRing H m)))
  obtain ⟨s,hs⟩ := I.fg_of_isNoetherianRing
  have gen (q : s) : F ∣ aeval ξ q.val :=
    Ideal.mem_span_singleton.mp (show q.val ∈ I by rw [← hs]; exact Ideal.subset_span q.property)
  choose w hw using gen
  refine ⟨Finset.univ.biUnion (fun q : s => coefficientSet (w q)),?_⟩
  intro T incl F₀ ξ₀ hF hξ
  let j := mapAlgHom (RowZ m) T.val
  have comm (Q : MvPolynomial (Coord n) ℂ) : j (aeval ξ₀ Q) = aeval ξ Q := by
    rw [MvPolynomial.comp_aeval_apply]
    exact congrArg (fun y : Coord n → LaurentRing H m => aeval y Q) (funext hξ)
  let J := Ideal.comap (aeval (R := ℂ) ξ₀).toRingHom (Ideal.span ({F₀} : Set (LaurentOver T m)))
  have le : I ≤ J := by
    rw [← hs]
    apply Ideal.span_le.mpr
    intro q hq
    let t : s := ⟨q,hq⟩
    obtain ⟨v,hv⟩ := lift_coefficients (w t) T (fun a ha => incl _ (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,ha⟩))
    apply Ideal.mem_span_singleton.mpr
    refine ⟨v,map_laurent_injective T ?_⟩
    change j (aeval ξ₀ q) = j (F₀*v)
    rw [comm,map_mul,show j F₀=F from hF,show j v=w t from hv]
    exact hw t
  intro Q hQ
  exact Ideal.mem_span_singleton.mp (show Q∈J from le (Ideal.mem_span_singleton.mpr hQ))

/-- The same single finite set protects every global equation simultaneously
and preserves E exactly for *any* place, with no genericity required of it. -/
theorem finite_specialized_comparisons {V : Set (Point n)}
    (F E : LaurentRing H m) (ξ : Coord n → LaurentRing H m) (P : MvPolynomial (Coord n) ℂ)
    (eqs : ∀ Q : MvPolynomial (Coord n) ℂ, (∀ p∈V,eval (coords p) Q=0) → F ∣ aeval ξ Q)
    (e : E=aeval ξ P) :
    ∃ Z : Finset H, ∀ T : Subalgebra ℂ H, (∀ a∈Z,a∈T) →
    ∀ (F₀ E₀ : LaurentOver T m) (ξ₀ : Coord n → LaurentOver T m),
    mapAlgHom _ T.val F₀ = F → mapAlgHom _ T.val E₀ = E → (∀ i,mapAlgHom _ T.val (ξ₀ i)=ξ i) →
    ∀ (L : Type) [Field L] [Algebra ℂ L] (Θ : T →ₐ[ℂ] L),
    (∀ Q : MvPolynomial (Coord n) ℂ, (∀ p∈V,eval (coords p) Q=0) →
        mapAlgHom _ Θ F₀ ∣ aeval (fun i => mapAlgHom _ Θ (ξ₀ i)) Q) ∧
    mapAlgHom _ Θ E₀ = aeval (fun i => mapAlgHom _ Θ (ξ₀ i)) P := by
  obtain ⟨Z,hZ⟩ := finite_ideal_spread F ξ
  refine ⟨Z,?_⟩
  intro T hT F₀ E₀ ξ₀ hF hE hξ L _ _ Θ
  let j := mapAlgHom (RowZ m) Θ
  have comm (Q : MvPolynomial (Coord n) ℂ) : j (aeval ξ₀ Q) = aeval (fun i => j (ξ₀ i)) Q :=
    MvPolynomial.comp_aeval_apply _ _ _
  constructor
  · intro Q hQ
    rw [← comm]
    exact map_dvd j (hZ T hT F₀ ξ₀ hF hξ Q (eqs Q hQ))
  · rw [← comm]
    apply congrArg j
    apply map_laurent_injective T
    rw [hE,e,MvPolynomial.comp_aeval_apply]
    congr 2
    exact (funext hξ).symm
end EAC.ResultI.Count.HP.Path.Relative
end
