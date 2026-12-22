module
public import StrictRingIncidence14
@[expose] public section
noncomputable section
open Set Filter Topology Algebra MvPolynomial Cardinal
open scoped Classical
namespace EAC.ResultI.Return14
variable {ι κ E T : Type} [Fintype ι] [Fintype κ] [CommRing T] [IsDomain T] [Algebra ℂ T] [Algebra.FiniteType ℂ T]
  [TopologicalSpace E]

/-- All complex zeros of a principal elimination equation have a witness in the compact closure
of actual incidence, once the dominant affine map has generically finite fibers. -/
theorem principal_compact_projection (φ : MvPolynomial ι ℂ→ₐ[ℂ]T) (k : κ→ι)
    (keep : AlgebraicIndependent ℂ (fun i=>φ (X (k i)))) (upper : trdeg ℂ T≤Fintype.card κ)
    (F : MvPolynomial ι ℂ) (gen : ∀P,φ P=0 ↔ F∣P)
    (B : Set E) (compact : IsCompact B) (I : Set ((ι→ℂ)×E)) (closed : IsClosed I)
    (actual : ∀ω:T→ₐ[ℂ]ℂ,∃p∈B,((fun i=>ω (φ (X i))),p)∈I) :
    ∀v:ι→ℂ,eval v F=0 → ∃p∈B,(v,p)∈I := by
  let R:=φ.range
  let h:=φ.rangeRestrict
  letI : Algebra.FiniteType ℂ R := .of_surjective h φ.rangeRestrict_surjective
  let z (i:ι) : R := h (X i)
  have ind : AlgebraicIndependent ℂ (z ∘ k) := AlgebraicIndependent.of_comp R.val keep
  have deg : trdeg ℂ R=Fintype.card κ := by
    apply le_antisymm ((trdeg_le_of_injective R.val Subtype.val_injective).trans upper)
    simpa only [mk_fintype] using ind.cardinalMk_le_trdeg
  have compa := ring_compact_incidence (T:=T) deg upper z B compact I closed actual
  intro v zero
  have ker : RingHom.ker h.toRingHom≤RingHom.ker (aeval v : MvPolynomial ι ℂ→ₐ[ℂ]ℂ).toRingHom := by
    intro P inker
    have place : φ P=0 := congrArg Subtype.val (show h P=0 from inker)
    obtain ⟨Q,rfl⟩:=(gen P).mp place
    change aeval v (F * Q)=0
    simp only [aeval_eq_eval,map_mul,zero,zero_mul]
  let τ:=AlgHom.liftOfSurjective h φ.rangeRestrict_surjective (aeval v) ker
  have e : (fun i=>τ (z i))=v := funext fun i=>
    (AlgHom.liftOfSurjective_apply h _ (aeval v) ker (X i)).trans (aeval_X v i)
  simpa only [e] using compa τ
end EAC.ResultI.Return14
end
