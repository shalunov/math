module
public import StrictProjectionClosed14
@[expose] public section
noncomputable section
open Set Filter Topology Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {ι κ E T : Type} [Fintype ι] [Fintype κ] [CommRing T] [IsDomain T] [Algebra ℂ T] [Algebra.FiniteType ℂ T]
  [TopologicalSpace E]

theorem compact_coordinate_projection (x : ι→T) (k : κ→ι) (ind : AlgebraicIndependent ℂ (x ∘ k))
    (up : trdeg ℂ T≤Fintype.card κ) (F : MvPolynomial ι ℂ) (gen : ∀P,aeval x P=0 ↔ F∣P)
    (B : Set E) (compact : IsCompact B) (I : Set ((ι→ℂ)×E)) (closed : IsClosed I)
    (actual : ∀ω:T→ₐ[ℂ]ℂ,∃p∈B,((fun i=>ω (x i)),p)∈I) :
    ∀v:ι→ℂ,eval v F=0 → ∃p∈B,(v,p)∈I := by
  refine principal_compact_projection (aeval x) k ?_ up F gen B compact I closed ?_
  · simpa only [aeval_X,Function.comp_def] using ind
  · simpa only [aeval_X] using actual
end EAC.ResultI.Return14
end
