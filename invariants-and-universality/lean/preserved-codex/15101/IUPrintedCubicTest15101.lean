import IUCubicLayers
import IUCubicTensor
import IUCubicQuotient
import IUCubicNecessity
import IUCubicHost

/-!
# Theorem 15.10.1, the cubic test

Boundary-of-Universality.tex, lines 1813–1825 and 1841–1916, printed pp. 311–312.
The test is in the algebraic tensor product. The extension is an ordinary
surjective Lie morphism onto an algebra with a graph basis and central kernel.
-/

noncomputable section
universe u v w r

namespace IUCubic

variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]

/-- No bound on the dimension of the extension or on the graph. -/
def EmbedsOverGraph : Prop :=
  ∃ (H : Type (max u v w)) (_ : LieRing H) (_ : LieAlgebra K H) (I E : Type r),
    OverGraph K H I E ∧ ∃ f : L →ₗ⁅K⁆ H, Function.Injective f

/-- The entire extension can be taken finite dimensional. -/
def EmbedsOverGraphFinite : Prop :=
  ∃ (H : Type (max u v w)) (_ : LieRing H) (_ : LieAlgebra K H) (I E : Type r),
    OverGraph K H I E ∧ FiniteDimensional K H ∧ ∃ f : L →ₗ⁅K⁆ H, Function.Injective f

theorem EmbedsOverGraphFinite.forget (h : EmbedsOverGraphFinite.{u,v,w,r} K L) :
    EmbedsOverGraph.{u,v,w,r} K L := by
  obtain ⟨H, R, A, I, E, hG, _, hf⟩ := h
  exact ⟨H, R, A, I, E, hG, hf⟩

variable [FiniteDimensional K L] (h : ClassLEThree L)

/-- Evaluation on the actual quotients and the algebraic tensor formulation agree. -/
theorem test_iff :
    (∀ χ : Module.Dual K (third K L),
      tensorT (canonicalSplit K L h).β (canonicalSplit K L h).τ χ ∈
        tensorJ (canonicalSplit K L h).β) ↔
    (∀ χ, T (canonicalSplit K L h).β (canonicalSplit K L h).τ χ ∈
      J (U (canonicalSplit K L h).β)) :=
  forall_congr' fun _ => tensorT_mem_iff _ _ _

theorem test_of_embedding (e : EmbedsOverGraph.{u,v,w,r} K L) :
    ∀ χ : Module.Dual K (third K L),
      tensorT (canonicalSplit K L h).β (canonicalSplit K L h).τ χ ∈
        tensorJ (canonicalSplit K L h).β := by
  obtain ⟨H, R, A, I, E, hG, f, hf⟩ := e
  obtain ⟨G⟩ := (overGraph_iff K H I E).mp hG
  exact (test_iff K L h).mpr (necessary _ (canonical_span_τ K L h) G f hf)

theorem finite_of_test (test : ∀ χ : Module.Dual K (third K L),
    tensorT (canonicalSplit K L h).β (canonicalSplit K L h).τ χ ∈
      tensorJ (canonicalSplit K L h).β) :
    EmbedsOverGraphFinite.{u,v,w,r} K L := by
  obtain ⟨H, R, A, I, E, hG, hfin, hf⟩ :=
    sufficient.{u,v,w,r} (canonicalSplit K L h) ((test_iff K L h).mp test)
  exact ⟨H, R, A, I, E, (overGraph_iff K H I E).mpr hG, hfin rfl, hf⟩

/-- The full printed statement. The two conclusions share a single test on L. -/
theorem printed_cubic_test_15101 :
    let D := canonicalSplit K L h
    let test := ∀ χ : Module.Dual K (third K L), tensorT D.β D.τ χ ∈ tensorJ D.β
    (EmbedsOverGraph.{u,v,w,r} K L ↔ test) ∧
      (test → EmbedsOverGraphFinite.{u,v,w,r} K L) := by
  exact ⟨⟨test_of_embedding K L h, fun ht =>
    EmbedsOverGraphFinite.forget K L (finite_of_test K L h ht)⟩, finite_of_test K L h⟩

end IUCubic
