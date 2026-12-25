import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic

namespace Width
universe u
open Cardinal
variable {k A I : Type u} [Field k] [AddCommGroup A] [Module k A]

/-- A homomorphic quotient, with a two-sided annihilator kernel, spanned by one
block indexed by I. Deletion of its only block is the zero endomorphism. -/
def OneAlgebra (m : A →ₗ[k] A →ₗ[k] A) (I : Type u) : Prop :=
  ∃ (Q : Type u) (_add : AddCommGroup Q) (_mod : Module k Q)
      (q : Q →ₗ[k] Q →ₗ[k] Q) (π : A →ₗ[k] Q),
    Function.Surjective π ∧ (∀ x y, π (m x y) = q (π x) (π y)) ∧
    (∀ x y z, q (q x y) z = 0) ∧ (∀ x y z, q x (q y z) = 0) ∧
    (∀ x, π x = 0 → ∀ y, m x y = 0 ∧ m y x = 0) ∧
    ∃ s : I → Q, Submodule.span k (Set.range s) = ⊤

theorem oneAlgebra {m : A →ₗ[k] A →ₗ[k] A} {z : A} {lie : Bool}
    (hr : Module.rank k A = #I)
    (hlaw : if lie then (∀ x, m x x = 0) ∧
        (∀ x y t, m (m x y) t + m (m y t) x + m (m t x) y = 0)
       else ∀ x y t, m (m x y) t = m x (m y t))
    (hz : ∀ x, m z x = 0 ∧ m x z = 0)
    (h3 : ∀ x y t, ∃ c : k, m (m x y) t = c • z) : OneAlgebra m I := by
  let S := Submodule.span k ({z} : Set A)
  have annih (x : A) (hx : x ∈ S) (y : A) : m x y = 0 ∧ m y x = 0 := by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [map_smul, (hz y).1, (hz y).2]
  have hleft : S ≤ LinearMap.ker m := fun x hx =>
    LinearMap.mem_ker.mpr (LinearMap.ext fun y => (annih x hx y).1)
  let left := S.liftQ m hleft
  have hright : S ≤ LinearMap.ker left.flip := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro t
    obtain ⟨y, rfl⟩ := S.mkQ_surjective t
    exact (annih x hx y).2
  let q := (S.liftQ left.flip hright).flip.compr₂ S.mkQ
  have hom (x y : A) : S.mkQ (m x y) = q (S.mkQ x) (S.mkQ y) := rfl
  have hnil (x y t : A) : S.mkQ (m (m x y) t) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    obtain ⟨c, hc⟩ := h3 x y t
    exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
  refine ⟨A ⧸ S, inferInstance, inferInstance, q, S.mkQ, S.mkQ_surjective, hom,
    ?_, ?_, ?_, ?_⟩
  · intro x y t
    obtain ⟨x, rfl⟩ := S.mkQ_surjective x
    obtain ⟨y, rfl⟩ := S.mkQ_surjective y
    obtain ⟨t, rfl⟩ := S.mkQ_surjective t
    exact hnil x y t
  · intro x y t
    obtain ⟨x, rfl⟩ := S.mkQ_surjective x
    obtain ⟨y, rfl⟩ := S.mkQ_surjective y
    obtain ⟨t, rfl⟩ := S.mkQ_surjective t
    rw [← hom, ← hom]
    split at hlaw
    · have hs := hlaw.1 (x + m y t)
      simp only [map_add, LinearMap.add_apply, hlaw.1, zero_add, add_zero] at hs
      rw [eq_neg_of_add_eq_zero_right hs, map_neg, hnil, neg_zero]
    · rw [← hlaw, hnil]
  · intro x hx
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hx
    exact annih x hx
  · let b := Module.Free.chooseBasis k A
    obtain ⟨e⟩ := Cardinal.eq.mp (b.mk_eq_rank''.trans hr)
    let c := b.reindex e
    refine ⟨S.mkQ ∘ c, ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, c.span_eq, Submodule.map_top, S.range_mkQ]

end Width
