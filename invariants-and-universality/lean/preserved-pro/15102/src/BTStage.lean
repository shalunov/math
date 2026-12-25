import BHFactor
import BTComparable

/-! Tests on a generated local algebra. Repeated entries in a tuple of
block labels are handled by saturated subsets of its index set. -/
namespace Blocks
variable {k A D U : Type} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup D] [Module k D] [AddCommGroup U] [Module k U]

theorem descend_linear (f : A →ₗ[k] U) (onto : Function.Surjective f)
    (g : A →ₗ[k] D) (h : ∀ x, f x = 0 → g x = 0) :
    ∃ p : U →ₗ[k] D, ∀ x, p (f x) = g x := by
  have le : LinearMap.ker f ≤ LinearMap.ker g := fun x => h x
  exact ⟨(LinearMap.liftOfSurjective onto) ⟨g,le⟩,
    fun _ => LinearMap.equivOfSurjective_apply onto le⟩

theorem descend_prod (m : A →ₗ[k] A →ₗ[k] A) (f : A →ₗ[k] U)
    (onto : Function.Surjective f)
    (h : ∀ x, f x = 0 → ∀ y, f (m x y) = 0 ∧ f (m y x) = 0) :
    ∃ q : U →ₗ[k] U →ₗ[k] U, ∀ x y, f (m x y) = q (f x) (f y) := by
  obtain ⟨l,hl⟩ := descend_linear f onto (m.compr₂ f)
    (fun x hx => LinearMap.ext fun y => (h x hx y).1)
  obtain ⟨r,hr⟩ := descend_linear f onto l.flip (by
    intro x hx
    apply LinearMap.ext
    intro y
    obtain ⟨y,rfl⟩ := onto y
    change l (f y) x = 0
    rw [hl]
    exact (h x hx y).2)
  refine ⟨r.flip,fun x y => ?_⟩
  change _ = r (f y) (f x)
  rw [hr]
  change _ = l (f x) y
  rw [hl]
  rfl

theorem into_range_onto (f : A →ₗ[k] U) : Function.Surjective f.rangeRestrict := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

theorem into_range_zero (f : A →ₗ[k] U) (x : A) : f.rangeRestrict x = 0 ↔ f x = 0 :=
  ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

structure Stage (k : Type) [Field k] (m : ℕ) where
  E : Algebra k
  g : Fin m × ℕ → E.V
  gen : Width.AlgGenerates E.op g
  del : Width.BlockDeletes E.op g Prod.fst

namespace Stage
variable {m : ℕ} (F : Stage k m)

def Saturated (v : Fin m → ℝ) (s : Set (Fin m)) : Prop :=
  ∀ i j, v i = v j → i ∈ s → j ∈ s

def Fits (n : ℕ) (v : Fin m → ℝ) (f p : F.E.V →ₗ[k] D) : Prop :=
  (∀ x, f x = 0 → p x = 0) ∧
  (∀ x, p x = 0 → ∀ y, f (F.E.op x y) = 0 ∧ f (F.E.op y x) = 0) ∧
  (∀ w, p (word F.E.op n w) = 0) ∧
  (∀ s, Saturated v s → ∀ x, p x = 0 → p (retain F.gen F.del s x) = 0) ∧
  (∀ i j l, v i = v j → f (F.g (i,l)) = f (F.g (j,l)))

end Stage
end Blocks
