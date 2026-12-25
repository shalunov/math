import BHPower
import WLowerABase

/-!
The actual generated (nonunital) subalgebra of a power. Restricting a
reindexing endomorphism requires checking its action only on the generators.
-/
namespace Blocks.Table
universe u
variable {k A J : Type u} [Field k] [AddCommGroup A] [Module k A]
  (m : A →ₗ[k] A →ₗ[k] A) (g : J → A)

inductive Built : A → Prop where
  | zero : Built 0
  | gen (j : J) : Built (g j)
  | add {x y : A} : Built x → Built y → Built (x + y)
  | smul (r : k) {x : A} : Built x → Built (r • x)
  | prod {x y : A} : Built x → Built y → Built (m x y)

def hull : Submodule k A where
  carrier := {x | Built m g x}
  zero_mem' := Built.zero
  add_mem' := Built.add
  smul_mem' := fun r _ h => Built.smul r h

def label (j : J) : hull m g := ⟨g j, Built.gen j⟩

def prod : hull m g →ₗ[k] hull m g →ₗ[k] hull m g :=
  subMul m (hull m g) fun _ hx _ hy => Built.prod hx hy

theorem generates : Width.AlgGenerates (prod m g) (label m g) := by
  intro P zero gen add smul mul x
  have h : ∀ y (hy : Built m g y), P ⟨y,hy⟩ := by
    intro y hy
    induction hy with
    | zero => exact zero
    | gen j => exact gen j
    | add h₁ h₂ ih₁ ih₂ => exact add _ _ ih₁ ih₂
    | smul r h ih => exact smul r _ ih
    | prod h₁ h₂ ih₁ ih₂ => exact mul _ _ ih₁ ih₂
  exact h x.val x.property

theorem restricts (e : A →ₗ[k] A) (hom : ∀ x y, e (m x y) = m (e x) (e y))
    (hg : ∀ j, e (g j) ∈ hull m g) :
    ∃ f : hull m g →ₗ[k] hull m g,
      (∀ x y, f (prod m g x y) = prod m g (f x) (f y)) ∧
      ∀ j, (f (label m g j)).val = e (g j) := by
  have keeps : ∀ x, Built m g x → e x ∈ hull m g := by
    intro x hx
    induction hx with
    | zero => rw [map_zero]; exact (hull m g).zero_mem
    | gen j => exact hg j
    | add h₁ h₂ ih₁ ih₂ => rw [map_add]; exact (hull m g).add_mem ih₁ ih₂
    | smul r h ih => rw [map_smul]; exact (hull m g).smul_mem r ih
    | prod h₁ h₂ ih₁ ih₂ => rw [hom]; exact Built.prod ih₁ ih₂
  let f := (e.domRestrict (hull m g)).codRestrict (hull m g) fun x => keeps x.val x.property
  exact ⟨f, fun x y => Subtype.ext (hom x.val y.val), fun _ => rfl⟩

variable {S : Type u}

theorem pullback_deletes (a : J → S → A)
    (acts : ∀ i, ∃ p : S → S, (∀ s, a i (p s) = 0) ∧
          ∀ j, j ≠ i → ∀ s, a j (p s) = a j s) :
    Width.BlockDeletes (prod (piMul m S) a) (label (piMul m S) a) id := by
  intro i
  obtain ⟨p,kill,keep⟩ := acts i
  let d : (S → A) →ₗ[k] (S → A) := LinearMap.pi fun s => LinearMap.proj (p s)
  have hd (j) : d (a j) ∈ hull (piMul m S) a := by
    by_cases h : j = i
    · rw [h, show d (a i) = 0 from funext kill]
      exact (hull _ _).zero_mem
    · rw [show d (a j) = a j from funext (keep j h)]
      exact Built.gen j
  obtain ⟨f,hf,read⟩ := restricts (piMul m S) a d (fun _ _ => rfl) hd
  refine ⟨f,hf,?_,?_⟩
  · intro j h
    change j = i at h
    subst j
    exact Subtype.ext ((read i).trans (funext kill))
  · intro j h
    exact Subtype.ext ((read j).trans (funext (keep j h)))

end Blocks.Table
