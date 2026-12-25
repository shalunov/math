module
public import IU156SmallSpecs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Basic

/-! Corollary 15.6.3. The action on a power and its restriction
to invariant subspaces, with the actual map to the power of the seed. -/
@[expose] public section
open Multiplicative
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Split
noncomputable section
variable {K : Type} [Field K] {M V : Type u} [AddCommGroup M] [AddCommGroup V]
  [Module K M] [Module K V]
variable (φ : Multiplicative V →* MulAut (Multiplicative M))
variable {X : Type u}

def act (v : X → V) (m : X → M) : X → M := fun i =>
  (φ (ofAdd (v i)) (ofAdd (m i))).toAdd

theorem act_zero (m : X → M) : act φ 0 m = m := by
  funext i
  simp [act]

theorem act_add (v w : X → V) (m : X → M) :
    act φ (v + w) m = act φ v (act φ w m) := by
  funext i
  simp [act]

theorem act_sum (v : X → V) (m n : X → M) :
    act φ v (m + n) = act φ v m + act φ v n := by
  funext i
  simp [act]

variable (T : Submodule K (X → M)) (U : Submodule K (X → V))
variable (hinv : ∀ v ∈ U, ∀ m ∈ T, act φ v m ∈ T)

def applyAct (v : U) (m : T) : T :=
  ⟨act φ v.val m.val, hinv _ v.property _ m.property⟩

def action : Multiplicative U →* MulAut (Multiplicative T) where
  toFun v := {
    toFun := fun m => ofAdd (applyAct φ T U hinv v.toAdd m.toAdd)
    invFun := fun m => ofAdd (applyAct φ T U hinv (-v.toAdd) m.toAdd)
    left_inv := by
      intro m
      apply congrArg (ofAdd : T → Multiplicative T)
      apply Subtype.ext
      change act φ (-v.toAdd.val) (act φ v.toAdd.val m.toAdd.val) = m.toAdd.val
      rw [← act_add, neg_add_cancel, act_zero]
    right_inv := by
      intro m
      apply congrArg (ofAdd : T → Multiplicative T)
      apply Subtype.ext
      change act φ v.toAdd.val (act φ (-v.toAdd.val) m.toAdd.val) = m.toAdd.val
      rw [← act_add, add_neg_cancel, act_zero]
    map_mul' := fun m n => congrArg (ofAdd : T → Multiplicative T)
      (Subtype.ext (act_sum φ v.toAdd.val m.toAdd.val n.toAdd.val)) }
  map_one' := by
    apply MulEquiv.ext
    intro m
    exact congrArg (ofAdd : T → Multiplicative T) (Subtype.ext (act_zero φ m.toAdd.val))
  map_mul' v w := by
    apply MulEquiv.ext
    intro m
    exact congrArg (ofAdd : T → Multiplicative T)
      (Subtype.ext (act_add φ v.toAdd.val w.toAdd.val m.toAdd.val))

abbrev Seed := SemidirectProduct (Multiplicative M) (Multiplicative V) φ

abbrev Restricted := SemidirectProduct (Multiplicative T) (Multiplicative U) (action φ T U hinv)

def embed : Restricted φ T U hinv →* (X → Seed φ) where
  toFun g i := ⟨ofAdd (g.left.toAdd.val i),ofAdd (g.right.toAdd.val i)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem embed_injective : Function.Injective (embed φ T U hinv) := by
  intro a b h
  apply SemidirectProduct.ext
  · exact congrArg (ofAdd : T → Multiplicative T) (Subtype.ext
      (funext fun i => congrArg (fun z : Seed φ => z.left.toAdd) (congrFun h i)))
  · exact congrArg (ofAdd : U → Multiplicative U) (Subtype.ext
      (funext fun i => congrArg (fun z : Seed φ => z.right.toAdd) (congrFun h i)))

#print axioms action
#print axioms embed_injective
end
end IU.Root.Ch17.JointGroups.Boundary.Split
