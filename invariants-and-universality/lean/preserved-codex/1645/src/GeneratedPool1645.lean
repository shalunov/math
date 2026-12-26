import Ambient1645
import JointGroupsFinitaryClosureBoundExact
import Mathlib.Algebra.Group.Pi.Basic

/-! A pool of functions closed under pointwise group operations and
one additional operation of finite arity. The public finitary closure
bound applies to these four operations, including the nullary unit. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631
universe u
variable {D X I J : Type u} [Group X] {κ : Cardinal.{u}}

namespace Pool

abbrev Rule := ULift.{u} (Bool × Bool)

abbrev arity (m : ℕ) : Rule.{u} → ℕ
  | ⟨(false,false)⟩ => 0
  | ⟨(false,true)⟩ => 1
  | ⟨(true,false)⟩ => 2
  | ⟨(true,true)⟩ => m

def rule {m : ℕ} (e : I ≃ Fin m) (F : (I → X) → X) :
    (r : Rule.{u}) → (Fin (arity m r) → D → X) → D → X
  | ⟨(false,false)⟩, _ => 1
  | ⟨(false,true)⟩, x => (x 0)⁻¹
  | ⟨(true,false)⟩, x => x 0 * x 1
  | ⟨(true,true)⟩, x => fun d => F fun i => x (e i) d

theorem enumerate {m : ℕ} (e : I ≃ Fin m) (g : J → D → X) (F : (I → X) → X)
    (K : Set (D → X)) (hK : #K ≤ κ) (hg : Set.range g ⊆ K)
    (h : ∀ r : Rule.{u}, ∀ x : Fin (arity m r) → K, rule e F r (fun i => (x i).val) ∈ K) :
    ∃ rep : Color κ → D → X, (∀ j, ∃ i, g j = rep i) ∧
      (∃ i, (1 : D → X) = rep i) ∧
      (∀ i, ∃ j, (rep i)⁻¹ = rep j) ∧
      (∀ i j, ∃ k, (rep i) * (rep j) = rep k) ∧
      (∀ u : I → Color κ, ∃ j, (fun d => F fun i => rep (u i) d) = rep j) := by
  have h1 : (1 : D → X) ∈ K := h ⟨(false,false)⟩ Fin.elim0
  let _ : Nonempty K := ⟨⟨1,h1⟩⟩
  obtain ⟨f⟩ := (Cardinal.le_def K (Color κ)).mp (hK.trans_eq (mk_ord_toType _).symm)
  let p : Color κ → K := Function.invFun f
  have lift {x : D → X} (hx : x ∈ K) : ∃ j, x = (p j).val :=
    ⟨f ⟨x,hx⟩, congrArg Subtype.val (Function.leftInverse_invFun f.injective ⟨x,hx⟩).symm⟩
  refine ⟨fun i => (p i).val, fun j => lift (hg ⟨j,rfl⟩), lift h1, ?_, ?_, ?_⟩
  · intro i
    exact lift (h ⟨(false,true)⟩ fun _ => p i)
  · intro i j
    exact lift (h ⟨(true,false)⟩ fun k => if k.val = 0 then p i else p j)
  · intro u
    apply lift
    have ht := h ⟨(true,true)⟩ (fun i => p (u (e.symm i)))
    change (fun d => F fun i => (p (u (e.symm (e i)))).val d) ∈ K at ht
    simpa only [e.symm_apply_apply] using ht

end Pool

open Pool IU.Root.Ch17.JointGroups in
theorem generatedPool {D X I J : Type u} [Group X] [Finite I] {κ : Cardinal.{u}}
    (hk : ℵ₀ ≤ κ) (hj : #J ≤ κ)
    (g : J → D → X) (F : (I → X) → X) :
    ∃ rep : Color κ → D → X, (∀ j, ∃ i, g j = rep i) ∧
      (∃ i, (1 : D → X) = rep i) ∧
      (∀ i, ∃ j, (rep i)⁻¹ = rep j) ∧
      (∀ i j, ∃ k, (rep i) * (rep j) = rep k) ∧
      (∀ u : I → Color κ, ∃ j, (fun d => F fun i => rep (u i) d) = rep j) := by
  let _ := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let n := arity.{u} (Fintype.card I)
  let f := rule (D := D) e F
  have hr : #Rule.{u} ≤ κ := Cardinal.mk_le_aleph0.trans hk
  exact Pool.enumerate e g F (finitelyGeneratedSubstructure n f (Set.range g))
    (finitelyGeneratedSubstructure_card n f hk hr (mk_range_le.trans hj))
    (finitelyGeneratedSubstructure_contains n f _)
    (finitelyGeneratedSubstructure_closed n f _)

end IU1645
end

#print axioms IU1645.generatedPool
