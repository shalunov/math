module
public import Mathlib.Data.W.Cardinal
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs

/-! §15.6, p. 299. The closure of the tuple entries under the indicated finitary
operations is small. We count actual finite terms, allowing one unary operation
for each element of the ground field. -/
@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
noncomputable section

private abbrev children {I A : Type u} (B : I → Type) (S : Set A) : I ⊕ S → Type
  | .inl i => B i
  | .inr _ => Empty

private def interpret {I A : Type u} (B : I → Type) (S : Set A)
    (g : ∀ i, (B i → A) → A) : (Σ j, children B S j → A) → A
  | ⟨.inl i, x⟩ => g i x
  | ⟨.inr a, _⟩ => a.val

private theorem term_closure_card {I A : Type u} (B : I → Type) [∀ i, Finite (B i)]
    (g : ∀ i, (B i → A) → A) {S : Set A} {c : Cardinal.{u}}
    (hc : ℵ₀ ≤ c) (hI : Cardinal.mk I ≤ c) (hS : Cardinal.mk S ≤ c) :
    ∃ T : Set A, S ⊆ T ∧ (∀ (i : I) (x : B i → T), g i (fun j => (x j).val) ∈ T) ∧
      Cardinal.mk T ≤ c := by
  let ev : WType (children B S) → A := WType.elim _ (interpret B S g)
  refine ⟨Set.range ev, ?_, ?_, Cardinal.mk_range_le.trans ?_⟩
  · intro a ha
    exact ⟨WType.mk (.inr ⟨a, ha⟩) Empty.elim, rfl⟩
  · intro i x
    choose t ht using fun j => (x j).property
    exact ⟨WType.mk (.inl i) t, congrArg (g i) (funext ht)⟩
  · let : ∀ j, Finite (children B S j) := by
      rintro (i | a)
      · exact inferInstanceAs (Finite (B i))
      · exact inferInstanceAs (Finite Empty)
    apply WType.cardinalMk_le_max_aleph0_of_finite'.trans
    rw [Cardinal.lift_uzero, ← Cardinal.add_def]
    exact max_le ((add_le_add hI hS).trans_eq (Cardinal.add_eq_self hc)) hc

theorem generated_binary_card {A : Type u} (f : A → A → A) {S : Set A}
    {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (hS : Cardinal.mk S ≤ c) :
    ∃ T : Set A, S ⊆ T ∧ (∀ x ∈ T, ∀ y ∈ T, f x y ∈ T) ∧ Cardinal.mk T ≤ c := by
  obtain ⟨T, hST, hT, ht⟩ := term_closure_card (fun _ : PUnit.{u+1} => Bool)
    (fun _ x => f (x false) (x true)) hc (Cardinal.mk_le_aleph0.trans hc) hS
  exact ⟨T, hST, fun x hx y hy => hT PUnit.unit (fun b : Bool => if b then (⟨y,hy⟩ : T) else ⟨x,hx⟩), ht⟩

private abbrev AddOp (K : Type u) := (Bool ⊕ Bool) ⊕ K

private abbrev addArity {K : Type u} : AddOp K → Type
  | .inl (.inl false) => Empty
  | .inl (.inl true) => Unit
  | .inl (.inr _) => Bool
  | .inr _ => Unit

private def addOp {A K : Type u} [AddCommGroup A] (f : A → A → A) (s : K → A → A) :
    ∀ i : AddOp K, (addArity i → A) → A
  | .inl (.inl false), _ => 0
  | .inl (.inl true), x => -x ()
  | .inl (.inr false), x => x false + x true
  | .inl (.inr true), x => f (x false) (x true)
  | .inr k, x => s k (x ())

theorem generated_add_card {K A : Type u} [AddCommGroup A]
    (f : A → A → A) (s : K → A → A) {S : Set A} {c : Cardinal.{u}}
    (hc : ℵ₀ ≤ c) (hK : Cardinal.mk K ≤ c) (hS : Cardinal.mk S ≤ c) :
    ∃ T : AddSubgroup A, S ⊆ T ∧ (∀ x ∈ T, ∀ y ∈ T, f x y ∈ T) ∧
      (∀ k, ∀ x ∈ T, s k x ∈ T) ∧ Cardinal.mk T ≤ c := by
  let : ∀ i : AddOp K, Finite (addArity i) := by
    rintro ((b | _) | _)
    · cases b <;> dsimp only [addArity] <;> infer_instance
    · exact inferInstanceAs (Finite Bool)
    · exact inferInstanceAs (Finite Unit)
  have hI : Cardinal.mk (AddOp K) ≤ c := by
    rw [AddOp, Cardinal.mk_sum, Cardinal.lift_uzero]
    have h : Cardinal.lift.{u} (Cardinal.mk (Bool ⊕ Bool)) ≤ ℵ₀ :=
      (Cardinal.lift_lt_aleph0.mpr (Cardinal.lt_aleph0_of_finite _)).le
    exact (add_le_add (h.trans hc) hK).trans_eq (Cardinal.add_eq_self hc)
  obtain ⟨T, hST, hT, ht⟩ := term_closure_card addArity (addOp f s) hc hI hS
  let U : AddSubgroup A :=
    { carrier := T
      zero_mem' := hT (.inl (.inl false)) Empty.elim
      neg_mem' := fun {x} hx => hT (.inl (.inl true)) (fun _ => ⟨x,hx⟩)
      add_mem' := fun {x y} hx hy => hT (.inl (.inr false)) (fun b : Bool => if b then (⟨y,hy⟩ : T) else ⟨x,hx⟩) }
  exact ⟨U, hST, fun x hx y hy => hT (.inl (.inr true)) (fun b : Bool => if b then (⟨y,hy⟩ : T) else ⟨x,hx⟩),
    fun k x hx => hT (.inr k) (fun _ => ⟨x,hx⟩), ht⟩

theorem generated_submodule_card {K : Type u} [Field K] {A : Type u} [AddCommGroup A]
    [Module K A] (f : A → A → A) {S : Set A} {c : Cardinal.{u}}
    (hc : ℵ₀ ≤ c) (hK : Cardinal.mk K ≤ c) (hS : Cardinal.mk S ≤ c) :
    ∃ T : Submodule K A, S ⊆ T ∧ (∀ x ∈ T, ∀ y ∈ T, f x y ∈ T) ∧
      Cardinal.mk T ≤ c := by
  obtain ⟨U, hS, hf, hs, hu⟩ := generated_add_card f (fun k x => k • x) hc hK hS
  let T : Submodule K A :=
    { U.toAddSubmonoid with smul_mem' := fun k {x} hx => hs k x hx }
  exact ⟨T, hS, hf, hu⟩

#print axioms generated_binary_card
#print axioms generated_add_card
#print axioms generated_submodule_card
end
end IU.Root.Ch17.JointGroups.Boundary
