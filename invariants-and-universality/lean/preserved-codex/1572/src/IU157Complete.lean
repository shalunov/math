module

public import IU157Negative
public import IU157IdentityTest
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.ModelTheory.Satisfiability

/-! Completeness in the proof of §15.7.2 via direct products of two
possibly different models of the original identities. -/

@[expose] public section
open FirstOrder FirstOrder.Language

universe u v

namespace IU.Root.Ch17.JointGroups.Boundary.Olive

/-- One-element models witness consistency. Put each factor in the direct
product by filling the other coordinate with a point fixed by all operations.
Extending this one product gives a common elementary target. -/
private theorem complete_of_products {L : Language.{u,u}} [L.IsAlgebraic]
    {T S : L.Theory} [T.IsUniversal] {C : Class L}
    (e : classOf T = C) (h : SemanticModelCompanion T S)
    (unit : ∃ s, C PUnit.{u+1} s)
    (point : ∀ A s, C A s → ∃ a : A, ∀ n (f : L.Functions n),
      @Structure.funMap L A s n f (fun _ => a) = a)
    (prod : ∀ A B s t, C A s → C B t → ∃ r, C (A × B) r ∧
      ∀ n (f : L.Functions n) (x : Fin n → A × B), @Structure.funMap L (A × B) r n f x =
        (@Structure.funMap L A s n f (Prod.fst ∘ x),
         @Structure.funMap L B t n f (Prod.snd ∘ x))) : S.IsComplete := by
  rw [← e] at unit point prod
  refine Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr ⟨?_,?_⟩
  · obtain ⟨s,hU,hne⟩ := unit
    let _ : L.Structure PUnit.{u+1} := s
    obtain ⟨M,_⟩ := h.extend hU.bundled
    exact Theory.Model.isSatisfiable M
  · intro A B
    have hA : classOf T A A.struc := ⟨h.models A,A.nonempty'⟩
    have hB : classOf T B B.struc := ⟨h.models B,B.nonempty'⟩
    obtain ⟨a,ha⟩ := point A A.struc hA
    obtain ⟨b,hb⟩ := point B B.struc hB
    obtain ⟨r,⟨hr,hne⟩,hp⟩ := prod A B A.struc B.struc hA hB
    let _ : L.Structure (A × B) := r
    let i : A ↪[L] (A × B) := {
      toFun := fun x => (x,b)
      inj' := fun _ _ hxy => congrArg Prod.fst hxy
      map_fun' := by
        intro n f x
        rw [hp]
        exact Prod.ext rfl (hb n f).symm
      map_rel' := fun r => isEmptyElim r }
    let j : B ↪[L] (A × B) := {
      toFun := fun y => (a,y)
      inj' := fun _ _ hxy => congrArg Prod.snd hxy
      map_fun' := by
        intro n f y
        rw [hp]
        exact Prod.ext (ha n f).symm rfl
      map_rel' := fun r => isEmptyElim r }
    obtain ⟨N,⟨k⟩⟩ := h.extend hr.bundled
    obtain ⟨i',_⟩ := h.elementary A N (k.comp i)
    obtain ⟨j',_⟩ := h.elementary B N (k.comp j)
    exact elementarilyEquivalent_iff.mpr fun q => (i'.map_sentence q).trans (j'.map_sentence q).symm

local instance : groupLang.{u}.IsAlgebraic := fun _ => inferInstanceAs (IsEmpty PEmpty)
local instance : zeroLang.{u}.IsAlgebraic := fun _ => inferInstanceAs (IsEmpty PEmpty)
local instance (K : Type u) : (addLang K).IsAlgebraic := fun _ => inferInstanceAs (IsEmpty PEmpty)

theorem group_complete {E : Set (GroupWord × GroupWord)}
    {T S : groupLang.{u}.Theory} [T.IsUniversal]
    (e : classOf T = groups E) (h : SemanticModelCompanion T S) : S.IsComplete := by
  apply complete_of_products e h
  · exact ⟨groupStr _,inferInstance,fun _ _ _ => Subsingleton.elim _ _,rfl⟩
  · rintro A s ⟨g,_,rfl⟩
    refine ⟨1,?_⟩
    intro n f
    change GroupFn n at f
    cases f with
    | one => rfl
    | inv => exact inv_one
    | mul => exact one_mul _
  · rintro A B s t ⟨g,hA,rfl⟩ ⟨g',hB,rfl⟩
    refine ⟨groupStr _,⟨inferInstance,group_models_prod hA hB,rfl⟩,?_⟩
    intro n f x
    change GroupFn n at f
    cases f <;> rfl

theorem semi_complete {E : Set (Word × Word)}
    {T S : zeroLang.{u}.Theory} [T.IsUniversal]
    (e : classOf T = semis E) (h : SemanticModelCompanion T S) : S.IsComplete := by
  apply complete_of_products e h
  · exact ⟨zeroStr _,inferInstance,fun _ _ _ => Subsingleton.elim _ _,rfl⟩
  · rintro A s ⟨g,_,rfl⟩
    refine ⟨0,?_⟩
    intro n f
    change ZeroFn n at f
    cases f with
    | zero => rfl
    | mul => exact zero_mul _
  · rintro A B s t ⟨g,hA,rfl⟩ ⟨g',hB,rfl⟩
    refine ⟨zeroStr _,⟨inferInstance,SemiGlue.models_prod hA hB,rfl⟩,?_⟩
    intro n f x
    change ZeroFn n at f
    cases f <;> rfl

/-- The two factors may differ here. Apply the evaluation theorem for
additive words separately to the two projections. The scalar alphabet
is empty in the ring case. -/
private theorem additive_models_prod {K : Type v} {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {E : Set (AdditiveWord K × AdditiveWord K)}
    {f : A → A → A} {g : B → B → B} {s : K → A → A} {t : K → B → B}
    (hx : AdditiveModels E f s) (hy : AdditiveModels E g t)
    (act : K → A × B → A × B) (hact : ∀ k x, act k x = (s k x.1, t k x.2)) :
    AdditiveModels E (fun x y : A × B => (f x.1 y.1, g x.2 y.2)) act := by
  intro e he a
  let op (x y : A × B) := (f x.1 y.1, g x.2 y.2)
  have h₁ := AdditiveWord.eval_map (f := op) (s := act) (g := f) (t := s) Prod.fst
    rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun k x => congrArg Prod.fst (hact k x)) a
  have h₂ := AdditiveWord.eval_map (f := op) (s := act) (g := g) (t := t) Prod.snd
    rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun k x => congrArg Prod.snd (hact k x)) a
  exact Prod.ext ((h₁ e.1).trans ((hx e he _).trans (h₁ e.2).symm))
    ((h₂ e.1).trans ((hy e he _).trans (h₂ e.2).symm))

theorem ring_complete {E : Set (RingWord × RingWord)}
    {T S : (addLang PEmpty.{u+1}).Theory} [T.IsUniversal]
    (e : classOf T = rings E) (h : SemanticModelCompanion T S) : S.IsComplete := by
  apply complete_of_products e h
  · exact ⟨addStr (· * ·) PEmpty.elim,inferInstance,fun _ _ _ => Subsingleton.elim _ _,rfl⟩
  · rintro A s ⟨g,_,rfl⟩
    refine ⟨0,?_⟩
    intro n f
    change AddFn PEmpty n at f
    cases f with
    | zero => rfl
    | neg => exact neg_zero
    | add => exact zero_add _
    | mul => exact zero_mul _
    | smul k => exact k.elim
  · rintro A B s t ⟨g,hA,rfl⟩ ⟨g',hB,rfl⟩
    have hp : RingModels E (A × B) :=
      additive_models_prod hA hB Empty.elim (fun k => nomatch k)
    refine ⟨addStr (· * ·) PEmpty.elim,⟨inferInstance,hp,rfl⟩,?_⟩
    intro n f x
    change AddFn PEmpty n at f
    cases f with
    | smul k => exact k.elim
    | _ => rfl

variable {K : Type u} [Field K] {E : Set (AdditiveWord K × AdditiveWord K)}
    {T S : (addLang K).Theory} [T.IsUniversal]

theorem algebra_complete (e : classOf T = algebras K E) (h : SemanticModelCompanion T S) :
    S.IsComplete := by
  apply complete_of_products e h
  · exact ⟨addStr (· * ·) (· • ·),inferInstance,inferInstance,inferInstance,inferInstance,
      fun _ _ _ => Subsingleton.elim _ _,rfl⟩
  · rintro A s ⟨g,l,t,c,_,rfl⟩
    refine ⟨0,?_⟩
    intro n f
    change AddFn K n at f
    cases f with
    | zero => rfl
    | neg => exact neg_zero
    | add => exact zero_add _
    | mul => exact zero_mul _
    | smul k => exact smul_zero k
  · rintro A B s t ⟨g,l,d,c,hA,rfl⟩ ⟨g',l',d',c',hB,rfl⟩
    have hp : AlgebraModels K E (A × B) :=
      additive_models_prod hA hB (· • ·) (fun _ _ => rfl)
    refine ⟨addStr (· * ·) (· • ·),
      ⟨inferInstance,inferInstance,inferInstance,inferInstance,hp,rfl⟩,?_⟩
    intro n f x
    change AddFn K n at f
    cases f <;> rfl

theorem lie_complete (e : classOf T = lies K E) (h : SemanticModelCompanion T S) :
    S.IsComplete := by
  apply complete_of_products e h
  · let _ : LieRing PUnit.{u+1} :=
      { bracket := fun _ _ => PUnit.unit
        add_lie := fun _ _ _ => Subsingleton.elim _ _
        lie_add := fun _ _ _ => Subsingleton.elim _ _
        lie_self := fun _ => Subsingleton.elim _ _
        leibniz_lie := fun _ _ _ => Subsingleton.elim _ _ }
    let _ : LieAlgebra K PUnit.{u+1} :=
      { lie_smul := fun _ _ _ => Subsingleton.elim _ _ }
    exact ⟨addStr (fun x y => ⁅x,y⁆) (· • ·),inferInstance,inferInstance,
      fun _ _ _ => Subsingleton.elim _ _,rfl⟩
  · rintro A s ⟨g,l,_,rfl⟩
    refine ⟨0,?_⟩
    intro n f
    change AddFn K n at f
    cases f with
    | zero => rfl
    | neg => exact neg_zero
    | add => exact zero_add _
    | mul => exact lie_self _
    | smul k => exact smul_zero k
  · rintro A B s t ⟨g,l,hA,rfl⟩ ⟨g',l',hB,rfl⟩
    have hp : LieModels E (A × B) :=
      additive_models_prod hA hB (· • ·) (fun _ _ => rfl)
    refine ⟨addStr (fun x y => ⁅x,y⁆) (· • ·),⟨inferInstance,inferInstance,hp,rfl⟩,?_⟩
    intro n f x
    change AddFn K n at f
    cases f <;> rfl

#print axioms group_complete
#print axioms lie_complete
#print axioms ring_complete
#print axioms algebra_complete
#print axioms semi_complete

end IU.Root.Ch17.JointGroups.Boundary.Olive
