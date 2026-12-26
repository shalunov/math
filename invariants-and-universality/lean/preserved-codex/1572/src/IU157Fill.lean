module
public import IU157Mixers

/-! Completing three prescribed corners of the mixers from §15.7.1.
The group and additive cases retain exactly those mixers. The semigroup
case retains the quotient and its map, extending the rectangle relation. -/

@[expose] public section
open FirstOrder FirstOrder.Language
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Olive

def CanFill {L : Language.{u,u}} (C : Class L) : Prop :=
  ∀ (M : Type u) [s : L.Structure M], C M s →
    ∃ (B : Type u) (t : L.Structure (B × B)), letI := t
      C (B × B) t ∧ ∃ m : Mixer L M B, ∀ y z w : M, ∃ x, m.R x y z w

/-- Apply a Mal'cev term to the parallel, constant and diagonal rectangles.
Closure under terms holds even when the output map uses a quotient. -/
private theorem fill_of_term {L : Language.{u,u}} {C : Class L} (mix : CanMix C)
    (p : L.Term (Fin 3))
    (laws : ∀ (M : Type u) [s : L.Structure M], C M s → ∀ a b : M,
      p.realize ![a,b,b] = a ∧ p.realize ![b,b,a] = a) : CanFill C := by
  intro M s hM
  obtain ⟨B,t,hB,⟨m⟩⟩ := mix M hM
  let := t
  refine ⟨B,t,hB,m,?_⟩
  intro y z w
  have r := m.term_rect p ![y,w,z] ![y,w,w] ![w,w,z] ![w,w,w] (by
    intro i
    refine Fin.cases (m.patch.parallel y w) ?_ i
    intro j
    refine Fin.cases (m.patch.diag w w) ?_ j
    intro k
    exact Fin.cases (m.patch.diag z w) (fun i => i.elim0) k)
  rw [(laws M hM y w).1, (laws M hM z w).2, (laws M hM w w).1] at r
  exact ⟨_,r⟩

theorem group_fill {E : Set (GroupWord × GroupWord)} (h : GroupLaw.{u} E) :
    CanFill (groups.{u} E) := by
  let p : groupLang.{u}.Term (Fin 3) :=
    .func GroupFn.mul ![.func GroupFn.mul ![.var 0, .func GroupFn.inv ![.var 1] ], .var 2]
  apply fill_of_term (group_mix h) p
  rintro M s ⟨g,_,rfl⟩ a b
  change a * b⁻¹ * b = a ∧ b * b⁻¹ * a = a
  simp

private def addCorner (K : Type u) : (addLang K).Term (Fin 3) :=
  .func AddFn.add ![.func AddFn.add ![.var 0, .func AddFn.neg ![.var 1] ], .var 2]

private theorem addCorner_laws {K M : Type u} [AddCommGroup M]
    (f : M → M → M) (r : K → M → M) (a b : M) :
    letI := addStr f r
    (addCorner K).realize ![a,b,b] = a ∧ (addCorner K).realize ![b,b,a] = a := by
  change a + -b + b = a ∧ b + -b + a = a
  simp

theorem ring_fill {E : Set (RingWord × RingWord)} (h : RingLaw.{u} E) :
    CanFill (rings.{u} E) := by
  apply fill_of_term (ring_mix h) (addCorner _)
  rintro M s ⟨g,_,rfl⟩ a b
  exact addCorner_laws (· * ·) PEmpty.elim a b

variable {K : Type u} [Field K] {E : Set (AdditiveWord K × AdditiveWord K)}

theorem lie_fill (h : LieLaw E) : CanFill (lies K E) := by
  apply fill_of_term (lie_mix h) (addCorner K)
  rintro M s ⟨g,l,_,rfl⟩ a b
  exact addCorner_laws (fun x y => ⁅x,y⁆) ((· • ·) : K → M → M) a b

theorem algebra_fill (h : AlgebraLaw E) : CanFill (algebras K E) := by
  apply fill_of_term (algebra_mix h) (addCorner K)
  rintro M s ⟨g,l,t,c,_,rfl⟩ a b
  exact addCorner_laws (· * ·) ((· • ·) : K → M → M) a b

namespace SemiGlue

open scoped Classical
variable {A : Type u} [SemigroupWithZero A]

/-- In the quotient collapsing the annihilator, prescribe the reduced
corner by a total operation with the two Mal'cev identities. -/
private def fullRect (x y z w : A) : Prop :=
  reduce x = if reduce z = reduce w then reduce y else reduce z

private theorem fullPatch : Patch (fullRect (A := A)) (fun x y z => mk (x,y,z)) where
  diag x y := by
    unfold fullRect
    split
    · assumption
    · rfl
  parallel x y := by simp [fullRect]
  cancel := by
    intro x y z w t a h k
    have he : reduce x = reduce t := h.trans k.symm
    have aux : rect x t t t := .inl ⟨he,rfl⟩
    exact patch.cancel aux (patch.diag t t)
  separate := patch.separate

end SemiGlue

open SemiGlue in
theorem semi_fill {E : Set (Word × Word)} (h : TripleLaw.{u} E) :
    CanFill (semis.{u} E) := by
  classical
  rintro M s ⟨g,hM,rfl⟩
  let := zeroStr M
  let := zeroStr (Q M × Q M)
  let m : Mixer zeroLang M (Q M) := {
    R := fullRect
    q := fun x y z => mk (x,y,z)
    patch := fullPatch
    rect := by
      intro n f x y z w _
      change ZeroFn n at f
      cases f with
      | zero => exact fullPatch.diag 0 0
      | mul =>
        change fullRect (x 0 * x 1) (y 0 * y 1) (z 0 * z 1) (w 0 * w 1)
        simp only [fullRect, reduce_product (h M hM), ↓reduceIte]
    mix := by
      intro n f x y z a b c
      change ZeroFn n at f
      cases f with
      | zero => rfl
      | mul =>
        exact Prod.ext (mk_mul (x 0,y 0,z 0) (x 1,y 1,z 1)).symm
          (mk_mul (a 0,b 0,c 0) (a 1,b 1,c 1)).symm }
  refine ⟨Q M,zeroStr _,⟨inferInstance,models_prod (models hM) (models hM),rfl⟩,m,?_⟩
  intro y z w
  change ∃ x, fullRect x y z w
  by_cases hz : reduce z = reduce w
  · exact ⟨y, (ite_eq_left hz).symm⟩
  · exact ⟨z, (ite_eq_right hz).symm⟩

#print axioms group_fill
#print axioms ring_fill
#print axioms algebra_fill
#print axioms lie_fill
#print axioms semi_fill

end IU.Root.Ch17.JointGroups.Boundary.Olive
