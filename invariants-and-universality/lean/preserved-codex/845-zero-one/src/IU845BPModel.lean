import IU845Receiver
import IU892MObjects
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}

namespace Category
open FirstOrder FirstOrder.Language
def renameBP : IU.SmallTests.L →ᴸ L where
  onFunction := fun _ f => Empty.elim f
  onRelation := fun {_} h => by cases h; exact Sym.mem
@[instance_reducible] def modelBP : IU.SmallTests.L.Structure M := renameBP.reduct M
attribute [local instance] modelBP

theorem schema (p : M → Prop) (h : IU.SmallTests.Def1 p) :
    (Set.univ : Set M).Definable₁ L {x | p x} := by
  obtain ⟨φ,e⟩ := h
  let R : M ⊕ Unit → (Set.univ : Set M) ⊕ Fin 1 :=
    Sum.elim (fun i => .inl ⟨i,trivial⟩) (fun _ => .inr 0)
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨(renameBP.onFormula φ).relabel R,Set.ext fun v => ?_⟩
  have eq : Sum.elim (Subtype.val : ↥(Set.univ : Set M) → M) v ∘ R =
      Sum.elim id (fun _ => v 0) := by funext i; cases i <;> rfl
  simp only [Set.mem_ofPred_eq,Formula.realize_relabel,LHom.realize_onFormula,eq]
  exact (e (v 0)).symm

theorem schema2 (p : M → M → Prop) (h : IU.SmallTests.Def2 p) :
    (Set.univ : Set M).Definable₂ L {x | p x.1 x.2} := by
  obtain ⟨φ,e⟩ := h
  let R : (M ⊕ Unit) ⊕ Unit → (Set.univ : Set M) ⊕ Fin 2 :=
    Sum.elim (Sum.elim (fun i => .inl ⟨i,trivial⟩) (fun _ => .inr 0)) (fun _ => .inr 1)
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨(renameBP.onFormula φ).relabel R,Set.ext fun v => ?_⟩
  have eq : Sum.elim (Subtype.val : ↥(Set.univ : Set M) → M) v ∘ R =
      Sum.elim (Sum.elim id (fun _ => v 0)) (fun _ => v 1) := by
    funext i
    rcases i with ((_ | _) | _) <;> rfl
  simp only [Set.mem_ofPred_eq,Formula.realize_relabel,LHom.realize_onFormula,eq]
  exact (e (v 0) (v 1)).symm

theorem inductiveOut (Z : ZF M) (h : InductiveSet A) : IU.SmallTests.InductiveSet A := by
  refine ⟨h.1,?_⟩
  intro x y xa sy
  obtain ⟨t,st,ta⟩ := h.2 x xa
  exact Z.succEq st sy ▸ ta

theorem zfBP (Z : ZF M) : IU.SmallTests.ZF M := by
  obtain ⟨a,h⟩ := Z.infinity
  exact ⟨fun {_ _} => Z.ext _ _,Z.empty,Z.pair,Z.union,Z.power,⟨a,inductiveOut Z h⟩,
    Z.regular,fun a P d => Z.sep a P (schema P d),fun a P d => Z.repl a P (schema2 P d)⟩

theorem omegaBP (Z : ZF M) (hw : Omega w) : IU.SmallTests.Omega w := by
  refine ⟨inductiveOut Z hw.1,?_⟩
  intro a ha
  apply hw.2 a
  refine ⟨ha.1,?_⟩
  intro i ia
  obtain ⟨t,st⟩ := (zfBP Z).succ i
  exact ⟨t,st,ha.2 i t ia st⟩

theorem op : OP x y p ↔ IU.SmallTests.OP p x y := by
  constructor
  · rintro ⟨s,t,hs,ht,e⟩
    exact ⟨s,t,fun a => (hs a).trans or_self_iff,ht,e⟩
  · rintro ⟨s,t,hs,ht,e⟩
    exact ⟨s,t,fun a => (hs a).trans or_self_iff.symm,ht,e⟩

theorem get : At f x y ↔ IU.SmallTests.Get f x y :=
  ⟨fun ⟨p,pf,h⟩ => ⟨p,op.mp h,pf⟩,fun ⟨p,h,pf⟩ => ⟨p,pf,op.mpr h⟩⟩

theorem graphBP : IU844.Graph f A ↔ IU.SmallTests.Graph f A := by
  constructor
  · intro gf
    refine ⟨?_,?_,fun _ _ _ ux uy => gf.unique (get.mpr ux) (get.mpr uy)⟩
    · intro p pf
      obtain ⟨x,y,xa,h⟩ := gf.1 p pf
      exact ⟨x,y,xa,op.mp h⟩
    · intro x xa
      obtain ⟨y,xy⟩ := gf.total xa
      exact ⟨y,get.mp xy⟩
  · intro gf
    constructor
    · intro p pf
      obtain ⟨x,y,xa,h⟩ := gf.1 p pf
      exact ⟨x,y,xa,op.mpr h⟩
    · intro x xa
      obtain ⟨y,xy⟩ := gf.2.1 x xa
      exact ⟨y,get.mpr xy,fun k xk => gf.2.2 _ _ _ (get.mp xk) xy⟩

theorem mapsBP : IU844.Maps f A B ↔ IU.SmallTests.MapTo f A B :=
  ⟨fun h => ⟨graphBP.mp h.1,fun x y xy =>
    h.2 x y (h.1.domain (get.mpr xy)) (get.mpr xy)⟩,
   fun h => ⟨graphBP.mpr h.1,fun x y _ xy => h.2 x y (get.mp xy)⟩⟩
end Category
end IU845.Join
