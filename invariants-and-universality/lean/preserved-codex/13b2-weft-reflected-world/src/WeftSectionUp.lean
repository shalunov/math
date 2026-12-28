import WeftRowLink
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}

theorem section_up (e : Inclusion V E) (d : Grid V π) (w : SectionData V A L K π x L' K') :
    SectionData E (e.j A) (e.j L) (e.j K) (e.j π) (e.j x) (e.j L') (e.j K') := by
  have o : e.j V.one = E.one := (e.succ _).trans (congrArg E.succ e.zero)
  unfold SectionData
  rw [← e.succ,← e.natural,← o,← e.zero]
  constructor
  · apply relation_lift e w.1
    intro i j
    unfold fixedEdges
    rw [e.mem,e.mem,e.graph,pinned_old e d]
    exact and_congr Iff.rfl (or_congr Iff.rfl (and_congr ⟨e.inj _ _,congrArg e.j⟩ Iff.rfl))
  apply relation_lift e w.2
  intro i j
  unfold fixedInputs
  rw [e.mem,row_link_old e d]

def pairedTest (V : ZFCModel.{0}) (A L K π i x y : V.obj) :=
  ∃ t, V.mem t (C V) ∧ JoinBits V π x y t ∧ Lit V A L K t i

theorem section_test (e : Inclusion V E) (d : Grid V π) (w : SectionData V A L K π x L' K')
    (a : Circuit V A L R f) (b : V.mem i A) {u : E.obj} (r : E.mem u (C E)) :
    testPoint E (e.j (description V (V.succ A) L' K' i)) u ↔
    pairedTest E (e.j A) (e.j L) (e.j K) (e.j π) (e.j i) (e.j x) u := by
  simp only [description,e.ordered,e.succ]
  apply (describe_point E _ _ _ _ _).trans
  have h {t : E.obj} := section_value (t := t) (a.up e) (section_up e d w) r ((e.mem _ _).mpr b)
  constructor
  · intro q
    obtain ⟨t,c,k⟩ := join_bits (grid_up d e) (e.j x) u
    exact ⟨t,c,k,(h k).mp q⟩
  rintro ⟨_,_,j,v⟩
  exact (h j).mpr v

end IU13B2.Dyadic.InternalTree.Loom
