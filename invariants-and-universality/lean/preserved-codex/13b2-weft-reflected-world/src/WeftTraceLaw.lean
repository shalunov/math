import WeftSignedName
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

def GraphTrace (V : ZFCModel.{0}) (Q₀ R₀ A f : V.obj) (G : Set V.obj)
    (j : Inclusion V E) (t : E.obj) :=
  E.mem t (C E) ∧ ∀ x y, V.mem x (C V) → V.mem y (C V) → rootValue V Q₀ R₀ G x y →
    (V.atPair A x y ↔ testPoint E (j.j (V.app f x)) t)

def signTest (V : ZFCModel.{0}) (Q₀ R₀ A f D : V.obj) (G : Set V.obj)
    (j : Inclusion V E) (t : E.obj) (β : Prop) :=
  ∀ u, V.mem u D → flagged V Q₀ R₀ A f G β u → (testPoint E (j.j u) t ↔ β)

theorem graph_signs (h : V.Map f (C V) D) (j : Inclusion V E) (t : E.obj) :
    GraphTrace V Q₀ R₀ A f G j t ↔ E.mem t (C E) ∧
      signTest V Q₀ R₀ A f D G j t True ∧ signTest V Q₀ R₀ A f D G j t False := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro a
    have b (β : Prop) : signTest V Q₀ R₀ A f D G j t β := by
      rintro u _ ⟨x,y,m,n,l,i,k⟩
      rw [←map_at h l]
      exact (a x y m n i).symm.trans k
    exact ⟨b True,b False⟩
  rintro ⟨a,b⟩ x y m n i
  have v := h.2 x m
  by_cases r : V.atPair A x y
  · exact (iff_true_intro r).trans (a _ v.1 ⟨x,y,m,n,v.2,i,iff_true_intro r⟩).symm
  exact (iff_false_intro r).trans (b _ v.1 ⟨x,y,m,n,v.2,i,iff_false_intro r⟩).symm

def bothSigns (V : ZFCModel.{0}) (n m t o : V.obj) :=
  V.sub t o ∧ (∀ u, V.mem u n → testPoint V u t) ∧ (∀ u, V.mem u m → ¬testPoint V u t)

theorem both_uniform : Uniform (fun M s => bothSigns M (s 0) (s 1) (s 2) (s 3)) := by
  unfold bothSigns testPoint
  repeat first | apply description_uniform | apply lit_uniform | apply subF | apply memF | apply con | apply exF | apply allF | apply notF | apply toF

theorem read_sign (M : Presentation O) (g : Generic O G) (β : Prop)
    (h : ∀ u, (extension M g).mem u (g.name N) ↔
      ∃ v, V.mem v D ∧ (checkInclusion M g).j v = u ∧ flagged V Q₀ R₀ A f G β v)
    (t : (extension M g).obj) :
    signTest V Q₀ R₀ A f D G (checkInclusion M g) t β ↔
    ∀ u, (extension M g).mem u (g.name N) → (testPoint (extension M g) u t ↔ β) := by
  constructor
  · intro a u m
    obtain ⟨v,i,rfl,b⟩ := (h _).mp m
    exact a _ i b
  exact fun a _ i b => a _ ((h _).mpr ⟨_,i,rfl,b⟩)

end IU13B2.Dyadic.InternalTree.Loom
