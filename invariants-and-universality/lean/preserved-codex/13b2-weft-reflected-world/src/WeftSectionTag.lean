import WeftSectionUp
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

def sectionTag (V : ZFCModel.{0}) (A L K π i S Z U H x u : V.obj) :=
  ∃ L' K', (V.Rel S S L' (fixedEdges V A L K π Z x) ∧ V.Rel S H K' (fixedInputs V A K π U)) ∧
    ∃ v w, v = V.ordered S L' ∧ w = V.ordered K' i ∧ u = V.ordered v w

theorem dTag (V : ZFCModel.{0}) (A L K π i S Z U H x u : Nat) :
    V.D (fun s => sectionTag V (s A) (s L) (s K) (s π) (s i) (s S) (s Z) (s U) (s H) (s x) (s u)) := by
  unfold sectionTag ZFCModel.Rel fixedEdges pinned fixedInputs rowLink Address
  int16410

def atSection (V : ZFCModel.{0}) (A L K π i x u : V.obj) :=
  ∃ L' K', SectionData V A L K π x L' K' ∧ u = description V (V.succ A) L' K' i

theorem section_iff :
    sectionTag V A L K π i (V.succ A) V.empty V.one V.omega x u ↔ atSection V A L K π i x u := by
  constructor
  · rintro ⟨l,k,w,v,t,rfl,rfl,q⟩
    exact ⟨l,k,w,q⟩
  rintro ⟨l,k,w,q⟩
  exact ⟨l,k,w,_,_,rfl,rfl,q⟩

theorem section_unique (b : atSection V A L K π i x u) (c : atSection V A L K π i x v) : u = v := by
  obtain ⟨l,k,w,rfl⟩ := b
  obtain ⟨l',k',h,rfl⟩ := c
  rw [rel_ext w.1 h.1,rel_ext w.2 h.2]

end IU13B2.Dyadic.InternalTree.Loom
