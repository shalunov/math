import IU13BHullEntries

namespace IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}


def Packed (V : ZFCModel.{0}) (W j f p q : V.obj) :=
  (∀ z, V.mem z q → ∃ x v, V.mem x W ∧ V.atPair p x v ∧
    z = V.ordered (V.app j x) (V.app f v)) ∧
  ∀ x v, V.mem x W → V.atPair p x v → V.atPair q (V.app j x) (V.app f v)

theorem pack (s : Spine V A a d W t j) (h : Collapse V H A T f l₀)
    (m : Packet V A d p) : ∃ q, Packed V W j f p q := by
  obtain ⟨q,r⟩ := V.relate t T (push j (push f (V.env p)))
    (fun e => ∃ x v, V.atPair (e 2) x (e 0) ∧ V.atPair (e 3) v (e 1) ∧ V.atPair (e 4) x v)
    (by int16410)
  change V.Rel t T q (fun i u => ∃ x v, V.atPair j x i ∧ V.atPair f v u ∧ V.atPair p x v) at r
  refine ⟨q,?_,?_⟩
  · intro z a
    obtain ⟨i,u,b,c,rfl⟩ := r.1 _ a
    obtain ⟨x,v,k,l,n⟩ := (r.2 _ _ b c).mp a
    exact ⟨x,v,(pair_domain s.onto.1 k).1,n,
      congrArg₂ V.ordered (map_at s.onto.1 k).symm (map_at h.maps.1 l).symm⟩
  intro x v i n
  obtain ⟨w,y⟩ := s.onto.1.2 _ i
  obtain ⟨b,c⟩ := h.maps.1.2 _ (m.location _ _ n).2.2
  exact (r.2 _ _ w b).mpr ⟨x,v,y,c,n⟩

theorem Packed.entry (k : Packed V W j f p q) (s : Spine V A a d W t j)
    (h : Collapse V H A T f l₀) (m : Packet V A d p) (u : V.mem x W) (b : V.mem v A) :
    V.atPair q (V.app j x) (V.app f v) ↔ V.atPair p x v := by
  refine ⟨?_,k.2 _ _ u⟩
  intro n
  obtain ⟨z,w,l,r,e⟩ := k.1 _ n
  obtain ⟨e₁,e₂⟩ := ordered_inj (M := V) e
  obtain rfl := s.inj _ _ u l e₁
  obtain rfl := h.injective _ _ b (m.location _ _ r).2.2 e₂
  exact r

theorem Packed.prefix (k : Packed V W j f p q) (s : Spine V A a d W t j)
    (u : V.mem x W) (r₁ : Bank13B2.Prefix V p x r)
    (r₂ : Bank13B2.Prefix V q (V.app j x) y) : Packed V W j f r y := by
  constructor
  · intro z l
    obtain ⟨b,i,v,e,c⟩ := (r₂ z).mp l
    obtain ⟨n,w,m,g,rfl⟩ := k.1 _ b
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ⟨n,w,m,(r₁ _).mpr ⟨g,n,w,rfl,(s.order _ _ m u).mp c⟩,rfl⟩
  intro i v m b
  exact (r₂ _).mpr ⟨k.2 _ _ m ((r₁ _).mp b).1,_,_,rfl,
    (s.order _ _ m u).mpr (prefix_early r₁ i ⟨v,b⟩)⟩

end IU13B1.Hulls
