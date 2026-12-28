import WeftTruthGates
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
variable {α β₀ δ ρ Ω : V.obj}
variable {P₀ Q₁ : V.obj → Prop} {Φ : V.obj → V.obj → Prop}

theorem drawn_some (a : Panel V N S) (c : Count V X) (w : V.Rel X (C V) R Φ)
    (h : ∀ i, V.mem i X → drawn V S (Φ i)) :
    drawn V S (fun x => ∃ i, V.mem i X ∧ Φ i x) := by
  obtain ⟨T,q⟩ := V.relate X S (push (C V) (V.env R))
    (fun s => ∀ x, V.mem x (s 2) → (V.mem x (s 1) ↔ V.atPair (s 3) (s 0) x)) (by int16410)
  change V.Rel X S T (fun i B => ∀ x, V.mem x (C V) → (V.mem x B ↔ V.atPair R i x)) at q
  obtain ⟨f,m,b⟩ := select q fun i v => by
    obtain ⟨B,j,r⟩ := h i v
    exact ⟨B,j,fun x t => (r _ t).trans (w.2 _ _ v t).symm⟩
  obtain ⟨Y,y⟩ := image_graph m
  obtain ⟨l,d,u⟩ := y c
  refine drawn_congr (drawn_neg a (drawn_none a l d)) fun x t => not_not.trans ?_
  constructor
  · rintro ⟨B,v,i⟩
    obtain ⟨z,k,rfl⟩ := (u _).mp v
    exact ⟨z,k,(w.2 _ _ k t).mp ((b z k _ t).mp i)⟩
  rintro ⟨i,k,v⟩
  exact ⟨_,(u _).mpr ⟨_,k,rfl⟩,(b i k _ t).mpr ((w.2 _ _ k t).mpr v)⟩

theorem drawn_all (a : Panel V N S) (c : Count V X) (w : V.Rel X (C V) R Φ)
    (h : ∀ i, V.mem i X → drawn V S (Φ i)) :
    drawn V S (fun x => ∀ i, V.mem i X → Φ i x) := by
  obtain ⟨T,q⟩ := V.relate X (C V) (V.env R)
    (fun s => ¬V.atPair (s 2) (s 0) (s 1)) (by int16410)
  have t : V.Rel X (C V) T (fun i x => ¬Φ i x) :=
    ⟨q.1,fun i x b v => (q.2 _ _ b v).trans (not_congr (w.2 i x b v))⟩
  refine drawn_congr (drawn_neg a (drawn_some a c t fun _ m => drawn_neg a (h _ m))) fun _ _ => ?_
  exact ⟨fun b i m => by_contra fun k => b ⟨i,m,k⟩,fun b ⟨i,m,k⟩ => k (b i m)⟩

end IU13B2.Dyadic.InternalTree.Loom
