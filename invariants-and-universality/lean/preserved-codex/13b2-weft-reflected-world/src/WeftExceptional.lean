import WeftBothAt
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
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

theorem event_fixed (b : V.mem x (C V)) : Event V (fun t => t = x) := by
  obtain ⟨_,w⟩ := V.relate V.omega (C V) (V.env x)
    (fun s => V.mem (s 0) (s 1) ↔ V.mem (s 0) (s 2)) (by int16410)
  change V.Rel V.omega (C V) _ (fun n t => V.mem n t ↔ V.mem n x) at w
  refine (event_all w ?_).agree ?_
  · intro n _
    have l := bit_event V n
    by_cases p : V.mem n x
    · exact l.agree fun _ _ => (iff_of_eq (iff_true _)).symm.trans (iff_congr Iff.rfl (iff_true_intro p).symm)
    exact l.neg.agree fun _ _ => (iff_of_eq (iff_false _)).symm.trans (iff_congr Iff.rfl (iff_false_intro p).symm)
  intro t m
  refine ⟨fun h => V.laws.ext _ _ fun n => ?_,fun e _ _ => by rw [e]⟩
  exact ⟨fun r => (h _ ((V.laws.power_spec _ _).mp m _ r)).mp r,
    fun r => (h _ ((V.laws.power_spec _ _).mp b _ r)).mpr r⟩

theorem countable_event {P₀ : V.obj → V.obj → Prop} (c : Count V B)
    (a : V.Rel B (C V) R P₀) (h : ∀ i, V.mem i B → Event V (P₀ i)) :
    Event V (fun t => ∃ i, V.mem i B ∧ P₀ i t) := by
  by_cases q : ∃ i, V.mem i B
  · obtain ⟨f,m,o⟩ := onto_of_small c q
    obtain ⟨T,b⟩ := V.relate V.omega (C V) (push f (V.env R))
      (fun s => ∃ x, V.atPair (s 2) (s 0) x ∧ V.atPair (s 3) x (s 1)) (by int16410)
    change V.Rel V.omega (C V) T (fun n t => ∃ x, V.atPair f n x ∧ V.atPair R x t) at b
    have l : V.Rel V.omega (C V) T (fun n t => P₀ (V.app f n) t) := by
      refine ⟨b.1,?_⟩
      intro n t i j
      apply (b.2 _ _ i j).trans
      apply Iff.trans _ (a.2 _ _ (m.2 _ i).1 j)
      exact ⟨fun ⟨_,x,y⟩ => (map_at m x).symm ▸ y,fun y => ⟨_,(m.2 _ i).2,y⟩⟩
    refine (event_some l (fun _ i => h _ (m.2 _ i).1)).agree fun t _ => ?_
    constructor
    · exact fun ⟨_,i,k⟩ => ⟨_,(m.2 _ i).1,k⟩
    rintro ⟨_,i,k⟩
    obtain ⟨_,j,rfl⟩ := o _ i
    exact ⟨_,j,k⟩
  exact (constant_event V False).agree fun _ _ => ⟨False.elim,fun ⟨_,i,_⟩ => q ⟨_,i⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
