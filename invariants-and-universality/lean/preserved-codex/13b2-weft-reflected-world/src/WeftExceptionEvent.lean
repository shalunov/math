import WeftExceptional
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

theorem exceptional_event (v : vertical V A) (c : Count V B) (a : BorelMap V f)
    (b : BorelMap V g) : Event V (fun t => V.mem (V.app f t) B ∧ V.atPair A (V.app f t) (V.app g t)) := by
  obtain ⟨R,r⟩ := V.relate B (C V) (push f (push g (V.env A)))
    (fun s => V.atPair (s 2) (s 1) (s 0) ∧ ∃ y, V.atPair (s 3) (s 1) y ∧ V.atPair (s 4) (s 0) y)
    (by int16410)
  change V.Rel B (C V) R (fun x t => V.atPair f t x ∧ ∃ y, V.atPair g t y ∧ V.atPair A x y) at r
  have p (x t) (m : V.mem t (C V)) :
      (V.atPair f t x ∧ ∃ y, V.atPair g t y ∧ V.atPair A x y) ↔
        V.app f t = x ∧ V.atPair A x (V.app g t) := by
    constructor
    · rintro ⟨k,_,l,w⟩
      rw [map_at a.1 k,map_at b.1 l]
      exact ⟨rfl,w⟩
    rintro ⟨rfl,w⟩
    exact ⟨(a.1.2 _ m).2,_,(b.1.2 _ m).2,w⟩
  refine (countable_event c r ?_).agree ?_
  · intro x _
    by_cases u : V.mem x (C V)
    · obtain ⟨D,w,k⟩ := v _ u
      have e : Event V (V.atPair A x) := ⟨D,w,k⟩
      exact ((pull_event a (event_fixed u)).both (pull_event b e)).agree fun _ m => (p _ _ m).symm
    exact (constant_event V False).agree fun _ _ =>
      ⟨False.elim,fun h => u (pair_domain a.1 h.1).2⟩
  intro t m
  constructor
  · rintro ⟨x,u,y⟩
    obtain ⟨rfl,k⟩ := (p _ _ m).mp y
    exact ⟨u,k⟩
  exact fun ⟨u,y⟩ => ⟨_,u,(p _ _ m).mpr ⟨rfl,y⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
