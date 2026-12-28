import RelayRejectionAtCut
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

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

structure Clock (V : ZFCModel.{0}) (A Z f δ : V.obj) : Prop where
  map : V.Map f A Z
  starts : V.app f V.empty = V.empty
  inside : ∀ i, V.mem i A → V.mem i δ → V.mem (V.app f i) V.omegaTwo
  moves : ∀ i, V.mem i A → V.mem i δ → V.app f (V.succ i) = V.succ (V.app f i)
  order : ∀ i j, V.mem i A → V.mem j A → V.sub i j → V.mem i δ → (V.mem j δ ∨ j = δ) →
    V.sub (V.app f i) (V.app f j)

theorem Reindex.clock (w : Reindex V P L k χ H A U f D forms) :
    Clock V A U f V.omegaTwo :=
  ⟨w.pick.1.c.maps.1,w.pick.1.c.digit V.laws.infinity.1.1,
   fun _ a i => (w.shorter a i).2.2.1,fun _ a i => (w.shorter a i).2.2.2,
   fun _ _ a b l _ _ => CollapseSub w.pick.1.c a b l⟩

theorem reverse_times (c : Collapse V H A U f forms) (z : V.mem V.empty A)
    (X : V.obj) :
    ∃ ρ, V.Map ρ X A ∧ ∀ a, V.mem a A → V.mem (V.app f a) X → V.app ρ (V.app f a) = a := by
  obtain ⟨_,h⟩ := V.relate X A (push U (push f (V.env V.empty)))
    (fun s => V.atPair (s 3) (s 1) (s 0) ∨ (¬ V.mem (s 0) (s 2) ∧ s 1 = s 4)) (by int16410)
  obtain ⟨ρ,r,t⟩ := select h (by
    intro i _
    by_cases m : V.mem i U
    · obtain ⟨a,a₀,rfl⟩ := c.maps.2 _ m
      exact ⟨_,a₀,.inl (c.maps.1.2 _ a₀).2⟩
    exact ⟨_,z,.inr ⟨m,rfl⟩⟩)
  refine ⟨_,r,?_⟩
  intro a a₀ m
  have n := (r.2 _ m).1
  rcases t _ m with l|l
  · exact c.injective _ _ n a₀ (map_at c.maps.1 l)
  exact (l.1 (c.maps.1.2 _ a₀).1).elim

end IU13B2.Dyadic.InternalTree.Loom
