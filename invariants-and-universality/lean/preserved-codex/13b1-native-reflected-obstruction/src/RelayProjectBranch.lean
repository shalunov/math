import RelayChartPair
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem fourMatrix.branch {P : V.obj → V.obj → Prop} (h : fourMatrix V P)
    (j : Grid V π) (a b : V.obj) (β : Prop) :
    fourMatrix V (fun x y => (pairReal V π a x y ∧ (pairReal V π b x y ↔ β)) ∨
      (¬pairReal V π a x y ∧ P x y)) := by
  obtain ⟨W,k,e⟩ := h
  refine ⟨fun x y u v => (pairReal V π a x y ∧ (pairReal V π b x y ↔ β)) ∨
    (¬pairReal V π a x y ∧ W x y u v),?_,?_⟩
  · intro f g u v p q r t
    have l := pair_real_event j p q a
    exact union_event (l.both (eq_event (pair_real_event j p q b) (constant_event V β)))
      (l.neg.both (k _ _ _ _ p q r t))
  intro x y m n
  have o : V.mem V.empty (C V) := digit_is_real V.laws.infinity.1.1
  dsimp only
  rw [e _ _ m n]
  constructor
  · rintro (b|⟨b,u,r,h⟩)
    · exact ⟨_,o,fun _ _ => .inl b⟩
    exact ⟨_,r,fun v j => .inr ⟨b,h v j⟩⟩
  rintro ⟨u,r,q⟩
  rcases q _ o with h|⟨b,_⟩
  · exact .inl h
  exact .inr ⟨b,u,r,fun v j => ((q v j).resolve_left fun t => b t.1).2⟩

theorem fourMatrix.change {P Q : V.obj → V.obj → Prop} (h : fourMatrix V P)
    (e : ∀ x y, V.mem x (C V) → V.mem y (C V) → (P x y ↔ Q x y)) :
    fourMatrix V Q := by
  obtain ⟨W,k,m⟩ := h
  exact ⟨_,k,fun x y a b => (e _ _ a b).symm.trans (m _ _ a b)⟩

theorem classifies.matrix {s : Nat → V.obj} {mode : Prop} (h : classifies mode β V A π s)
    (d₁ : Grid V π) (t : ∀ i, V.mem (s i) (C V)) :
    fourMatrix V (fun x y => V.atPair A x y ↔ β) := by
  have a₀ := sigmaScene.test V 7 8 9 10 (fun i => i.val+12) 11 2 0 1
    (certifiedProbe mode β) (testedLaws []) pulseQueries β
  have h₀ := (a₀.collapse d₁).freeze t
  apply ((h₀.branch d₁ (s 3) (s 4) β).branch d₁ (s 1) (s 2) β).change
  intro x y u v
  exact (h _ u _ v).symm

end IU13B2.Dyadic.InternalTree.Loom
