import RelayDecide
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

def SomeCuts (V : ZFCModel.{0}) (P L : V.obj) (J : Ter V) (A : V.obj) :=
  ∀ x y, V.mem x A → V.mem y A →
    ∃ B, V.mem B A ∧ DenseTest V J P L x y B

theorem enough_cuts (h : Universe V k χ H) (p : V.mem P H) (L : V.obj) (J : Ter V)
    (d : ∀ a b c i, V.D (fun s => J (s a) (s b) (s c) (s i))) :
    Enough V H (SomeCuts V P L J) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,r⟩ := V.relate T H (push P (V.env L))
    (fun s => ∃ x y, s 0 = V.ordered x y ∧ DenseTest V J (s 2) (s 3) x y (s 1)) (by
      apply D.some; apply D.some; apply D.both; apply D.orderedEq; unfold DenseTest
      apply D.every; apply D.iff; apply D.atom; apply D.both; apply D.atom; apply d)
  apply (Fragment.collect t r).apply
  intro A _ g x y a b
  obtain ⟨_,u⟩ := V.cut P (push L (push x (V.env y)))
    (fun e => J (e 1) (e 0) (e 2) (e 3)) (d 1 0 2 3)
  obtain ⟨_,m,_,_,v,l⟩ := g _ _ a b ⟨_,h.subset p (fun _ z => ((u _).mp z).1),x,y,rfl,u⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) v
  exact ⟨_,m,l⟩

structure NameCuts (V : ZFCModel.{0}) (H P L A : V.obj) : Prop where
  tests : SomeCuts V P L (Test V) A
  forks : SomeCuts V P L (Fork V) A
  offer : Finds3 V H (Offer V L) A
  reject : Finds3 V H (RejectChild V L) A

theorem name_cuts (h : Universe V k χ H) (p : V.mem P H) (L : V.obj) :
    Enough V H (NameCuts V H P L) := by
  have s := enough_cuts h p L (Test V) (dTest V)
  have t := enough_cuts h p L (Fork V) (dFork V)
  have u := find3 V H (Offer V) L (InternalTree.dOffer V)
  have v := find3 V H (RejectChild V) L (dRejectChild V)
  exact ((s.both t).both (u.both v)).apply fun _ _ w =>
    ⟨w.1.1,w.1.2,w.2.1,w.2.2⟩

structure NameSlice (M : Presentation O) (H A U f : V.obj) (forms : List Formula)
    (G : Set V.obj) : Prop where
  sub : V.isTrans H
  c : Collapse V H A U f forms
  cuts : NameCuts V H M.carrier M.edges A
  gen : LocalFilter V M.carrier M.edges A G

end IU13B2.Dyadic.InternalTree.Loom
