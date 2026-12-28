import RelayUniformDecision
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

open IU11121.Hull

def columnFounded (V : ZFCModel.{0}) (π r D : V.obj) :=
  ∀ X, V.sub X D → X ≠ V.empty → ∃ i, V.mem i X ∧ ∀ j, V.mem j X → ¬Bit V π r j i

structure columnLink (V : ZFCModel.{0}) (π r D s T h : V.obj) : Prop where
  real : V.mem h (C V)
  forward : ∀ i, V.mem i D → ∃ j, V.mem j T ∧ Bit V π h i j
  backward : ∀ j, V.mem j T → ∃ i, V.mem i D ∧ Bit V π h i j
  paired : ∀ i j, V.mem i D → V.mem j T → Bit V π h i j → ∀ k m,
    V.mem k D → V.mem m T → Bit V π h k m → (Bit V π r k i ↔ Bit V π s m j)

theorem columnLink.founded (b : columnLink V π r D s T f)
    (w : wellFoundedDiagram V π r) (a : V.mem D (C V)) : columnFounded V π s T := by
  intro X i n
  obtain ⟨Y,h⟩ := V.cut D (push X (push π (V.env f)))
    (fun z => ∃ j, V.mem j (z 1) ∧ Bit V (z 2) (z 3) (z 0) j)
    (by unfold Bit Address; int16410)
  change ∀ y, V.mem y Y ↔ V.mem y D ∧ ∃ j, V.mem j X ∧ Bit V π f y j at h
  have u : V.mem Y (C V) :=
    (V.laws.power_spec _ _).mpr (fun _ y => (V.laws.power_spec _ _).mp a _ ((h _).mp y).1)
  have l : Y ≠ V.empty := by
    intro e
    apply n
    apply V.laws.ext
    intro j
    refine ⟨fun v => ?_,fun z => (V.laws.empty_spec _ z).elim⟩
    obtain ⟨k,d,m⟩ := b.backward _ (i _ v)
    exact (V.laws.empty_spec k (e ▸ (h k).mpr ⟨d,j,v,m⟩)).elim
  obtain ⟨x,y,g⟩ := w _ u l
  obtain ⟨x',j,k,v⟩ := (h _).mp y
  refine ⟨_,k,fun z t p => ?_⟩
  obtain ⟨m,a',c⟩ := b.backward _ (i _ t)
  exact g m ((h _).mpr ⟨a',z,t,c⟩) ((b.paired _ _ x' (i _ k) v _ _ a' (i _ t) c).mpr p)

end IU13B2.Dyadic.InternalTree.Loom
