import RelayInternalDirected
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

def onValue (V : ZFCModel.{0}) (π d c x y : V.obj) :=
  ∃ i j, V.atPair d i x ∧ V.atPair d j y ∧ Bit V π c i j

def liveBit (V : ZFCModel.{0}) (π r B i j : V.obj) :=
  ∃ p, V.mem p V.omega ∧ Bit V π r p B ∧ diagramEdge V π r i j p

theorem Diagram.live (b : Diagram V π Y d r) (a : V.mem B V.omega)
    (m : V.mem i V.omega) (n : V.mem j V.omega) :
    liveBit V π r B i j ↔ Read.Live V (V.app d B) (V.app d i) (V.app d j) := by
  constructor
  · rintro ⟨p,v,q,w⟩
    exact ⟨_,(b.bit _ _ v a).mp q,(b.edge m n v).mp w⟩
  rintro ⟨z,q,w⟩
  obtain ⟨p,v,rfl⟩ := b.onto _ (b.transitive _ (b.list.2 _ a).1 _ q)
  exact ⟨p,v,(b.bit _ _ v a).mpr q,(b.edge m n v).mpr w⟩

structure valueTable (V : ZFCModel.{0}) (π r D B c : V.obj) : Prop where
  code : V.mem c (C V)
  total : ∀ i, V.mem i D → ∃ j, V.mem j V.omega ∧ Bit V π c i j
  onto : ∀ j, V.mem j V.omega → ∃ i, V.mem i D ∧ Bit V π c i j
  functional : ∀ i i' j j', V.mem i D → V.mem i' D → V.mem j V.omega → V.mem j' V.omega →
    sameEntry V π r i i' → Bit V π c i j → Bit V π c i' j' → sameEntry V π r j j'
  rule : ∀ i j, V.mem i D → V.mem j V.omega → Bit V π c i j →
    ∀ k, V.mem k V.omega →
      (Bit V π r k j ↔ ∃ u, V.mem u D ∧ liveBit V π r B i u ∧ Bit V π c u k)

def entireRange (V : ZFCModel.{0}) (U B Y : V.obj) :=
  ∀ y, V.mem y Y ↔ ∃ x, V.mem x U ∧ interpret V B x = y

theorem SampleExtension.range (h : SampleExtension M l forms X A U f B Y G) :
    entireRange V U B Y := by
  intro y
  rw [h.domain]
  constructor
  · rintro ⟨x,m,rfl⟩
    exact ⟨_,(h.hull.c.maps.1.2 _ m).1,rfl⟩
  rintro ⟨x,m,rfl⟩
  obtain ⟨t,j,rfl⟩ := h.hull.c.maps.2 _ m
  exact ⟨t,j,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
