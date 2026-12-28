import RelayInternalPersistence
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

def diagramEdge (V : ZFCModel.{0}) (π r L i j : V.obj) :=
  diagramSat V π r V.omega (push L (push i (V.env j))) (IU11121.Forcing.Syntax.entry 0 1 2)

def diagramDense (V : ZFCModel.{0}) (π r P L D : V.obj) :=
  diagramSat V π r V.omega (push P (push L (V.env D))) ownDense

theorem Diagram.edge (b : Diagram V π Y d r) (t : V.mem L V.omega)
    (a : V.mem i V.omega) (c : V.mem j V.omega) :
    diagramEdge V π r L i j ↔ V.atPair (V.app d L) (V.app d i) (V.app d j) := by
  let s := push L (push i (V.env j))
  have e (k) : V.mem (s k) V.omega := by
    rcases k with _|(_|_) <;> first | exact t | exact a | exact c
  exact (b.sat b.all _ s e).trans (inside_entry b.transitive (V.app d ∘ s) 0 1 2
    (b.list.2 _ t).1 (b.list.2 _ a).1 (b.list.2 _ c).1)

theorem Diagram.dense (b : Diagram V π Y d r) (t : V.mem P V.omega)
    (a : V.mem L V.omega) (c : V.mem D V.omega) :
    diagramDense V π r P L D ↔ DenseOn V (V.app d P) (V.app d L) (V.app d D) := by
  let s := push P (push L (V.env D))
  have e (k) : V.mem (s k) V.omega := by
    rcases k with _|(_|_) <;> first | exact t | exact a | exact c
  exact (b.sat b.all _ s e).trans (inside_dense b.transitive (V.app d ∘ s)
    (b.list.2 _ t).1 (b.list.2 _ a).1 (b.list.2 _ c).1)

structure diagramGeneric (V : ZFCModel.{0}) (π r U P L B : V.obj) : Prop where
  valid : ∀ i, V.mem i V.omega → Bit V π r i B → V.mem i U ∧ Bit V π r i P
  hits : ∃ i, V.mem i V.omega ∧ Bit V π r i B
  weak : ∀ i j, V.mem i V.omega → V.mem j U → Bit V π r i B →
    Bit V π r j P → diagramEdge V π r L i j → Bit V π r j B
  joint : ∀ i j, V.mem i V.omega → V.mem j V.omega → Bit V π r i B → Bit V π r j B →
    ∃ k, V.mem k V.omega ∧ Bit V π r k B ∧ diagramEdge V π r L k i ∧ diagramEdge V π r L k j
  dense : ∀ D, V.mem D U → diagramDense V π r P L D →
    ∃ i, V.mem i V.omega ∧ Bit V π r i B ∧ Bit V π r i D

end IU13B2.Dyadic.InternalTree.Loom
