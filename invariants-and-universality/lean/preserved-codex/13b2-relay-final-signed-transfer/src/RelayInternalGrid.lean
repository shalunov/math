import RelayInternalWindows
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

def diagramPair (V : ZFCModel.{0}) (π r i j k : V.obj) :=
  diagramSat V π r V.omega (push i (push j (V.env k))) (IU11121.Forcing.Syntax.ordered 0 1 2)

theorem Diagram.ordered (b : Diagram V π Y d r) (t : V.mem i V.omega)
    (a : V.mem j V.omega) (c : V.mem k V.omega) :
    diagramPair V π r i j k ↔ V.app d k = V.ordered (V.app d i) (V.app d j) := by
  let s := push i (push j (V.env k))
  have e (l) : V.mem (s l) V.omega := by
    rcases l with _|(_|_) <;> first | exact t | exact a | exact c
  exact (b.sat b.all _ s e).trans (inside_ordered b.transitive (V.app d ∘ s) 0 1 2
    (b.list.2 _ t).1 (b.list.2 _ a).1 (b.list.2 _ c).1)

def gridLine (V : ZFCModel.{0}) (π r H t i j k : V.obj) :=
  ∃ a b x y, V.mem a V.omega ∧ V.mem b V.omega ∧ V.mem x V.omega ∧ V.mem y V.omega ∧
    Bit V π H i a ∧ Bit V π H j b ∧ Bit V π H k y ∧
    diagramPair V π r a b x ∧ diagramPair V π r x y t

def gridMatch (V : ZFCModel.{0}) (π r H p : V.obj) :=
  (∀ t, V.mem t V.omega → Bit V π r t p →
    ∃ i j k, V.mem i V.omega ∧ V.mem j V.omega ∧ V.mem k V.omega ∧
      Address V π i j k ∧ gridLine V π r H t i j k) ∧
  ∀ i j k, V.mem i V.omega → V.mem j V.omega → V.mem k V.omega → Address V π i j k →
    ∃ t, V.mem t V.omega ∧ Bit V π r t p ∧ gridLine V π r H t i j k

theorem Diagram.line (b : Diagram V π Y d r) (a : allNumbers V π r H)
    (u : V.mem t V.omega) (i' : V.mem i V.omega) (j' : V.mem j V.omega) (k' : V.mem k V.omega) :
    gridLine V π r H t i j k ↔ V.app d t = V.ordered (V.ordered i j) k := by
  constructor
  · rintro ⟨_,_,_,_,n,m,l,o,q,p,y,x,z⟩
    rw [(b.ordered l o u).mp z,(b.ordered n m l).mp x,(b.number_iff a i' n).mp q,
      (b.number_iff a j' m).mp p,(b.number_iff a k' o).mp y]
  intro w
  have z := (b.list.2 _ u).1
  rw [w] at z
  obtain ⟨l,o⟩ := components b.transitive z
  obtain ⟨n,m⟩ := components b.transitive l
  obtain ⟨a₀,i₀,i₁⟩ := b.onto _ n
  obtain ⟨b₀,j₀,j₁⟩ := b.onto _ m
  obtain ⟨x,x₀,x₁⟩ := b.onto _ l
  obtain ⟨y,y₀,y₁⟩ := b.onto _ o
  exact ⟨_,_,_,_,i₀,j₀,x₀,y₀,(b.number_iff a i' i₀).mpr i₁,(b.number_iff a j' j₀).mpr j₁,
    (b.number_iff a k' y₀).mpr y₁,(b.ordered i₀ j₀ x₀).mpr (by rw [x₁,i₁,j₁]),
    (b.ordered x₀ y₀ u).mpr (by rw [x₁,y₁,w])⟩

end IU13B2.Dyadic.InternalTree.Loom
