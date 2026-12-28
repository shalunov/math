import RelayUniformColumn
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

def bitDrop (V : ZFCModel.{0}) (π r D i j : V.obj) :=
  ∃ u v, V.mem u D ∧ V.mem v D ∧ Bit V π r i u ∧ Bit V π r u v ∧ Bit V π r v j

def twoUp (V : ZFCModel.{0}) (π r D X j : V.obj) :=
  V.mem j X ∨ ∃ i, V.mem i D ∧ Bit V π r i j ∧
    (V.mem i X ∨ ∃ k, V.mem k X ∧ Bit V π r k i)

theorem columnFounded.three (b : columnFounded V π r D)
    (a : V.sub X D) (n : X ≠ V.empty) :
    ∃ i, V.mem i X ∧ ∀ j, V.mem j X → ¬bitDrop V π r D j i := by
  obtain ⟨Y,h⟩ := V.cut D (push π (push r (push D (V.env X))))
    (fun s => twoUp V (s 1) (s 2) (s 3) (s 4) (s 0))
    (by unfold twoUp Bit Address; int16410)
  change ∀ y, V.mem y Y ↔ V.mem y D ∧ twoUp V π r D X y at h
  have k : V.sub X Y := fun _ z => (h _).mpr ⟨a _ z,.inl z⟩
  have m : Y ≠ V.empty := by
    intro e
    apply n
    apply V.laws.ext
    exact fun _ => ⟨fun z => e ▸ k _ z,fun z => (V.laws.empty_spec _ z).elim⟩
  obtain ⟨y,w,g⟩ := b _ (fun _ j => ((h _).mp j).1) m
  rcases ((h _).mp w).2 with i|⟨z,d,t,u⟩
  · refine ⟨y,i,?_⟩
    rintro j p ⟨z,v,l,q,x',s,e⟩
    exact g v ((h _).mpr ⟨q,.inr ⟨z,l,s,.inr ⟨j,p,x'⟩⟩⟩) e
  apply False.elim
  apply g z _ t
  rcases u with p|⟨j,x',i⟩
  · exact k _ p
  exact (h _).mpr ⟨d,.inr ⟨j,a _ x',i,.inl x'⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
