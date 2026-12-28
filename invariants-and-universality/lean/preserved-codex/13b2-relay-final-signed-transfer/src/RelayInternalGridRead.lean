import RelayInternalGrid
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

theorem Diagram.grid_read (b : Diagram V π Y d r) (a : allNumbers V π r H) (g : Grid V π)
    (u : V.mem p V.omega) :
    gridMatch V π r H p ↔ V.app d p = π := by
  obtain ⟨X,s,m,_⟩ := g
  have row (z) (j : V.mem z π) : ∃ i j k, V.mem i V.omega ∧ V.mem j V.omega ∧
      V.mem k V.omega ∧ Address V π i j k ∧ z = V.ordered (V.ordered i j) k := by
    obtain ⟨_,v,rfl⟩ := m.1 _ j
    obtain ⟨_,_,l,n,rfl⟩ := (s _).mp v
    exact ⟨_,_,_,l,n,(m.2 _ v).1,address_iff.mpr (m.2 _ v).2,rfl⟩
  constructor
  · intro h
    apply V.laws.ext
    intro z
    constructor
    · intro w
      obtain ⟨t,v,rfl⟩ := b.onto _ (b.transitive _ (b.list.2 _ u).1 _ w)
      obtain ⟨_,_,_,l,n,o,j,y⟩ := h.1 t v ((b.bit _ _ v u).mpr w)
      rw [(b.line a v l n o).mp y]
      exact address_iff.mp j
    intro w
    obtain ⟨_,_,_,l,n,o,j,rfl⟩ := row z w
    obtain ⟨_,v,q,y⟩ := h.2 _ _ _ l n o j
    rw [←(b.line a v l n o).mp y]
    exact (b.bit _ _ v u).mp q
  intro e
  constructor
  · intro t v q
    have w := (b.bit _ _ v u).mp q
    rw [e] at w
    obtain ⟨_,_,_,l,n,o,j,y⟩ := row _ w
    exact ⟨_,_,_,l,n,o,j,(b.line a v l n o).mpr y⟩
  intro i j k l n o w
  have z : V.mem (V.ordered (V.ordered i j) k) (V.app d p) := by
    rw [e]
    exact address_iff.mp w
  obtain ⟨t,v,q⟩ := b.onto _ (b.transitive _ (b.list.2 _ u).1 _ z)
  exact ⟨t,v,(b.bit _ _ v u).mpr (by rwa [q]),(b.line a v l n o).mpr q⟩

def numericProbe (V : ZFCModel.{0}) (l : List Formula) (π z x y : V.obj) (β : Prop) :=
  ∃ r D P L B c H i, ∃ s : Fin 24 → V.obj,
    realProbe V l π z x y β r D P L B c H i s ∧ gridMatch V π r H (s 4)

def sectionProbe (V : ZFCModel.{0}) (l : List Formula) (π z x y : V.obj) (β : Prop) :=
  ∃ U Y P L B, ∃ s : Fin 24 → V.obj, Count V Y ∧
    finiteProbe V l z x y β U Y P L B (readWindow s) ∧ s 4 = π

end IU13B2.Dyadic.InternalTree.Loom
