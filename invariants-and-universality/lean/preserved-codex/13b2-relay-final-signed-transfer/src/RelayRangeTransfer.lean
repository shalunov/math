import RelayRangeSlots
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

theorem transfer_signs {F π A i : E.obj} (h : ∀ mode β, transfer (classifies mode β) E F π A i)
    (w : earlierRows E F i) (e : Inclusion V E) (B : V.obj)
    (u : E.app F i = e.j (C V)) (base : ∃ b, Grid V b ∧ e.j b = π)
    (graph : ∀ x y, V.mem x (C V) → V.mem y (C V) →
      (V.atPair B x y ↔ E.atPair A (e.j x) (e.j y)))
    (s : mountedSigns V B) : mountedSigns E A := by
  obtain ⟨d,z,a,b,c,k,m,n,g,x₀,x₁,x₂,x₃,x₄,x₅,x₆,x₇,x₈,t,x₉,v⟩ := s
  have nat (x) (y : V.mem x V.omega) : E.mem (e.j x) E.omega := by
    rw [←e.natural]
    exact (e.mem _ _).mpr y
  have r₆ : E.mem (mapPlate e m).D (C E) := old_real e x₆
  refine ⟨e.j d,e.j z,e.j a,e.j b,e.j c,e.j k,mapPlate e m,e.j n,grid_up g e,old_real e x₀,
    old_real e x₁,old_real e x₂,old_real e x₃,old_real e x₄,old_real e x₅,r₆,
    nat _ x₇,nat _ x₈,fun i => nat _ (t i),nat _ x₉,?_⟩
  intro x y u₀ u₁ β
  have test := h (registered V d z) β w V e B d ⟨u,base,graph,g⟩ _
    (tagParameters.real x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ t)
  rw [tagParameters.map,tagParameters.restore r₆,tagParameters.restore x₆] at test
  rw [←propext (registered_move (z := z) e g)]
  exact test.mpr (fun i j r t' => v i j r t' β) x y u₀ u₁

end IU13B2.Dyadic.InternalTree.Loom
