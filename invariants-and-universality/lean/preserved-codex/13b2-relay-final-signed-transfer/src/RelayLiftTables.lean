import RelayLiftHull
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

theorem cleanTables.larger (h : cleanTables V P L A U f p K S) (m : V.sub S B) :
    cleanTables V P L A U f p K B := by
  intro a i j
  obtain ⟨Q,R,X,Y,N,τ,B',N',a,b,c,d,e,g,l,r⟩ := h a i j
  exact ⟨Q,R,X,Y,N,τ,B',N',a,b,c,d,m _ e,m _ g,m _ l,r⟩

theorem oldSlots.larger (h : oldSlots V P L A U f Y) (m : V.sub Y B) :
    oldSlots V P L A U f B := by
  intro a p R x y z
  obtain ⟨S,s,r⟩ := h a p R x y z
  exact ⟨_,m _ s,r⟩

noncomputable def liftForms := ownDense :: (groundSteps ++ (priorRequests ++ (rowRequests ++ asks ciInter)))

theorem liftRows : ∀ θ ∈ rowRequests, θ ∈ liftForms :=
  fun _ i => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ i)))

theorem liftInter : ∀ θ ∈ asks ciInter, θ ∈ liftForms :=
  fun _ i => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ i)))

end IU13B2.Dyadic.InternalTree.Loom
