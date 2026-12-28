import RelayConesNames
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

theorem StrongSection.pins (s : StrongSection V U H π (l.map coreCut))
    (m : ∀ φ ∈ pinRequests, φ ∈ l) :
    TickOps V H ∧ PinCuts V H ∧ CoveredCut V H := by
  have h := s.basic.1
  have t := s.accept (ciCell (ciTick 3 4 5 6 1 0)) (m _ (by simp [pinRequests]))
  have r := s.accept (ciCell (ciTrack 3 1 0)) (m _ (by simp [pinRequests]))
  have a := s.accept ciPinned (m _ (by simp [pinRequests]))
  have b := s.accept (ciSupport 1 2 3 0) (m _ (by simp [pinRequests]))
  have c := s.accept (ciCell (ciStemAt 0 1)) (m _ (by simp [pinRequests]))
  have d := s.accept (ciCovered 1 0) (m _ (by simp [pinRequests]))
  refine ⟨⟨?_,?_⟩,⟨?_,?_,?_⟩,fun D z i j => d _ i (V.env z) (fun _ => j)⟩
  · intro K P Q N w i p q n y
    exact cell_cut (J := fun V _ r => Tick V (r 3) (r 4) (r 5) (r 6) (r 1) (r 0)) h i i t _
      (in_push _ (in_push _ (in_push (V.env w) (fun _ => y) n) q) p)
  · intro P w p y
    exact cell_cut (J := fun V _ r => ∃ u, V.atPair (r 3) (r 1) u ∧ u = V.ordered (r 1) (r 0))
      h h.omega p r (V.env w) (fun _ => y)
  · intro P Q N S p q n i
    exact a _ p _ (in_push _ (in_push _ (in_push (V.env S) (fun _ => i) n) q) p)
  · intro P Q N z p q n y
    exact b _ q _ (in_push _ (in_push (V.env z) (fun _ => y) n) p)
  intro B S i j
  exact cell_cut (J := fun V _ r => StemAt V (r 0) (r 1)) h i j c (V.env B) (fun _ => i)

end IU13B2.Dyadic.InternalTree.Loom
