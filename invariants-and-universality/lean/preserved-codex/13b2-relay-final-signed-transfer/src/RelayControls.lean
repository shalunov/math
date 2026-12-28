import RelayPin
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

theorem ciCovered (a q : Nat) : codesIn (fun V _ r => Covered V (r a) (r q)) := by
  apply ciChange (ciAll (ciAll (ciImp (ciOrdered (q+2) 1 0) (ciBall 0 (ciHas (a+3) 0)))))
  intro V H h r k
  constructor
  · intro m s J e
    obtain ⟨i,j⟩ := ordered_inside h (k q) e
    exact m _ i _ j e
  exact fun m s _ J _ => m s J

theorem ciPinned : codesIn (fun V _ r =>
    ∀ s, V.mem s (r 4) → Pin V (r 1) (r 2) (r 3) s (r 0)) := ciBall 4 (ciPin 2 3 4 0 1)

noncomputable def pinRequests : List Formula :=
  [request (ciCell (ciTick 3 4 5 6 1 0)),request (ciCell (ciTrack 3 1 0)),
    request ciPinned,request (ciSupport 1 2 3 0),request (ciCell (ciStemAt 0 1)),
    request (ciCovered 1 0)]

theorem PrefixView.controls [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (sp : splitData V A) (b : ∀ φ ∈ fragmentList, φ ∈ l)
    (m : ∀ φ ∈ pinRequests, φ ∈ l) :
    TickOps E (readDomain e D G₀) ∧ PinCuts E (readDomain e D G₀) ∧
      CoveredCut E (readDomain e D G₀) := by
  have h := v.fragment sp b
  refine ⟨⟨?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro K P Q N w i p q n y
    exact cell_cut (J := fun V _ r => Tick V (r 3) (r 4) (r 5) (r 6) (r 1) (r 0)) h i i
      (v.accept (ciCell (ciTick 3 4 5 6 1 0)) (m _ (by simp [pinRequests])))
      (push P (push Q (push N (E.env w)))) (in_push _ (in_push _ (in_push _ (fun _ => y) n) q) p)
  · intro P w p y
    exact cell_cut (J := fun V _ r => ∃ b, V.atPair (r 3) (r 1) b ∧ b = V.ordered (r 1) (r 0))
      h h.omega p (v.accept (ciCell (ciTrack 3 1 0)) (m _ (by simp [pinRequests])))
      (E.env w) (fun _ => y)
  · intro P Q N S p q n s
    exact v.accept ciPinned (m _ (by simp [pinRequests])) _ p
      (push P (push Q (push N (E.env S)))) (in_push _ (in_push _ (in_push _ (fun _ => s) n) q) p)
  · intro P Q N a p q n y
    exact v.accept (ciSupport 1 2 3 0) (m _ (by simp [pinRequests])) _ q
      (push P (push N (E.env a))) (in_push _ (in_push _ (fun _ => y) n) p)
  · intro B S i j
    exact cell_cut (J := fun V _ r => StemAt V (r 0) (r 1)) h i j
      (v.accept (ciCell (ciStemAt 0 1)) (m _ (by simp [pinRequests]))) (E.env B) (fun _ => i)
  intro D a i j
  exact v.accept (ciCovered 1 0) (m _ (by simp [pinRequests])) _ i (E.env a) (fun _ => j)

end IU13B2.Dyadic.InternalTree.Loom
