import RelayConesRegular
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

theorem HighEnough.separation (h : HighEnough V H) (θ : Formula)
    (x : V.obj) (m : V.mem x H) (s : Nat → V.obj) :
    Sat V H (push x s) (cutSentence θ) := by
  obtain ⟨B,k⟩ := V.cut x (push H s)
    (fun t => Sat V (t 1) (push (t 0) (fun i => t (i+2))) θ) (by
      apply (dSliceSat V θ 1 (push 0 (fun i => i+2))).congr
      intro t
      have e : (fun i => t (push 0 (fun i => i+2) i)) = push (t 0) (fun i => t (i+2)) := by
        funext i; cases i <;> rfl
      rw [e])
  exact (cut_sentence h.algebra.trans m s θ).mpr
    ⟨_,h.subsets _ m _ (fun _ i => ((k _).mp i).1),k⟩

theorem quantify_inside (φ : Formula) (w : ∀ s : Nat → V.obj, (∀ i, V.mem (s i) H) → Sat V H s φ)
    (n : Nat) : ∀ s : Nat → V.obj, (∀ i, V.mem (s i) H) → Sat V H s (quantify n φ) := by
  induction n with
  | zero => exact w
  | succ n ih =>
    intro s k x m
    apply ih
    rintro (_|i)
    · exact m
    exact k i

theorem HighEnough.laws (h : HighEnough V H) (l : List Formula) :
    ∀ θ ∈ basicLaws l, Sat V H (basePoint V) θ := by
  intro θ i
  rcases List.mem_cons.mp i with rfl|k
  · exact (algebra_sentence h.algebra.trans _).mpr h.algebra
  obtain ⟨φ,_,rfl⟩ := List.mem_map.mp k
  apply quantify_inside
  · intro s t
    have e : push (s 0) (fun i => s (i+1)) = s := by funext i; cases i <;> rfl
    exact e ▸ h.separation φ _ (t 0) (fun i => s (i+1))
  rintro (_|_)
  · exact h.omega
  exact h.algebra.trans _ h.omega _ V.laws.infinity.1.1

end IU13B2.Dyadic.InternalTree.Loom
