import RelayPressAtoms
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

open IU13B1.Reflection

theorem record_sat (V : ZFCModel.{0}) (θ : Formula) (π r : Nat)
    (w : (Nat → V.obj) → V.obj)
    (c : ∀ (ρ : Nat → Nat) (i : Nat), Recordable V (fun s => V.mem (s i) (w (s ∘ ρ))))
    (ι : Nat → Nat) :
    Recordable V (fun s => diagramSat V (s π) (s r) (w s) (s ∘ ι) θ) := by
  induction θ generalizing π r w ι with
  | eq i j => exact Recordable.sameEntry V π r (ι i) (ι j)
  | mem i j => exact Recordable.bit V π r (ι i) (ι j)
  | bot => exact Recordable.bot V
  | imp a b ih jh => exact (ih _ _ _ c _).imp (jh _ _ _ c _)
  | all a ih =>
    simp only [diagramSat]
    apply Recordable.every
    apply (c Nat.succ 0).imp
    let u : (Nat → V.obj) → V.obj := fun s => w (s ∘ Nat.succ)
    apply (ih (π+1) (r+1) u (fun ρ i => c (ρ ∘ Nat.succ) i) (push 0 (fun i => ι i + 1))).congr
    intro s
    have h : s ∘ push 0 (fun i => ι i + 1) = push (s 0) (fun i => s (ι i + 1)) := by
      funext n; cases n <;> rfl
    rw [h]
    rfl

theorem record_digits (V : ZFCModel.{0}) (θ : Formula) (π r : Nat)
    (ι : Nat → Nat) :
    Recordable V (fun s => diagramSat V (s π) (s r) V.omega (s ∘ ι) θ) :=
  record_sat V θ π r (fun _ => V.omega) (fun _ i => Recordable.nat V i) ι

theorem record_column (V : ZFCModel.{0}) (θ : Formula) (π r D : Nat) (ι : Nat → Nat) :
    Recordable V (fun s => diagramSat V (s π) (s r) (s D) (s ∘ ι) θ) :=
  record_sat V θ π r (fun s => s D) (fun ρ i => Recordable.atom V i (ρ D)) ι

theorem record_three (V : ZFCModel.{0}) (θ : Formula) (π r a b c : Nat) :
    Recordable V (fun s => diagramSat V (s π) (s r) V.omega
      (push (s a) (push (s b) (V.env (s c)))) θ) := by
  apply (record_digits V θ π r (push a (push b (fun _ => c)))).congr
  intro s
  have e : s ∘ push a (push b (fun _ => c)) = push (s a) (push (s b) (V.env (s c))) := by
    funext n; rcases n with _|(_|_) <;> rfl
  rw [e]

end IU13B2.Dyadic.InternalTree.Loom
