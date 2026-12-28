import RelayFallenValues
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

def negReading (V : ZFCModel.{0}) (φ : Formula) (U P L q i : V.obj)
    (s : Nat → V.obj) (B Y g : V.obj) :=
  (V.mem q B ∧ LocalFilter V P L U (SetOf V B)) ∧ recordedValues V U B Y g ∧
    ¬ Sat V Y (push B (push i s)) φ

def negInside (φ : Formula) : LocalProperty := fun V H r =>
  ∃ B, V.mem B H ∧ ∃ Y, V.mem Y H ∧ ∃ g, V.mem g H ∧
    negReading V φ (r 2) (r 3) (r 4) (r 5) (r 6) (fun j => r (j+7)) B Y g

theorem ciNegative (φ : Formula) : codesIn (negInside φ) := by
  let ρ := push 2 (push 9 (fun j => j+10))
  apply ciChange (ciSome (ciSome (ciSome (ciAnd (ciHitting 5 6 7 2 8)
    (ciAnd (ciRecorded 5 2 1 0) (ciNot (ciSatisfaction φ 1 ρ)))))))
  intro V H h r m
  unfold negInside negReading
  refine exists_congr fun B => and_congr_right fun _ =>
    exists_congr fun Y => and_congr_right fun _ =>
    exists_congr fun g => and_congr_right fun _ => ?_
  have eq : push g (push Y (push B r)) ∘ ρ = push B (push (r 6) (fun j => r (j+7))) := by
    funext j
    rcases j with _|(_|n) <;> rfl
  rw [eq]
  rfl

noncomputable def negCode (φ : Formula) : Formula := (ciNegative φ).choose

def decisionSlots (U P L q i : V.obj) (s : Nat → V.obj) :=
  push U (push P (push L (push q (push i s))))

theorem finiteSlots.prepend (h : finiteSlots r₀) (x : V.obj) : finiteSlots (push x r₀) := by
  obtain ⟨l,a⟩ := h
  refine ⟨x :: l,?_⟩
  rintro (_|n)
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (a n)

end IU13B2.Dyadic.InternalTree.Loom
