import RelayTriggerTruth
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

def signal (V : ZFCModel.{0}) (θ : Formula) (R X Y L b Q K : V.obj)
    (ρ : Nat → V.obj) (p t : V.obj) :=
  V.mem p R ∧ ∃ w y i c, V.mem w Y ∧ V.mem y X ∧ V.atPair w b i ∧
    V.atPair L t w ∧ V.atPair L t y ∧ Checked V Q p c ∧ Interpret V K (push i (push c ρ)) θ y

theorem signal_fo (θ : Formula) (R X Y L b Q K p t : Nat) (ι : Nat → Nat) :
    Uniform (fun V s => signal V θ (s R) (s X) (s Y) (s L) (s b) (s Q) (s K)
      (fun n => s (ι n)) (s p) (s t)) := by
  unfold signal
  refine con (memF p R) (exF (exF (exF (exF
    (con (memF 3 (Y+4)) (con (memF 2 (X+4)) (con (SyntaxAll.entryF 3 (b+4) 1)
      (con (SyntaxAll.entryF (L+4) (t+4) 3) (con (SyntaxAll.entryF (L+4) (t+4) 2)
      (con (checkedF (Q+4) (p+4) 0) ?_))))))))))
  apply SyntaxAll.change (interpretationF θ (K+4) 2 (fun | 0 => 1 | 1 => 0 | n+2 => ι n + 4))
  intro V s
  have eq : (fun i => s ((fun | 0 => 1 | 1 => 0 | n+2 => ι n + 4) i)) =
      push (s 1) (push (s 0) (fun n => s (ι n+4))) := by
    funext i; rcases i with _|_|i <;> rfl
  rw [eq]

theorem signal_graph (V : ZFCModel.{0}) (θ : Formula) (A R X Y L b Q K : V.obj) (ρ : Nat → V.obj) :
    ∃ N, V.Rel A Y N (signal V θ R X Y L b Q K ρ) := by
  obtain ⟨_,w⟩ := signal_fo θ 5 6 7 8 9 10 11 0 1 (fun n => n+7+5)
  obtain ⟨N,k⟩ := V.relate A Y (push R (push X (push Y (push L (push b (push Q (push K ρ)))))))
    (fun s => signal V θ (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (fun n => s (n+9)) (s 0) (s 1))
    (by exact ⟨_,w V⟩)
  exact ⟨N,k⟩

end IU13B2.Dyadic.InternalTree.Loom
