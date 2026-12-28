import RelayClockTrigger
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

def oneSignal (V : ZFCModel.{0}) (A U R L a f τ X Y b E w z p t : V.obj) :=
  ∃ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈, Checked V X A x₁ ∧ Checked V X U x₂ ∧
    Checked V X R x₃ ∧ Checked V X L x₄ ∧ Checked V X a x₅ ∧ Checked V X f x₆ ∧
    Checked V X w x₇ ∧ Checked V X z x₈ ∧ signal V genuine_fo.choose R X Y L b X E
      (push x₁ (push x₂ (push x₃ (push x₄ (push x₅ (push x₆ (push τ (push x₇ (V.env x₈))))))))) p t

theorem oneSignal_fo (A U R L a f τ X Y b E w z p t : Nat) : Uniform
    (fun V s => oneSignal V (s A) (s U) (s R) (s L) (s a) (s f) (s τ) (s X) (s Y) (s b)
      (s E) (s w) (s z) (s p) (s t)) := by
  unfold oneSignal
  iterate 8 apply exF
  iterate 8 (apply con; · apply checkedF)
  apply SyntaxAll.change (signal_fo genuine_fo.choose (R+8) (X+8) (Y+8) (L+8) (b+8) (X+8)
    (E+8) (p+8) (t+8)
    (fun | 0 => 7 | 1 => 6 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => τ+8 | 7 => 1 | _ => 0))
  intro V s
  have eq : (fun i => s ((fun | 0 => 7 | 1 => 6 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => τ+8 | 7 => 1 | _ => 0) i)) = push (s 7) (push (s 6) (push (s 5)
      (push (s 4) (push (s 3) (push (s 2) (push (s (τ+8)) (push (s 1) (V.env (s 0))))))))) := by
    funext i; rcases i with _|_|_|_|_|_|_|_|_ <;> rfl
  rw [eq]

theorem oneSignal_table (V : ZFCModel.{0}) (A U R L a f τ X Y b E : V.obj) :
    ∃ N, V.Rel A Y N (oneSignal V A U R L a f τ X Y b E V.omega V.empty) := by
  obtain ⟨_,d⟩ := oneSignal_fo 5 6 7 8 9 10 11 12 13 14 15 16 17 0 1
  obtain ⟨N,t⟩ := V.relate A Y (push A (push U (push R (push L (push a (push f
    (push τ (push X (push Y (push b (push E (push V.omega (V.env V.empty)))))))))))))
    (fun s => oneSignal V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10)
      (s 11) (s 12) (s 13) (s 14) (s 0) (s 1)) ⟨_,d V⟩
  exact ⟨_,t⟩

end IU13B2.Dyadic.InternalTree.Loom
