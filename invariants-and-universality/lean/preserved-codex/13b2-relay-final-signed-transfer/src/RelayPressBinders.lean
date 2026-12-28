import RelayPressParameters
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

variable {J J' : (Nat → V.obj) → Prop}

def switchEnv (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 0
  | i+6 => i+6

theorem Recordable.every {F : (Nat → V.obj) → V.obj → Prop}
    (h : Recordable V (fun s => F (fun i => s (i+1)) (s 0))) :
    Recordable V (fun s => ∀ x, F s x) := by
  obtain ⟨φ,n⟩ := h
  refine ⟨.all (IU11121.Extension.rename switchEnv φ),?_⟩
  intro s
  apply forall_congr'
  intro x
  have b : push x (probesEnv V s) ∘ switchEnv = probesEnv V (push x s) := by
    funext i
    rcases i with _|(_|(_|(_|(_|(_|i))))) <;> rfl
  apply (renamed _ _ _ _).trans
  rw [b]
  exact n (push x s)

theorem Recordable.some {F : (Nat → V.obj) → V.obj → Prop}
    (h : Recordable V (fun s => F (fun i => s (i+1)) (s 0))) :
    Recordable V (fun s => ∃ x, F s x) := by
  apply (Recordable.every (F := fun s x => ¬ F s x) h.neg).neg.congr
  intro s
  simp

theorem Recordable.withIndex (h : Recordable V J) (ρ : Nat → Nat) :
    Recordable V (fun s => J (s ∘ ρ)) := by
  obtain ⟨φ,n⟩ := h
  let σ := push 0 (push 1 (push 2 (push 3 (push 4 (fun i => ρ i + 5)))))
  refine ⟨IU11121.Extension.rename σ φ,fun s => (renamed _ _ _ _).trans ?_⟩
  have b : probesEnv V s ∘ σ = probesEnv V (s ∘ ρ) := by
    funext i
    rcases i with _|(_|(_|(_|(_|i)))) <;> rfl
  rw [b,n]

theorem Recordable.real (V : ZFCModel.{0}) (i : Nat) : Recordable V (fun s => V.mem (s i) (C V)) :=
  ⟨.mem (i+5) 1,fun _ => Iff.rfl⟩

theorem Recordable.nat (V : ZFCModel.{0}) (i : Nat) : Recordable V (fun s => V.mem (s i) V.omega) :=
  ⟨.mem (i+5) 0,fun _ => Iff.rfl⟩

theorem Recordable.ne (V : ZFCModel.{0}) (i : Nat) : Recordable V (fun s => s i ≠ V.empty) :=
  Recordable.neg (J := fun s => s i = V.empty) ⟨.eq (i+5) 2,fun _ => Iff.rfl⟩

theorem Recordable.atom (V : ZFCModel.{0}) (i j : Nat) :
    Recordable V (fun s => V.mem (s i) (s j)) := Recordable.ofD (D.atom V i j)

theorem Recordable.eq (V : ZFCModel.{0}) (i j : Nat) :
    Recordable V (fun s => s i = s j) := Recordable.ofD (D.equal V i j)

theorem Recordable.atPair (V : ZFCModel.{0}) (i j k : Nat) :
    Recordable V (fun s => V.atPair (s i) (s j) (s k)) := Recordable.ofD (D.atPair V i j k)

end IU13B2.Dyadic.InternalTree.Loom
