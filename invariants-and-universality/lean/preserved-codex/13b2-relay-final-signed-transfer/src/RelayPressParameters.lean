import RelayPressTwoSigns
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

def probesEnv (V : ZFCModel.{0}) (s : Nat → V.obj) :=
  push V.omega (push (C V) (push V.empty (push V.one (push V.two s))))

def Recordable (V : ZFCModel.{0}) (J : (Nat → V.obj) → Prop) :=
  ∃ φ : Formula, ∀ s, φ.holds V.mem (probesEnv V s) ↔ J s

variable {J J' : (Nat → V.obj) → Prop}

theorem Recordable.congr (h : Recordable V J) (b : ∀ s, J s ↔ J' s) : Recordable V J' := by
  obtain ⟨φ,y⟩ := h
  exact ⟨φ,fun s => (y s).trans (b s)⟩

theorem Recordable.bot (V : ZFCModel.{0}) : Recordable V (fun _ => False) := ⟨.bot,fun _ => Iff.rfl⟩

theorem Recordable.imp (h : Recordable V J) (k : Recordable V J') :
    Recordable V (fun s => J s → J' s) := by
  obtain ⟨p,m⟩ := h
  obtain ⟨q,n⟩ := k
  exact ⟨.imp p q,fun s => imp_congr (m s) (n s)⟩

theorem Recordable.neg (h : Recordable V J) : Recordable V (fun s => ¬ J s) :=
  h.imp (Recordable.bot V)

theorem Recordable.both (h : Recordable V J) (k : Recordable V J') :
    Recordable V (fun s => J s ∧ J' s) := by
  apply (h.imp k.neg).neg.congr
  intro s
  tauto

theorem Recordable.either (h : Recordable V J) (k : Recordable V J') :
    Recordable V (fun s => J s ∨ J' s) := by
  apply (h.neg.imp k).congr
  intro s
  tauto

theorem Recordable.iff (h : Recordable V J) (k : Recordable V J') :
    Recordable V (fun s => J s ↔ J' s) := by
  apply ((h.imp k).both (k.imp h)).congr
  intro s
  tauto

theorem Recordable.shift (h : V.D J) (ρ : Nat → Nat) :
    Recordable V (fun s => J (s ∘ ρ)) := by
  obtain ⟨p,m⟩ := h
  let σ := fun i => 5 + ρ i
  refine ⟨IU11121.Extension.rename σ p,fun s => (renamed _ _ _ _).trans ?_⟩
  have k : probesEnv V s ∘ σ = s ∘ ρ := by
    funext i
    simp only [Function.comp_apply,σ,Nat.add_comm 5]
    rfl
  rw [k,m]

theorem Recordable.ofD (h : V.D J) : Recordable V J := Recordable.shift h id

end IU13B2.Dyadic.InternalTree.Loom
