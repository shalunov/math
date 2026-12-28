import IU13BExtendColumn

namespace IU13B1.CrossCut
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

open IU13B1.HullDecisions IU13B1.Motion
variable {A₀ : Stock V} {C' a' p' q' : V.obj}

open IU13B.ModelBT.Wadge.Rank
variable {A₂ B₂ C₂ D₂ X₂ Y₂ t₂ U₂ P₂ L₂ T₂ : W'.obj} {e : Inclusion V W'}

variable {g : V.obj}

variable {Γ Δ : Type} {ρ₀ : Γ → Nat → V.obj}
variable {U₀ V₀ W₀ : Γ → V.obj → Prop} {I₀ J₁ K₀ : Γ → V.obj}
variable {d₀' : Nat} {ρ₁ : Δ → Nat → V.obj} {σ₁ : Δ → Γ}
open IU13B1.Skipped
variable {F₁ G₁ F₂ G₂ F₃ G₃ F₄ G₄ : V.obj → V.obj}
variable {y₁ y₂ z₁ z₂ z₃ z₄ : Γ → V.obj}
variable {F₅ F₆ F₇ : V.obj → V.obj}
variable {α : Type}

theorem bit_step (p : Register V F₁) (a : Register V F₂) (π : V.obj)
    (i : Label (V := V) ρ₀ I₀) (j : Label (V := V) ρ₀ J₁) :
    ScanTest V ρ₀ (fun s r => ∃ u v, V.mem u (F₁ r) ∧ V.mem v (F₁ r) ∧
      Bit V π (F₂ r) (I₀ s) u ∧ Bit V π (F₂ r) u v ∧ Bit V π (F₂ r) v (J₁ s)) := by
  apply Domain.some2 (.reg p) (.reg p)
  exact (a.bit π i.prev.prev (Label.top _).prev).both
    ((a.bit π (Label.top _).prev (Label.top _)).both (a.bit π (Label.top _) j.prev.prev))

theorem matrix_link (p : Register V F₁) (q : Register V F₂) (a : Register V F₃) (π : V.obj)
    (i : Label (V := V) ρ₀ I₀) (j : Label (V := V) ρ₀ J₁) :
    ScanTest V ρ₀ (fun s r => V.mem (I₀ s) (F₁ r) ∧ V.mem (J₁ s) (F₂ r) ∧
      Bit V π (F₃ r) (I₀ s) (J₁ s)) :=
  (p.2 i).both ((q.2 j).both (a.bit π i j))

def Slots (V : ZFCModel.{0}) (ρ₀ : Γ → Nat → V.obj) (s : Γ → Nat → V.obj) :=
  ∀ n, Label (V := V) ρ₀ (fun u => s u n)

theorem Slots.env (i : Label (V := V) ρ₀ I₀) :
    Slots V ρ₀ (fun u => V.env (I₀ u)) := fun _ => i

theorem Slots.tail {s : Γ → Nat → V.obj} (h : Slots V ρ₀ s) :
    Slots V (moreRow (V := V) ρ₀) (fun t => s t.2) := fun j => (h j).prev

theorem Slots.cons {s : Γ → Nat → V.obj} (h : Slots V ρ₀ s)
    (i : Label (V := V) ρ₀ I₀) :
    Slots V ρ₀ (fun u => push (I₀ u) (s u)) := by
  rintro (_|j)
  · exact i
  exact h j

theorem Slots.constant (s : Nat → V.obj) :
    Slots V ρ₀ (fun _ => s) := fun _ => Label.fixed _

theorem Slots.rename {s : Γ → Nat → V.obj} (h : Slots V ρ₀ s) (p : Weakens V ρ₀ ρ₁ σ₁) :
    Slots V ρ₁ (fun t => s (σ₁ t)) := fun j => p (h j)

end IU13B1.CrossCut
