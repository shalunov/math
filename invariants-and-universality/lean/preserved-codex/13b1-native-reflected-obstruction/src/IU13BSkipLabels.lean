import IU13BSkipProjection

namespace IU13B1.Skipped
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

def Label {V : ZFCModel.{0}} (ρ₀ : Γ → Nat → V.obj) (f : Γ → V.obj) :=
  (∃ n, ∀ u, ρ₀ u n = f u) ∨ (∃ c, ∀ u, c = f u)

def moreRow {V : ZFCModel.{0}} (ρ₀ : Γ → Nat → V.obj) (p : V.obj × Γ) :=
  push p.1 (ρ₀ p.2)

theorem Label.prev (a : Label (V := V) ρ₀ I₀) :
    Label (V := V) (moreRow (V := V) ρ₀) (fun t => I₀ t.2) := by
  rcases a with ⟨n,h⟩|⟨c,h⟩
  · exact .inl ⟨n+1,fun _ => h _⟩
  exact .inr ⟨c,fun _ => h _⟩

theorem Label.top (ρ₀ : Γ → Nat → V.obj) :
    Label (V := V) (moreRow (V := V) ρ₀) (fun t => t.1) :=
  .inl ⟨0,fun _ => rfl⟩

theorem Label.fixed (x : V.obj) : Label (V := V) ρ₀ (fun _ => x) :=
  .inr ⟨_,fun _ => rfl⟩

def ScanTest (V : ZFCModel.{0}) (ρ₀ : Γ → Nat → V.obj) (P : Γ → V.obj → Prop) :=
  (∀ u, Rise.Event V (P u)) ∧
  ∃ (k : Nat → Γ → V.obj) (φ : Formula), (∀ n, Label (V := V) ρ₀ (k n)) ∧
    ∀ u r, φ.holds V.mem (push r (fun i => k i u)) ↔ P u r

theorem ScanTest.iff_of (a : ScanTest V ρ₀ U₀) (h : ∀ u r, U₀ u r ↔ V₀ u r) :
    ScanTest V ρ₀ V₀ := by
  rw [show V₀ = U₀ by funext u r; exact propext (h _ _).symm]
  exact a

theorem ScanTest.constant (V : ZFCModel.{0}) (ρ₀ : Γ → Nat → V.obj) (b : Prop) :
    ScanTest V ρ₀ (fun _ _ => b) := by
  refine ⟨fun _ => constant_event _ _,fun _ _ => V.empty,?_⟩
  by_cases h : b
  · exact ⟨Formula.imp .bot .bot,fun _ => Label.fixed _,fun _ _ => ⟨fun _ => h,fun _ p => p⟩⟩
  exact ⟨Formula.bot,fun _ => Label.fixed _,fun _ _ => ⟨False.elim,h⟩⟩

end IU13B1.Skipped
