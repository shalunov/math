import IU13BSkipRepair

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

def Domain (V : ZFCModel.{0}) (F₁ : V.obj → V.obj) :=
  F₁ = (fun _ => V.omega) ∨ Register V F₁

theorem Domain.omega (V : ZFCModel.{0}) : Domain V (fun _ => V.omega) :=
  Or.inl rfl

theorem Domain.reg (h : Register V F₁) : Domain V F₁ := Or.inr h

theorem Domain.bound (m : Domain V F₁) (r : V.obj) : V.sub (F₁ r) V.omega := by
  rcases m with rfl|a
  · exact fun _ i => i
  exact (V.laws.power_spec _ _).mp (a.1 r)

theorem Domain.atom (m : Domain V F₁) (i : Label (V := V) ρ₀ I₀) :
    ScanTest V ρ₀ (fun u r => V.mem (I₀ u) (F₁ r)) := by
  rcases m with rfl|a
  · exact ScanTest.atom i (Label.fixed _)
  exact a.2 i

theorem Domain.all {P : Γ → V.obj → V.obj → Prop} (m : Domain V F₁)
    (a : ScanTest V (moreRow (V := V) ρ₀) (fun u r => P u.2 r u.1)) :
    ScanTest V ρ₀ (fun u r => ∀ i, V.mem i (F₁ r) → P u r i) := by
  rcases m with rfl|w
  · exact ScanTest.all (P := P) a
  exact w.all (P := P) a

theorem Domain.some {P : Γ → V.obj → V.obj → Prop} (m : Domain V F₁)
    (a : ScanTest V (moreRow (V := V) ρ₀) (fun u r => P u.2 r u.1)) :
    ScanTest V ρ₀ (fun u r => ∃ i, V.mem i (F₁ r) ∧ P u r i) := by
  rcases m with rfl|w
  · exact ScanTest.some (P := P) a
  exact w.some (P := P) a

theorem Domain.all2 {P : Γ → V.obj → V.obj → V.obj → Prop} (m : Domain V F₁) (k : Domain V F₂)
    (a : ScanTest V (moreRow (V := V) (moreRow (V := V) ρ₀))
      (fun u r => P u.2.2 r u.2.1 u.1)) :
    ScanTest V ρ₀ (fun u r => ∀ i j, V.mem i (F₁ r) → V.mem j (F₂ r) → P u r i j) := by
  have g : ScanTest V ρ₀ (fun u r => ∀ i, V.mem i (F₁ r) → ∀ j, V.mem j (F₂ r) → P u r i j) :=
    m.all (k.all a)
  exact g.iff_of fun _ _ => ⟨fun h i j s => h i s j,fun h i s j => h i j s⟩

theorem Domain.some2 {P : Γ → V.obj → V.obj → V.obj → Prop} (m : Domain V F₁) (k : Domain V F₂)
    (a : ScanTest V (moreRow (V := V) (moreRow (V := V) ρ₀))
      (fun u r => P u.2.2 r u.2.1 u.1)) :
    ScanTest V ρ₀ (fun u r => ∃ i j, V.mem i (F₁ r) ∧ V.mem j (F₂ r) ∧ P u r i j) := by
  have g : ScanTest V ρ₀ (fun u r => ∃ i, V.mem i (F₁ r) ∧ ∃ j, V.mem j (F₂ r) ∧ P u r i j) :=
    m.some (k.some a)
  exact g.iff_of fun _ _ => ⟨fun ⟨i,s,j,t,r⟩ => ⟨i,j,s,t,r⟩,fun ⟨i,j,s,t,r⟩ => ⟨i,s,j,t,r⟩⟩

end IU13B1.CrossCut
