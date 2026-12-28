import IU13BExtendDomains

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

theorem Domain.all3 {P : Γ → V.obj → V.obj → V.obj → V.obj → Prop}
    (h1 : Domain V F₁) (h2 : Domain V F₂) (h3 : Domain V F₃)
    (a : ScanTest V (moreRow (V := V) (moreRow (V := V) (moreRow (V := V) (ρ₀))))
      (fun u r => P u.2.2.2 r u.2.2.1 u.2.1 u.1)) :
    ScanTest V ρ₀ (fun u r => ∀ i j k, V.mem i (F₁ r) → V.mem j (F₂ r) → V.mem k (F₃ r) → P u r i j k) := by
  have ltr : ScanTest V ρ₀ (fun u r => ∀ i, V.mem i (F₁ r) → ∀ j, V.mem j (F₂ r) → ∀ k, V.mem k (F₃ r) → P u r i j k) :=
    h1.all (h2.all (h3.all a))
  exact ltr.iff_of fun _ _ =>
    ⟨fun h i j k v1 v2 v3 => h i v1 j v2 k v3,
      fun h i v1 j v2 k v3 => h i j k v1 v2 v3⟩

theorem Domain.all4 {P : Γ → V.obj → V.obj → V.obj → V.obj → V.obj → Prop}
    (h1 : Domain V F₁) (h2 : Domain V F₂) (h3 : Domain V F₃) (h4 : Domain V F₄)
    (a : ScanTest V (moreRow (V := V) (moreRow (V := V) (moreRow (V := V) (moreRow (V := V) (ρ₀)))))
      (fun u r => P u.2.2.2.2 r u.2.2.2.1 u.2.2.1 u.2.1 u.1)) :
    ScanTest V ρ₀ (fun u r => ∀ i j k l, V.mem i (F₁ r) → V.mem j (F₂ r) → V.mem k (F₃ r) → V.mem l (F₄ r) → P u r i j k l) := by
  have ltr : ScanTest V ρ₀ (fun u r => ∀ i, V.mem i (F₁ r) → ∀ j, V.mem j (F₂ r) → ∀ k, V.mem k (F₃ r) → ∀ l, V.mem l (F₄ r) → P u r i j k l) :=
    h1.all (h2.all (h3.all (h4.all a)))
  exact ltr.iff_of fun _ _ =>
    ⟨fun h i j k l v1 v2 v3 v4 => h i v1 j v2 k v3 l v4,
      fun h i v1 j v2 k v3 l v4 => h i j k l v1 v2 v3 v4⟩

theorem Domain.some3 {P : Γ → V.obj → V.obj → V.obj → V.obj → Prop}
    (h1 : Domain V F₁) (h2 : Domain V F₂) (h3 : Domain V F₃)
    (a : ScanTest V (moreRow (V := V) (moreRow (V := V) (moreRow (V := V) (ρ₀))))
      (fun u r => P u.2.2.2 r u.2.2.1 u.2.1 u.1)) :
    ScanTest V ρ₀ (fun u r => ∃ i j k, V.mem i (F₁ r) ∧ V.mem j (F₂ r) ∧ V.mem k (F₃ r) ∧ P u r i j k) := by
  have ltr : ScanTest V ρ₀ (fun u r => ∃ i, V.mem i (F₁ r) ∧ ∃ j, V.mem j (F₂ r) ∧ ∃ k, V.mem k (F₃ r) ∧ P u r i j k) :=
    h1.some (h2.some (h3.some a))
  exact ltr.iff_of fun _ _ =>
    ⟨fun ⟨i,v1,j,v2,k,v3,e⟩ => ⟨i,j,k,v1,v2,v3,e⟩,
      fun ⟨i,j,k,v1,v2,v3,e⟩ => ⟨i,v1,j,v2,k,v3,e⟩⟩

theorem Domain.some4 {P : Γ → V.obj → V.obj → V.obj → V.obj → V.obj → Prop}
    (h1 : Domain V F₁) (h2 : Domain V F₂) (h3 : Domain V F₃) (h4 : Domain V F₄)
    (a : ScanTest V (moreRow (V := V) (moreRow (V := V) (moreRow (V := V) (moreRow (V := V) (ρ₀)))))
      (fun u r => P u.2.2.2.2 r u.2.2.2.1 u.2.2.1 u.2.1 u.1)) :
    ScanTest V ρ₀ (fun u r => ∃ i j k l, V.mem i (F₁ r) ∧ V.mem j (F₂ r) ∧ V.mem k (F₃ r) ∧ V.mem l (F₄ r) ∧ P u r i j k l) := by
  have ltr : ScanTest V ρ₀ (fun u r => ∃ i, V.mem i (F₁ r) ∧ ∃ j, V.mem j (F₂ r) ∧ ∃ k, V.mem k (F₃ r) ∧ ∃ l, V.mem l (F₄ r) ∧ P u r i j k l) :=
    h1.some (h2.some (h3.some (h4.some a)))
  exact ltr.iff_of fun _ _ =>
    ⟨fun ⟨i,v1,j,v2,k,v3,l,v4,e⟩ => ⟨i,j,k,l,v1,v2,v3,v4,e⟩,
      fun ⟨i,j,k,l,v1,v2,v3,v4,e⟩ => ⟨i,v1,j,v2,k,v3,l,v4,e⟩⟩

end IU13B1.CrossCut
