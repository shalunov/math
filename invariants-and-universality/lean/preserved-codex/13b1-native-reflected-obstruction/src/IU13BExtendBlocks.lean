import IU13BExtendVectors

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

theorem question_iff {P : V.obj → V.obj → V.obj → V.obj → Prop} :
    (∀ Z : Fin 4 → V.obj, (∀ i, real V (Z i)) → P (Z 0) (Z 1) (Z 2) (Z 3)) ↔
      ∀ a b c d, real V a → real V b → real V c → real V d → P a b c d := by
  constructor
  · intro h a b c d s t u v
    exact h (questions a b c d) (questions_all s t u v)
  exact fun h _ l => h _ _ _ _ (l _) (l _) (l _) (l _)

theorem labels_iff {P : V.obj → V.obj → V.obj → V.obj → V.obj → V.obj → (Fin 24 → V.obj) → Prop} :
    (∃ s : Fin 30 → V.obj, (∀ i, V.mem (s i) V.omega) ∧
      P (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (fields s)) ↔
      ∃ a b c d e f, ∃ s : Fin 24 → V.obj,
        V.mem a V.omega ∧ V.mem b V.omega ∧ V.mem c V.omega ∧ V.mem d V.omega ∧
        V.mem e V.omega ∧ V.mem f V.omega ∧ (∀ i, V.mem (s i) V.omega) ∧ P a b c d e f s := by
  constructor
  · rintro ⟨s,h,p⟩
    exact ⟨_,_,_,_,_,_,fields s,h _,h _,h _,h _,h _,h _,fun _ => h _,p⟩
  rintro ⟨a,b,c,d,e,f,s,u,v,w,x,y,z,h,p⟩
  exact ⟨indices a b c d e f s,indices_all (p := fun t => V.mem t V.omega) u v w x y z h,p⟩

theorem evidence_iff {P : V.obj → V.obj → V.obj → V.obj → V.obj → V.obj → V.obj → V.obj → Prop} :
    (∃ s : Fin 8 → V.obj, (∀ i, real V (s i)) ∧
      P (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)) ↔
      ∃ a b c d e f g h, real V a ∧ real V b ∧ real V c ∧ real V d ∧
        real V e ∧ real V f ∧ real V g ∧ real V h ∧ P a b c d e f g h := by
  constructor
  · rintro ⟨s,h,p⟩
    exact ⟨_,_,_,_,_,_,_,_,h _,h _,h _,h _,h _,h _,h _,h _,p⟩
  rintro ⟨a,b,c,d,e,f,g,h,u,v,w,x,y,z,m,n,p⟩
  exact ⟨evidenceRows a b c d e f g h,evidenceRows_all u v w x y z m n,p⟩

end IU13B1.CrossCut
