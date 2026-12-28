import IU13BExtendNumbers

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

theorem linked_front (r : Domain V F₁) (s : Domain V F₂) (w : Register V F₃) (π : V.obj) :
    ScanTest V ρ₀ (fun _ t => ∀ i, V.mem i (F₁ t) → ∃ j,
      V.mem j (F₂ t) ∧ Bit V π (F₃ t) i j) := by
  apply r.all
  apply s.some
  exact w.bit π (Label.top _).prev (Label.top _)

theorem linked_back (r : Domain V F₁) (s : Domain V F₂) (w : Register V F₃) (π : V.obj) :
    ScanTest V ρ₀ (fun _ t => ∀ j, V.mem j (F₂ t) → ∃ i,
      V.mem i (F₁ t) ∧ Bit V π (F₃ t) i j) := by
  apply s.all
  apply r.some
  exact w.bit π (Label.top _) (Label.top _).prev

theorem column_reverse (r : Register V F₁) (s : Register V F₂)
    (p : Domain V F₃) (q : Domain V F₄) (w : Register V F₅) (π : V.obj) :
    ScanTest V ρ₀ (fun _ t => ∀ i j, V.mem i (F₃ t) → V.mem j (F₄ t) →
      Bit V π (F₅ t) i j → ∀ k m, V.mem k (F₃ t) → V.mem m (F₄ t) → Bit V π (F₅ t) k m →
        (Bit V π (F₁ t) k i ↔ Bit V π (F₂ t) m j)) := by
  apply Domain.all2 p q
  apply ScanTest.imp (w.bit π (Label.top _).prev (Label.top _))
  apply Domain.all2 p q
  apply ScanTest.imp (w.bit π (Label.top _).prev (Label.top _))
  exact (r.bit π (Label.top _).prev (Label.top _).prev.prev.prev).equiv
    (s.bit π (Label.top _) (Label.top _).prev.prev)

theorem graph_congruent (p : Register V F₁) (x : Register V F₂)
    (q : Register V F₃) (π : V.obj) :
    ScanTest V ρ₀ (fun _ t => ∀ i i' j j', V.mem i (F₁ t) → V.mem i' (F₁ t) →
      V.mem j V.omega → V.mem j' V.omega →
      (∀ k, V.mem k V.omega → (Bit V π (F₂ t) k i ↔ Bit V π (F₂ t) k i')) →
      Bit V π (F₃ t) i j → Bit V π (F₃ t) i' j' →
      (∀ k, V.mem k V.omega → (Bit V π (F₂ t) k j ↔ Bit V π (F₂ t) k j'))) := by
  apply Domain.all4 (.reg p) (.reg p) (.omega V) (.omega V)
  apply ScanTest.imp (bits_agree x π (Label.top _).prev.prev.prev (Label.top _).prev.prev)
  apply ScanTest.imp (q.bit π (Label.top _).prev.prev.prev (Label.top _).prev)
  apply ScanTest.imp (q.bit π (Label.top _).prev.prev (Label.top _))
  exact bits_agree x π (Label.top _).prev (Label.top _)

end IU13B1.CrossCut
