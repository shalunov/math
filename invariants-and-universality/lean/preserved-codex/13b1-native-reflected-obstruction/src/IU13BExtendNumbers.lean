import IU13BExtendMinimum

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

theorem numeric_rows (p : Register V F₁) (q : Register V F₂) (π : V.obj) :
    ScanTest V ρ₀ (fun _ r =>
      ∀ n j, V.mem n V.omega → V.mem j V.omega → (Bit V π (F₂ r) n j ↔
        ∀ k, V.mem k V.omega → (Bit V π (F₁ r) k j ↔ ∃ m, V.mem m n ∧ Bit V π (F₂ r) m k))) := by
  have d : ScanTest V ρ₀ (fun _ r =>
      ∀ n j, V.mem n V.omega → V.mem j V.omega → (Bit V π (F₂ r) n j ↔
        ∀ k, V.mem k V.omega → (Bit V π (F₁ r) k j ↔
          ∃ m, V.mem m V.omega ∧ V.mem m n ∧ Bit V π (F₂ r) m k))) := by
    apply Domain.all2 (Domain.omega V) (Domain.omega V)
    apply ScanTest.equiv (q.bit π (Label.top _).prev (Label.top _))
    apply ScanTest.all
    apply ScanTest.equiv (p.bit π (Label.top _) (Label.top _).prev)
    apply ScanTest.some
    exact (ScanTest.atom (Label.top _) (Label.top _).prev.prev.prev).both
      (q.bit π (Label.top _) (Label.top _).prev)
  refine d.iff_of fun _ _ => forall_congr' fun n => forall_congr' fun j =>
    imp_congr_right fun hn => imp_congr_right fun _ => iff_congr Iff.rfl
      (forall_congr' fun k => imp_congr_right fun _ => iff_congr Iff.rfl ?_)
  exact ⟨fun ⟨m,_,u⟩ => ⟨m,u⟩,fun ⟨m,u,v⟩ => ⟨m,V.omega_ord.1 _ hn _ u,u,v⟩⟩

theorem common_rows (p : Register V F₁) (π : V.obj) :
    ScanTest V ρ₀ (fun _ r =>
      ∀ i j, V.mem i V.omega → V.mem j V.omega →
      (∀ h, V.mem h V.omega → (Bit V π (F₁ r) h i ↔ Bit V π (F₁ r) h j)) →
      ∀ k, V.mem k V.omega → (Bit V π (F₁ r) i k ↔ Bit V π (F₁ r) j k)) := by
  apply Domain.all2 (Domain.omega V) (Domain.omega V)
  apply ScanTest.imp (bits_agree p π (Label.top _).prev (Label.top _))
  apply ScanTest.all
  exact (p.bit π (Label.top _).prev.prev (Label.top _)).equiv
    (p.bit π (Label.top _).prev (Label.top _))

theorem contains_rows (p : Register V F₁) (q : Register V F₂) (π : V.obj) :
    ScanTest V ρ₀ (fun _ r =>
      ∀ i j, V.mem i (F₁ r) → V.mem j V.omega →
      (∀ h, V.mem h V.omega → (Bit V π (F₂ r) h j ↔ Bit V π (F₂ r) h i)) →
      V.mem j (F₁ r)) := by
  apply Domain.all2 (.reg p) (Domain.omega V)
  exact (bits_agree q π (Label.top _) (Label.top _).prev).imp (p.2 (Label.top _))

end IU13B1.CrossCut
