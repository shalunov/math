import IU13BSkipBound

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

theorem ScanTest.atom (a : Label (V := V) ρ₀ I₀) (b : Label (V := V) ρ₀ J₁) :
    ScanTest V ρ₀ (fun u _ => V.mem (I₀ u) (J₁ u)) := by
  refine ⟨fun _ => constant_event _ _,push I₀ (fun _ => J₁),.mem 1 2,?_,fun _ _ => Iff.rfl⟩
  intro n
  cases n
  · exact a
  exact b

theorem ScanTest.address (π : V.obj)
    (a : Label (V := V) ρ₀ I₀) (b : Label (V := V) ρ₀ J₁) (c : Label (V := V) ρ₀ K₀) :
    ScanTest V ρ₀ (fun u _ => Address V π (I₀ u) (J₁ u) (K₀ u)) := by
  have d : V.D (fun s => Address V (s 4) (s 1) (s 2) (s 3)) := by unfold Address; int16410
  obtain ⟨p,e⟩ := d
  refine ⟨fun _ => constant_event _ _,push I₀ (push J₁ (push K₀ (fun _ _ => π))),p,?_,fun u r => e _⟩
  rintro (_|(_|(_|_)))
  · exact a
  · exact b
  · exact c
  exact Label.fixed _

def Register (V : ZFCModel.{0}) (F : V.obj → V.obj) :=
  (∀ r, real V (F r)) ∧ ∀ {Γ : Type} {ρ₀ : Γ → Nat → V.obj} {I₀ : Γ → V.obj},
    Label (V := V) ρ₀ I₀ → ScanTest V ρ₀ (fun u r => V.mem (I₀ u) (F r))

theorem Register.fixed (h : real V z) : Register V (fun _ => z) :=
  ⟨fun _ => h,fun a => ScanTest.atom a (Label.fixed z)⟩

theorem Register.bit {F : V.obj → V.obj} (a : Register V F) (π : V.obj)
    (b : Label (V := V) ρ₀ I₀) (c : Label (V := V) ρ₀ J₁) :
    ScanTest V ρ₀ (fun u r => Bit V π (F r) (I₀ u) (J₁ u)) := by
  have w : ScanTest V ρ₀ (fun u r => ∃ n, V.mem n V.omega ∧
      V.mem n (F r) ∧ Address V π (I₀ u) (J₁ u) n) :=
    ScanTest.some ((a.2 (Label.top _)).both (ScanTest.address π b.prev c.prev (Label.top _)))
  refine w.iff_of fun u r => ⟨fun ⟨n,_,i,t⟩ => ⟨n,i,t⟩,?_⟩
  exact fun ⟨n,i,t⟩ => ⟨n,(V.laws.power_spec _ _).mp (a.1 r) _ i,i,t⟩

end IU13B1.Skipped
