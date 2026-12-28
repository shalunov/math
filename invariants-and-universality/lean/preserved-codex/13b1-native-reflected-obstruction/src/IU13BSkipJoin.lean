import IU13BSkipTable

import WeftJoin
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
variable {d₀' : Nat} {ρ₁ : Δ → Nat → V.obj} {σ₁ : Δ → Γ}

theorem Register.join {X Y : V.obj → V.obj}
    (d : Grid V π) (a : Register V X) (b : Register V Y) :
    ∃ Z, Register V Z ∧ ∀ r, Loom.JoinBits V π (X r) (Y r) (Z r) := by
  choose Z v e using fun r => Loom.join_bits d (X r) (Y r)
  refine ⟨Z,⟨v,?_⟩,e⟩
  intro Γ ρ I j
  have q : ScanTest V ρ (fun u r => ∃ i, V.mem i (X r) ∧ Address V π V.empty i (I u)) :=
    a.some (ScanTest.address π (Label.fixed _) (Label.top _) j.prev)
  have w : ScanTest V ρ (fun u r => ∃ i, V.mem i (Y r) ∧ Address V π V.one i (I u)) :=
    b.some (ScanTest.address π (Label.fixed _) (Label.top _) j.prev)
  exact (q.either w).iff_of fun u r => (e r (I u)).symm

theorem Register.lit {X Y : V.obj → V.obj}
    (d : Grid V π) (a : Register V X) (b : Register V Y)
    (c : Loom.Circuit V A L R f) (m : V.mem i A) (K : V.obj) :
    Rise.Event V (fun r => ∃ t, V.mem t (C V) ∧ Loom.JoinBits V π (X r) (Y r) t ∧
      Loom.Lit V A L K t i) := by
  obtain ⟨Z,v,e⟩ := Register.join d a b
  obtain ⟨q,o,s⟩ := v.map
  refine (Loom.pull_event o (Loom.borel_circuit c K m)).agree fun r hr => ?_
  rw [s r hr]
  refine ⟨fun h => ⟨_,v.1 _,e _,h⟩,?_⟩
  rintro ⟨t,_,l,w⟩
  rwa [show Z r = t from V.laws.ext _ _ fun j => (e r j).trans (l j).symm]

end IU13B1.Skipped
