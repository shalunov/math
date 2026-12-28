import IU13BSkipMark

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

def Block {d l n : Nat} (V : ZFCModel.{0})
    (H : V.obj → V.obj → (Fin d → V.obj) → (Fin l → V.obj) → (Fin n → V.obj) → Prop)
    (x y : V.obj) :=
  ∃ Z, (∀ i, real V (Z i)) ∧ ∃ s, (∀ j, V.mem (s j) V.omega) ∧
    ∀ W, (∀ i, real V (W i)) → H x y Z s W

theorem quantify {d l n : Nat}
    {H : V.obj → V.obj → (Fin d → V.obj) → (Fin l → V.obj) → (Fin n → V.obj) → Prop}
    (p : Grid V π)
    (h : ∀ X Y (Z : Fin d → V.obj → V.obj) (W : Fin n → V.obj → V.obj), Register V X → Register V Y → (∀ i, Register V (Z i)) →
      (∀ i, Register V (W i)) →
      ∀ {Γ : Type} {ρ₀ : Γ → Nat → V.obj} (s : Γ → Fin l → V.obj),
      (∀ j, Label (V := V) ρ₀ (fun u => s u j)) →
        ScanTest V ρ₀ (fun u r => H (X r) (Y r) (fun i => Z i r) (s u) (fun i => W i r))) :
    Two V (Block V H) := by
  obtain ⟨F,f,e⟩ := bundle p d
  obtain ⟨K,k,t⟩ := bundle p l
  obtain ⟨G,g,c⟩ := bundle p n
  obtain ⟨A,a,u⟩ := extractor V π V.empty
  obtain ⟨B,b,v⟩ := extractor V π V.one
  let q := fun x y z w => ∃ s, Marks V (fun i => K i (B z)) s ∧
    H x y (fun i => F i (A z)) s (fun i => G i w)
  refine ⟨q,?_,?_⟩
  · intro X Y Z W hx hy hz hw
    exact marked_event (P := fun r s => H (X r) (Y r)
        (fun i => F i (A (Z r))) s (fun i => G i (W r)))
      (fun i => (k i).2 _ (b.2 Z hz))
      (h X Y (fun i r => F i (A (Z r))) (fun i r => G i (W r)) hx hy
        (fun i => (f i).2 _ (a.2 Z hz)) (fun i => (g i).2 W hw))
  intro x y _ _
  constructor
  · rintro ⟨Z,rz,s,m,test⟩
    obtain ⟨z,hz,iz⟩ := e Z rz
    obtain ⟨S,hs,j⟩ := labels_exist s m
    obtain ⟨z',hz',iz'⟩ := t S hs
    obtain ⟨r,hr,i,_⟩ := four_rows p z z' V.empty V.empty
    have h₀ : (fun k => F k (A r)) = Z := by
      rw [u z r hz (fun _ h => (i _ h).1)]
      exact funext iz
    have h₁ : (fun k => K k (B r)) = S := by
      rw [v z' r hz' (fun _ h => (i _ h).2.1)]
      exact funext iz'
    refine ⟨r,hr,fun w _ => ⟨s,?_,?_⟩⟩
    · rw [h₁]
      exact j
    rw [h₀]
    exact test _ (fun i => (g i).1 w)
  rintro ⟨z,_,test⟩
  obtain ⟨s,j,_⟩ := test _ (a.1 V.empty)
  refine ⟨fun i => F i (A z),fun i => (f i).1 _,s,j.1,?_⟩
  intro W rw'
  obtain ⟨w,hw,iw⟩ := c W rw'
  obtain ⟨s',j',q'⟩ := test _ hw
  rw [j'.unique j,show (fun i => G i w) = W from funext iw] at q'
  exact q'

end IU13B1.Skipped
