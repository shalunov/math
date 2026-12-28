import IU13BSkipTuple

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

def Weakens (V : ZFCModel.{0}) (ρ₀ : Γ → Nat → V.obj) (ρ₁ : Δ → Nat → V.obj) (σ₁ : Δ → Γ) :=
  ∀ {v}, Label (V := V) ρ₀ v → Label (V := V) ρ₁ (fun u => v (σ₁ u))

theorem ScanTest.finite {P : Γ → V.obj → Fin d₀' → Prop}
    (h : ∀ i, ScanTest V ρ₀ (fun u r => P u r i)) :
    ScanTest V ρ₀ (fun u r => ∀ i, P u r i) := by
  induction d₀' with
  | zero =>
    exact (ScanTest.constant V ρ₀ True).iff_of fun _ _ =>
      ⟨fun _ i => Fin.elim0 i,fun _ => trivial⟩
  | succ n ih =>
    exact ((h 0).both (ih (P := fun u r i => P u r i.succ) (fun i => h _))).iff_of
      fun _ _ => Fin.forall_fin_succ.symm

theorem ScanTest.laws {P : Γ → V.obj → Formula → Prop} (l : List Formula)
    (h : ∀ φ, ScanTest V ρ₀ (fun u r => P u r φ)) :
    ScanTest V ρ₀ (fun u r => ∀ φ ∈ l, P u r φ) := by
  induction l with
  | nil => exact (ScanTest.constant V ρ₀ True).iff_of fun _ _ => by simp
  | cons φ l ih => exact ((h φ).both ih).iff_of fun _ _ => by simp

theorem ScanTest.all_vector {P : Γ → V.obj → (Fin d₀' → V.obj) → Prop}
    (c : ∀ {Δ : Type} {ρ₁ : Δ → Nat → V.obj} (σ : Δ → Γ), Weakens V ρ₀ ρ₁ σ →
      ∀ s : Δ → Fin d₀' → V.obj, (∀ j, Label (V := V) ρ₁ (fun u => s u j)) →
        ScanTest V ρ₁ (fun u r => P (σ u) r (s u))) :
    ScanTest V ρ₀ (fun u r => ∀ s, (∀ j, V.mem (s j) V.omega) → P u r s) := by
  induction d₀' generalizing Γ with
  | zero =>
    refine (c id (fun h => h) (fun _ i => Fin.elim0 i) (fun i => Fin.elim0 i)).iff_of ?_
    intro u r
    refine ⟨fun h s _ => ?_,fun h => h _ (fun i => Fin.elim0 i)⟩
    have e : s = fun i => Fin.elim0 i := funext (fun i => Fin.elim0 i)
    rw [e]
    exact h
  | succ n ih =>
    let F := fun (u : V.obj × Γ) (r : V.obj) (s : Fin n → V.obj) =>
      P u.2 r (Fin.cases (motive := fun _ => V.obj) u.1 s)
    have v : ScanTest V (moreRow (V := V) ρ₀)
        (fun u r => ∀ s, (∀ j, V.mem (s j) V.omega) → F u r s) := by
      apply ih
      intro Δ ρ₁ σ w s m
      refine c (fun u => (σ u).2) (fun h => w h.prev)
        (fun u => Fin.cases (motive := fun _ => V.obj) (σ u).1 (s u)) ?_
      intro j
      cases j using Fin.cases with
      | zero => exact w (Label.top _)
      | succ i => exact m i
    refine (ScanTest.all (P := fun u r i => ∀ s, (∀ j, V.mem (s j) V.omega) → F (i,u) r s) v).iff_of ?_
    intro u r
    constructor
    · intro h s m
      have t := h (s 0) (m 0) (fun i => s i.succ) (fun i => m _)
      have e : s = Fin.cases (motive := fun _ => V.obj) (s 0) (fun i => s i.succ) := by
        funext i
        cases i using Fin.cases <;> rfl
      exact (congrArg (P u r) e).mpr t
    intro h i m s g
    exact h _ (Fin.forall_fin_succ.mpr ⟨m,g⟩)

end IU13B1.Skipped
