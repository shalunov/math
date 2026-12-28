import IU13BSkipFinite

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

theorem ScanTest.some_vector {P : Γ → V.obj → (Fin d₀' → V.obj) → Prop}
    (c : ∀ {Δ : Type} {ρ₁ : Δ → Nat → V.obj} (σ : Δ → Γ), Weakens V ρ₀ ρ₁ σ →
      ∀ s : Δ → Fin d₀' → V.obj, (∀ j, Label (V := V) ρ₁ (fun u => s u j)) →
        ScanTest V ρ₁ (fun u r => P (σ u) r (s u))) :
    ScanTest V ρ₀ (fun u r => ∃ s, (∀ j, V.mem (s j) V.omega) ∧ P u r s) :=
  (ScanTest.all_vector (P := fun u r s => ¬ P u r s) (fun σ e s m => (c σ e s m).neg)).neg.iff_of
    fun _ _ => by simp

theorem ScanTest.equal (a : Label (V := V) ρ₀ I₀) (b : Label (V := V) ρ₀ J₁) :
    ScanTest V ρ₀ (fun u _ => I₀ u = J₁ u) := by
  refine ⟨fun _ => constant_event _ _,push I₀ (fun _ => J₁),.eq 1 2,?_,fun _ _ => Iff.rfl⟩
  intro n
  cases n
  · exact a
  exact b

def Tagged (V : ZFCModel.{0}) (x i : V.obj) :=
  ∀ n, V.mem n V.omega → (V.mem n x ↔ n = i)

theorem Register.tagged {F : V.obj → V.obj} (a : Register V F) (h : Label (V := V) ρ₀ I₀) :
    ScanTest V ρ₀ (fun u r => Tagged V (F r) (I₀ u)) :=
  ScanTest.all (P := fun u r n => V.mem n (F r) ↔ n = I₀ u)
    ((a.2 (Label.top _)).equiv (ScanTest.equal (Label.top _) h.prev))

def Marks (V : ZFCModel.{0}) (x s : Fin d₀' → V.obj) :=
  (∀ j, V.mem (s j) V.omega) ∧ ∀ j, Tagged V (x j) (s j)

theorem Marks.unique {s u t : Fin d₀' → V.obj} (m : Marks V s u) (k : Marks V s t) :
    u = t :=
  funext fun j => (k.2 j _ (m.1 j)).mp ((m.2 j _ (m.1 j)).mpr rfl)

theorem labels_exist (s : Fin d₀' → V.obj) (t : ∀ j, V.mem (s j) V.omega) :
    ∃ r, (∀ j, real V (r j)) ∧ Marks V r s := by
  have l (j) : ∃ x, ∀ n, V.mem n x ↔ V.mem n V.omega ∧ n = s j :=
    V.cut V.omega (V.env (s j)) (fun w => w 0 = w 1) (by int16410)
  choose r h using l
  exact ⟨r,fun j => (V.laws.power_spec _ _).mpr (fun _ m => ((h j _).mp m).1),
    t,fun j n p => (h j n).trans (and_iff_right p)⟩

theorem marked_event {P : V.obj → (Fin d₀' → V.obj) → Prop} {F : Fin d₀' → V.obj → V.obj}
    (t : ∀ j, Register V (F j))
    (h : ∀ {Γ : Type} {ρ₀ : Γ → Nat → V.obj} (s : Γ → Fin d₀' → V.obj),
      (∀ j, Label (V := V) ρ₀ (fun u => s u j)) → ScanTest V ρ₀ (fun u r => P r (s u))) :
    Rise.Event V (fun r => ∃ s, Marks V (fun j => F j r) s ∧ P r s) := by
  let frame := fun (_ : Unit) (_ : Nat) => V.empty
  have q : ScanTest V frame (fun _ r => ∃ s, (∀ j, V.mem (s j) V.omega) ∧
      (∀ j, Tagged V (F j r) (s j)) ∧ P r s) := by
    apply ScanTest.some_vector
    intro Δ ρ₁ σ e s m
    exact (ScanTest.finite (fun j => (t j).tagged (m j))).both (h s m)
  exact (q.1 ()).agree fun _ _ => exists_congr fun _ => and_assoc.symm

end IU13B1.Skipped
