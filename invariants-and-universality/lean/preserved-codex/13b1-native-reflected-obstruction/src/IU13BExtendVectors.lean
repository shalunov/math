import IU13BExtendLinks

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

def questions (a b c d : α) : Fin 4 → α :=
  Fin.cases (motive := fun _ => α) a
      (Fin.cases (motive := fun _ => α) b
      (Fin.cases (motive := fun _ => α) c
      (Fin.cases (motive := fun _ => α) d
      (fun j => Fin.elim0 j))))

theorem questions_all {p : α → Prop} {a b c d : α} 
    (ha : p a) (hb : p b) (hc : p c) (hd : p d) :
    ∀ i, p (questions a b c d i) := by
  unfold questions
  refine Fin.forall_fin_succ.mpr ⟨ha,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨hb,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨hc,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨hd,?_⟩
  exact fun j => Fin.elim0 j

def evidenceRows (a b c d e f g h : α) : Fin 8 → α :=
  Fin.cases (motive := fun _ => α) a
      (Fin.cases (motive := fun _ => α) b
      (Fin.cases (motive := fun _ => α) c
      (Fin.cases (motive := fun _ => α) d
      (Fin.cases (motive := fun _ => α) e
      (Fin.cases (motive := fun _ => α) f
      (Fin.cases (motive := fun _ => α) g
      (Fin.cases (motive := fun _ => α) h
      (fun j => Fin.elim0 j))))))))

theorem evidenceRows_all {p : α → Prop} {a b c d e f g h : α} 
    (ha : p a) (hb : p b) (hc : p c) (hd : p d) (he : p e) (hf : p f) (hg : p g) (hh : p h) :
    ∀ i, p (evidenceRows a b c d e f g h i) := by
  unfold evidenceRows
  refine Fin.forall_fin_succ.mpr ⟨ha,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨hb,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨hc,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨hd,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨he,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨hf,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨hg,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨hh,?_⟩
  exact fun j => Fin.elim0 j

def indices (a b c d e f : α) (s : Fin 24 → α) : Fin 30 → α :=
  Fin.cases (motive := fun _ => α) a
      (Fin.cases (motive := fun _ => α) b
      (Fin.cases (motive := fun _ => α) c
      (Fin.cases (motive := fun _ => α) d
      (Fin.cases (motive := fun _ => α) e
      (Fin.cases (motive := fun _ => α) f
      (s))))))

theorem indices_all {p : α → Prop} {a b c d e f : α} {s : Fin 24 → α}
    (ha : p a) (hb : p b) (hc : p c) (hd : p d) (he : p e) (hf : p f) (t : ∀ i, p (s i)) :
    ∀ i, p (indices a b c d e f s i) := by
  unfold indices
  refine Fin.forall_fin_succ.mpr ⟨ha,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨hb,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨hc,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨hd,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨he,?_⟩
  refine Fin.forall_fin_succ.mpr ⟨hf,?_⟩
  exact t

def fields (s : Fin 30 → α) (j : Fin 24) :=
  s j.succ.succ.succ.succ.succ.succ

theorem read_indices {a b c d e f : α} {s : Fin 24 → α} :
    fields (indices a b c d e f s) = s := by
  funext j
  rfl

end IU13B1.CrossCut
