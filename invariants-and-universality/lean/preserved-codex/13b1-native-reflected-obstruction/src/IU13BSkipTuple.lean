import IU13BSkipFour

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

def Extract (V : ZFCModel.{0}) (F : V.obj → V.obj) :=
  (∀ r, real V (F r)) ∧ ∀ R, Register V R → Register V (fun r => F (R r))

theorem extractor (V : ZFCModel.{0}) (π i : V.obj) :
    ∃ A, Extract V A ∧ ∀ x r, real V x → Row V π r i x → A r = x := by
  have a (r : V.obj) : ∃ z, ∀ n, V.mem n z ↔ V.mem n V.omega ∧ Bit V π r i n :=
    V.cut V.omega (push π (push r (V.env i)))
      (fun s => Bit V (s 1) (s 2) (s 3) (s 0)) (by unfold Bit Address; int16410)
  choose A m using a
  have v (r) : real V (A r) := (V.laws.power_spec _ _).mpr (fun _ e => ((m r _).mp e).1)
  refine ⟨A,⟨v,?_⟩,?_⟩
  · intro R t
    obtain ⟨U,f,g⟩ := t.read π i
    have : (fun r => A (R r)) = U :=
      funext fun r => V.laws.ext _ _ fun _ => (m _ _).trans (g _ _).symm
    exact this.symm ▸ f
  intro x r hx l
  exact Wadge.real_ext (v _) hx fun n e => (m _ _).trans ((and_iff_right e).trans (l n e).symm)

def Bundle (V : ZFCModel.{0}) {d : Nat} (F : Fin d → V.obj → V.obj) :=
  (∀ i, Extract V (F i)) ∧ ∀ s : Fin d → V.obj, (∀ i, real V (s i)) →
    ∃ r, real V r ∧ ∀ i, F i r = s i

theorem bundle (p : Grid V π) (d : Nat) : ∃ F : Fin d → V.obj → V.obj, Bundle V F := by
  obtain ⟨A,a,u⟩ := extractor V π V.empty
  obtain ⟨B,b,v⟩ := extractor V π V.one
  induction d with
  | zero =>
    refine ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ _ =>
      ⟨_,a.1 V.empty,fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨F,e,g⟩ := ih
    let f : Fin (n+1) → V.obj → V.obj :=
      Fin.cases (motive := fun _ => V.obj → V.obj) A (fun i x => F i (B x))
    refine ⟨f,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact a
      | succ j => exact ⟨fun _ => (e j).1 _,fun _ t => (e j).2 _ (b.2 _ t)⟩
    intro s hs
    obtain ⟨y,hy,m⟩ := g (fun j => s j.succ) (fun j => hs j.succ)
    obtain ⟨r,hr,o,_⟩ := four_rows p (s 0) y V.empty V.empty
    have l := u _ r (hs 0) (fun i j => (o i j).1)
    have k := v _ r hy (fun i j => (o i j).2.1)
    refine ⟨_,hr,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact l
    | succ j =>
      change F j (B r) = s j.succ
      exact (congrArg (F j) k).trans (m j)

end IU13B1.Skipped
