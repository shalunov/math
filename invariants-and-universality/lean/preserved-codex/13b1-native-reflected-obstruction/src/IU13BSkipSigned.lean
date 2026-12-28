import IU13BSkipAlgebra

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


def AssignmentTrace (e : Inclusion V W') (g : Generic (tripleOrder A₀) G)
    (X : V.obj) (U : W'.obj) :=
  BorelC W' U ∧ ∀ x y, (Ext (factor_first g)).atPair (IU13B2.Dyadic.F (factor_first g))
    (ck (factor_first g) x) (ck (factor_first g) y) →
    (W'.mem (e.j x) U ↔ V.atPair X x y)

theorem signed_events (g : Generic (tripleOrder A₀) G) (ft : FactorTower e A₀ g)
    (tp : ∀ U, W'.mem U t₂ ↔ CantorOpen W' U) (gen : Generated W' (C W') t₂ B₂)
    (both : JointTrace W' B₂ A₂ D₂)
    (left : ∀ x y, real V x → real V y → (W'.atPair A₂ (e.j x) (e.j y) ↔ V.atPair X x y))
    (right : ∀ x y, real V x → real V y → (W'.atPair D₂ (e.j x) (e.j y) ↔ V.atPair Y x y)) :
    ∃ U W, complement W' (C W') U W ∧ AssignmentTrace e g X U ∧ AssignmentTrace e g Y W := by
  obtain ⟨_,early,_,_,N,edge,k,later,_,_⟩ := ft
  obtain ⟨U,W,m,l,q,b⟩ := both V A₀ N edge _ (factor_first g) _ (factor_second g) k
  have eq (x) : (Successor.through (factor_first g)
      (Successor.later (secondPresentation A₀ edge (factor_first g)) (factor_second g) k)).j x =
      e.j x := (later _).trans (early _)
  have read (x y) (v : (Ext (factor_first g)).atPair (IU13B2.Dyadic.F (factor_first g))
      (ck (factor_first g) x) (ck (factor_first g) y)) :
      (W'.mem (e.j x) U ↔ V.atPair X x y) ∧ (W'.mem (e.j x) W ↔ V.atPair Y x y) := by
    obtain ⟨z,i,f⟩ := (f_bit (factor_first g) x y).mp v
    obtain ⟨hx,hy⟩ := inputs ((factor_first g).valid _ i) f
    have l' := b _ _ v
    rw [eq x,eq y] at l'
    exact ⟨l'.1.trans (left _ _ hx hy),l'.2.trans (right _ _ hx hy)⟩
  exact ⟨_,_,q,⟨(borel_equiv tp gen).mp m,fun x y i => (read x y i).1⟩,
    (borel_equiv tp gen).mp l,fun x y i => (read x y i).2⟩

end IU13B1.Skipped
