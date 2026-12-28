import IU13BPriorPortable

namespace IU13B1.Prior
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


open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {h : V.obj} {env : Env V}
variable {α : Property}

open IU13B1.Bound
variable {yes : Bool}

def Marked (V : ZFCModel.{0}) (o h g u r : V.obj) :=
  (∀ i, V.mem i o → ∀ j, V.mem j o →
    Candidate.Bit V h g r u i → Candidate.Bit V h g r u j → i = j) ∧
  ∃ i, V.mem i o ∧ Candidate.Bit V h g r u i

theorem mark_test (o h g u r : Nat) :
    Both (fun V s => Marked V (s o) (s h) (s g) (s u) (s r)) := by
  unfold Marked
  apply all_of
  · apply every
    apply every
    exact implies (bitB (h+2) (g+2) (r+2) (u+2) 1)
      (implies (bitB (h+2) (g+2) (r+2) (u+2) 0) (eqB 1 0))
  apply IU13B1.Bound.found
  exact bitB (h+1) (g+1) (r+1) (u+1) 0

def Reply (V : ZFCModel.{0}) (yes : Bool) (o h t g r x : V.obj) :=
  ¬Marked V o h g t r ∨
    (∃ R, IU13B1.Bound.Tree V o h t r R ∧ Broken V o R) ∨
    Answers V yes o h t g t r x

theorem reply_test (yes : Bool) (o h t g r x : Nat) :
    Portable (fun V s => Reply V yes (s o) (s h) (s t) (s g) (s r) (s x)) := by
  unfold Reply
  apply disj (mark_test o h g t r).2
  apply disj _ (answersP yes o h t g t r x)
  apply IU13B1.Bound.some
  exact conj (treeB (o+1) (h+1) (t+1) (r+1) 0).1 (brokenP (o+1) 0)

end IU13B1.Prior
