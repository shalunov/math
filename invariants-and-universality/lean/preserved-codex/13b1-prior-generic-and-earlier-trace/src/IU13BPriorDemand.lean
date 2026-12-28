import IU13BPriorMeetings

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


def Requests (V : ZFCModel.{0}) (F x y n v : V.obj) :=
  ∃ t k, t = V.ordered x y ∧ k = V.ordered t n ∧ V.atPair F k v

def Sole (V : ZFCModel.{0}) (H F x y n v : V.obj) :=
  V.mem v H ∧ Requests V F x y n v ∧ ∀ w, Requests V F x y n w → w = v

def requestArgs {α : Type} (H F x y n w : α) : Nat → α :=
  push H (push F (push x (push y (push n (fun _ => w)))))

theorem soleF (H F x y n v : Nat) :
    Uniform (fun V s => Sole V (s H) (s F) (s x) (s y) (s n) (s v)) := by
  unfold Sole Requests
  packetFO

theorem requestF : Uniform (fun V s =>
    ∃ v, Sole V (s 1) (s 2) (s 3) (s 4) (s 5) v ∧ V.mem (s 0) v) := by
  apply exF
  exact con (soleF 2 3 4 5 6 0) (memF 1 0)

theorem discrepancyF : Uniform (fun V s =>
    ∃ v, Sole V (s 0) (s 1) (s 2) (s 3) (s 4) v ∧ v ≠ s 5) := by
  apply exF
  exact con (soleF 1 2 3 4 5 0) (notF (eqF 0 6))

noncomputable def discrepancy : Formula := discrepancyF.choose

def Assured (V : ZFCModel.{0}) (L p H F x y n w : V.obj) :=
  Interpret V L (requestArgs H F x y n w) (.imp discrepancy .bot) p

theorem assuredF (L p H F x y n w : Nat) :
    Uniform (fun M s => Assured M (s L) (s p) (s H) (s F) (s x) (s y) (s n) (s w)) := by
  apply SyntaxAll.change (interpretationF (.imp discrepancy .bot) L p (requestArgs H F x y n w))
  intro M s
  have e : (fun k => s (requestArgs H F x y n w k)) =
      requestArgs (s H) (s F) (s x) (s y) (s n) (s w) := by
    funext k
    rcases k with _|(_|(_|(_|(_|_)))) <;> rfl
  rw [e]
  exact Iff.rfl

end IU13B1.Prior
