import IU13BCausalSlot

namespace IU13B1.Causal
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
variable {δ : Rule}
variable {o : V.obj}

def Pack (V : ZFCModel.{0}) (a F o P W f j : V.obj) :=
  ∃ b c d e, a = V.ordered b c ∧ b = V.ordered F o ∧ c = V.ordered d e ∧
    d = V.ordered P W ∧ e = V.ordered f j

theorem packF (a F o P W f j : Nat) :
    Uniform (fun V s => Pack V (s a) (s F) (s o) (s P) (s W) (s f) (s j)) := by
  unfold Pack
  packetFO

theorem pack (V : ZFCModel.{0}) (F o P W f j : V.obj) : ∃ a, Pack V a F o P W f j :=
  ⟨_,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩

theorem unique {F' o' P' W' f' j' : V.obj}
    (h : Pack V a F o P W f j) (k : Pack V a F' o' P' W' f' j') :
    F = F' ∧ o = o' ∧ P = P' ∧ W = W' ∧ f = f' ∧ j = j' := by
  obtain ⟨_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩ := h
  obtain ⟨_,_,_,_,e,rfl,rfl,rfl,rfl⟩ := k
  obtain ⟨a,b⟩ := ordered_inj e
  obtain ⟨rfl,rfl⟩ := ordered_inj a
  obtain ⟨c,d⟩ := ordered_inj b
  obtain ⟨rfl,rfl⟩ := ordered_inj c
  obtain ⟨rfl,rfl⟩ := ordered_inj d
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def ReadSlot (V : ZFCModel.{0}) (F o P W f j B i v : V.obj) :=
  V.mem i W ∧ ∃ k u, V.atPair j i k ∧ V.atPair f v u ∧
    ∃ H, History V P W f B i H ∧ Slot V F o k H u

theorem readF (F o P W f j B i v : Nat) :
    Uniform (fun V s => ReadSlot V (s F) (s o) (s P) (s W) (s f) (s j) (s B) (s i) (s v)) := by
  unfold ReadSlot
  repeat first | apply slotF | apply historyF | apply memF | apply SyntaxAll.entryF
               | apply con | apply exF

def program : Rule := fun V a B i v =>
  ∃ F o P W f j, Pack V a F o P W f j ∧ ReadSlot V F o P W f j B i v

theorem expressed : Express program := by
  intro a B i v
  unfold program
  repeat first | apply readF | apply packF | apply con | apply exF

end IU13B1.Causal
