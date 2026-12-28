import IU13BPriorSpan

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


def Under (V : ZFCModel.{0}) (A l : V.obj) :=
  ∀ x y, V.mem x A → V.atPair l x y → V.mem y A

def Managed (V : ZFCModel.{0}) (A o S l b u h : V.obj) :=
  V.AtMost A o ∧ V.sub S A ∧ (∀ x y, V.mem x A → V.mem y A → V.mem (V.ordered x y) A) ∧
    Under V A l ∧ Under V A b ∧ Under V A u ∧ Under V A h

def Eligible (V : ZFCModel.{0}) (J L a p o S l b u h r : V.obj) :=
  ∃ A q, Managed V A o S l b u h ∧ Reading.Master V J L A q ∧ Bank13B2.Prefix V q a r ∧
    V.atPair L q p

theorem underF (A l : Nat) : Uniform (fun V s => Under V (s A) (s l)) := by
  unfold Under
  packetFO

theorem pairMemF (a b c : Nat) : Uniform (fun V s => V.mem (V.ordered (s a) (s b)) (s c)) :=
  SyntaxAll.entryF c a b

theorem managedF (A o S l b u h : Nat) :
    Uniform (fun V s => Managed V (s A) (s o) (s S) (s l) (s b) (s u) (s h)) := by
  unfold Managed
  repeat first | apply atMostF | apply subF | apply underF | apply pairMemF | apply memF | apply toF | apply allF | apply con

theorem eligibleF (J L a p o S l b u h r : Nat) :
    Uniform (fun V s => Eligible V (s J) (s L) (s a) (s p) (s o) (s S) (s l) (s b) (s u) (s h) (s r)) := by
  unfold Eligible
  repeat first | apply managedF | apply masterF | apply preF | apply SyntaxAll.entryF | apply exF | apply con

theorem closed_under (c : Collapse V H A U f (Causal.missed :: l₀)) (h : V.isTrans H)
    (m : V.Map l X Y) (k : V.mem l A) : Under V A l := by
  intro x y a r
  rw [←map_at m r]
  exact Causal.lookup c h (List.Mem.head _) m k a (pair_domain m r).1

end IU13B1.Prior
