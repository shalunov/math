import IU13BPriorLift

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


def Fits (V : ZFCModel.{0}) (I x z w : V.obj) :=
  ∃ y p, w = V.ordered y p ∧ V.mem p I ∧ V.atPair x y p ∧ z = interpret V I y

def Indexed (V : ZFCModel.{0}) (o T I x r : V.obj) :=
  ∀ u, u = interpret V I x → V.AtMost u o → ∀ z, V.mem z u →
    ∃ n y p, V.mem n o ∧ V.mem y T ∧ V.mem p T ∧ (∃ j, j = V.ordered y p ∧ V.atPair r n j) ∧
      ∀ w, V.atPair r n w → Fits V I x z w

theorem fitsF (I x z w : Nat) :
    Uniform (fun V s => Fits V (s I) (s x) (s z) (s w)) := by
  unfold Fits
  repeat first | apply valueF | apply memF | apply SyntaxAll.entryF | apply SyntaxAll.pairF | apply con | apply exF

theorem atMostF (u o : Nat) :
    Uniform (fun V s => V.AtMost (s u) (s o)) := by
  let Q := fun (V : ZFCModel.{0}) (s : Nat → V.obj) =>
    ∃ f, V.Map f (s u) (s o) ∧ ∀ a b c, V.atPair f a c → V.atPair f b c → a = b
  apply SyntaxAll.change (P₀ := Q)
  · unfold Q
    repeat first | apply graph_mapF | apply SyntaxAll.entryF | apply toF | apply allF | apply eqF | apply con | apply exF
  intro M s
  constructor
  · rintro ⟨f,m,h⟩
    exact ⟨f,m,fun x y i j r => h x y _ (m.2 x i).2 (r.symm ▸ (m.2 y j).2)⟩
  rintro ⟨f,m,h⟩
  exact ⟨f,m,fun _ _ _ k y => h _ _ (pair_domain m k).1 (pair_domain m y).1
    ((map_at m k).trans (map_at m y).symm)⟩

theorem indexedF (o T I x r : Nat) :
    Uniform (fun V s => Indexed V (s o) (s T) (s I) (s x) (s r)) := by
  unfold Indexed
  repeat first | apply valueF | apply atMostF | apply fitsF | apply memF | apply SyntaxAll.entryF | apply toF | apply allF | apply con | apply exF | apply SyntaxAll.pairF

end IU13B1.Prior
