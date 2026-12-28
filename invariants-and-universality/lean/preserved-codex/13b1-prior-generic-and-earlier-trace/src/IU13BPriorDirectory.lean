import IU13BPriorIndex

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


def OnPair (V : ZFCModel.{0}) (F o T j r : V.obj) :=
  ∃ i x I, j = V.ordered i x ∧ Initial V F i I ∧ Indexed V o T I x r

theorem onPairF (F o T j r : Nat) :
    Uniform (fun V s => OnPair V (s F) (s o) (s T) (s j) (s r)) := by
  unfold OnPair
  repeat first | apply initialF | apply indexedF | apply SyntaxAll.pairF | apply exF | apply con

def Directory (V : ZFCModel.{0}) (o F d T v : V.obj) :=
  ∀ i x, V.mem i d → V.mem x T →
    ∃ j r, j = V.ordered i x ∧ V.atPair v j r ∧ (∀ r', V.atPair v j r' → r' = r) ∧
      OnPair V F o T j r

theorem directoryF : Uniform (fun V s => Directory V (s 1) (s 2) (s 3) (s 4) (s 0)) := by
  unfold Directory
  repeat first | apply onPairF | apply SyntaxAll.pairF | apply SyntaxAll.entryF | apply memF | apply eqF | apply allF | apply toF | apply exF | apply con

theorem directory (t' : V.isTrans T) (F d : V.obj) :
    ∃ v, Directory V V.omega F d T v := by
  obtain ⟨K,k'⟩ := V.cartesian T T
  obtain ⟨D,d'⟩ := V.cartesian V.omega K
  obtain ⟨X,u⟩ := V.cartesian d T
  obtain ⟨R,r⟩ := V.relate X (V.power D) (push F (push V.omega (V.env T)))
    (fun s => OnPair V (s 2) (s 3) (s 4) (s 0) (s 1)) (localD (onPairF 5 6 7 0 1) V)
  change V.Rel X (V.power D) R (OnPair V F V.omega T) at r
  obtain ⟨v,m,h⟩ := select r (by
    intro j b
    obtain ⟨i,x,_,l,rfl⟩ := (u _).mp b
    obtain ⟨I,c⟩ := Causal.initial V F i
    obtain ⟨r',a,b'⟩ := index t' l I k' d'
    exact ⟨_,a,i,x,I,rfl,c,b'⟩)
  refine ⟨v,?_⟩
  intro i x y z
  have p' := (product_entry u _ _).mpr ⟨y,z⟩
  exact ⟨_,_,rfl,(m.2 _ p').2,fun _ j => (map_at m j).symm,h _ p'⟩

end IU13B1.Prior
