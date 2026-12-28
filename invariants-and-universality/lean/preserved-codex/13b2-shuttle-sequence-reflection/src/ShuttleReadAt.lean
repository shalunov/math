import ShuttleFibres
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem read_at [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty) (m : Mounted s N₀ Y₀ U₀ S₀)
    (k : Cut V P J Q) (h : V.mem J V.omegaOne) (n : V.mem V.empty J)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    (v : vertical V A) (a : Circuit V X Y U F) (u : V.mem i X) (d : Grid V π)
    (c : compiled V X Y K π i f) (w : constraints V D) (b : V.Map f (C V) D)
    {x : (extension M g).obj} (t : GraphTrace V Q₀ R₀ A f G (checkInclusion M g) x) :
    readerConclusion sys A Q₀ R₀ := by
  obtain ⟨R,l⟩ := cut_exists V P V.omegaOne
  obtain ⟨I,y,r⟩ := extend_cut sys.iter (V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ h) k g
  let N := Cross.graph (cut_order sys.iter.orderOn l)
  let z := segment_generic sys.iter V.laws.omegaTwo_spec.2.1 l y
  have e := (segment_twice (G := I) k l (V.laws.omegaOne_spec.1.1.1 _ h)).trans r
  have law {G'} (g' : Generic (internalOrder (cut_order sys.iter.orderOn k)) G')
      (eq : segment V (segment V I R) Q = G') {x' : (extension M g').obj}
      (t' : GraphTrace V Q₀ R₀ A f G' (checkInclusion M g') x') : readerConclusion sys A Q₀ R₀ := by
    subst G'
    obtain ⟨j,q,_⟩ := segment_inclusion N z M g'
    exact read_joint sys s m l N z v a u d c w b
      ((trace_segment _ _ j q (cut_inside s.right k
        (one_sub (ord_mem V.laws.omegaOne_spec.1.1 h) n)) w b _ t'.1).mp t')
  exact law g e t

end IU13B2.Dyadic.InternalTree.Loom
