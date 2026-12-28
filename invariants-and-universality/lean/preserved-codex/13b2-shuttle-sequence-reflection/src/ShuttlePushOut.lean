import ShuttleUniformPrefix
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

def PushesOutside (sys : System V P L T D₀ φ ψ) (c : Cut V P J Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (A f Q₀ R₀ B k q : V.obj) :=
  ∀ S, Count V S → ∃ σ, ReadsSubset V M Q₀ R₀ B k q S σ ∧ GivenName sys c M q σ ∧
    ∀ {G}, ∀ g : Generic (internalOrder (cut_order sys.iter.orderOn c)) G, q ∈ G →
      ownSigned V A f Q₀ R₀ B k G (checkInclusion M g) (g.name σ) ∧
      ∃ x y r, V.mem x (C V) ∧ ¬ V.mem x A ∧ ¬ V.mem x S ∧ V.mem y (C V) ∧
        r ∈ G ∧ Refines (internalOrder (cut_order sys.iter.orderOn c)) r q ∧
        ∀ {I}, ∀ h : Generic (internalOrder (cut_order sys.iter.orderOn c)) I, r ∈ I →
          rootValue V Q₀ R₀ I x y ∧ ¬ (V.atPair B x y ↔
            testPoint (extension M h) ((checkInclusion M h).j (V.app k x)) (h.name σ))

theorem push_out [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (a : Circuit V X Y Z F) (h : V.mem i X) (c : compiled V X Y K π i k) (b : V.Map k (C V) D)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (l : V.mem J V.omegaOne) (r : V.mem V.empty J) (j : Cut V P J Q)
    (M' : Presentation (internalOrder (cut_order sys.iter.orderOn j)))
    (d : Reading.Master V Q L A q₀) (u : Count V A)
    (w : comparisonFailure V Q₀ R₀ A U f B k τ N p q q₀ Q L M M') :
    PushesOutside sys j M' A f Q₀ R₀ B k q₀ := by
  intro S v
  obtain ⟨A',cnt,y⟩ := count_union u v
  obtain ⟨σ,m,t⟩ := fixed_hull_name M' Q₀ R₀ A' B b
  have z {G} (g : Generic (internalOrder (cut_order sys.iter.orderOn j)) G) (q' : q₀ ∈ G) :
      onHull V A' Q₀ R₀ B k G (checkInclusion M' g) (g.name σ) := by
    obtain ⟨_,_,_,g',e,_,⟨_,law,_,tr,_⟩,_⟩ := w g q'
    obtain ⟨_,_,_,t',tot⟩ := prefix_series s j l r sys M' g
    have z' : onHull V A' Q₀ R₀ B k G (checkInclusion M g') (g'.name τ) :=
      ⟨tr.1,fun _ _ _ => tr.2 _ _⟩
    obtain ⟨_,v'⟩ := descend_signed t' tot a h c b cnt e _ law z'
    exact t g _ v'
  refine ⟨σ,⟨m,?_⟩,given_name sys j l M' d.1 (fun {_} g h => (z g h).1),?_⟩
  · intro G g q'
    exact ⟨(z g q').1,fun _ _ m => (z g q').2 _ _ ((y _).mpr (.inr m))⟩
  intro G g q'
  obtain ⟨l',sep,_⟩ := w g q'
  have own := (l'.2 (checkInclusion M' g) (g.name σ)).mpr ⟨(z g q').1,fun x y' j₀ => (z g q').2 x y' ((y _).mpr (.inl j₀))⟩
  obtain ⟨x,y',r',a₁,a₂,b₁,m₁,c₁,t₁⟩ := sep σ own
  refine ⟨own,x,y',r',a₁,a₂,?_,b₁,m₁,c₁,t₁⟩
  exact fun v₁ => (t₁ g m₁).2 ((z g q').2 _ _ ((y _).mpr (.inr v₁)) a₁ b₁ (t₁ g m₁).1)

end IU13B2.Dyadic.InternalTree.Loom
