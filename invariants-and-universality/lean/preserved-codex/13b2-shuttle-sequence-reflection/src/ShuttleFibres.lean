import ShuttleLinked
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

def fibreOrder (o : OrderOn V P L) (a : V.obj) (G : Set V.obj) :
    IU11121.Forcing.Order V.toSets where
  valid := InFibre V P a G
  below := V.atPair L
  refl := fun _ k => o.refl _ k.1
  trans := fun h k b => o.transitive _ _ _ h.1 k.1 b.1

theorem lift_given [Countable V.obj] (it : Iteration V P L T D₀) (i : V.mem a V.omegaTwo)
    (c : Cut V P a Q) (g : Generic (internalOrder (cut_order it.orderOn c)) G)
    (u : V.mem p P) (l : Bank13B2.Prefix V p a q) (r : q ∈ G) :
    ∃ I, Generic (internalOrder it.orderOn) I ∧ segment V I Q = G ∧ p ∈ I := by
  have h := (meeting_iff _).mp g
  obtain ⟨I,t,y⟩ := generate (fibreOrder it.orderOn a G) (show InFibre V P a G p from ⟨u,_,r,l⟩)
  have old (x) (b : x ∈ I) : InFibre V P a G x := t.valid _ b
  have bound (x z) (b : x ∈ I) (d : V.mem z Q) (w : V.atPair L x z) : z ∈ G := by
    obtain ⟨v,j,n,k⟩ := old x b
    exact h.weak _ _ n d ((it.projections.restrict _ i _ _ v k).2.2.1 _
      ((c _).mp d).1 ((c _).mp d).2 w)
  have dec : Meets V P L I := by
    refine ⟨fun _ z => (old _ z).1,t.nonempty,?_,?_,?_⟩
    · intro x z b d w
      obtain ⟨j,k⟩ := prefix_exists V z a
      have r₀ := it.projections.restrict _ i _ _ d k
      have j₀ := (c _).mpr ⟨r₀.1,prefix_early k⟩
      have b₀ := bound _ _ b j₀ (it.transitive _ _ _ (old _ b).1 d r₀.1 w r₀.2.1)
      exact t.weaker _ b _ ⟨old _ b,⟨d,_,b₀,k⟩,w⟩
    · intro x z b d
      obtain ⟨j,k,l₀,u₀⟩ := t.directed _ b _ d
      exact ⟨j,k,l₀.2.2,u₀.2.2⟩
    intro D d
    obtain ⟨x,b,w|w⟩ := t.ground D
    · exact ⟨x,w,b⟩
    obtain ⟨v,v₀,e,n⟩ := dense_fibre it i c h d (old _ b)
    exact (w _ ⟨v₀,old _ b,e⟩ n).elim
  exact ⟨I,(meeting_iff _).mpr dec,maximal_filter (cut_order it.orderOn c)
    (Bank13B2.project it.projections i c dec) h
    (fun _ b => bound _ _ b.1 b.2 (it.orderOn.refl _ (old _ b.1).1)),y⟩

end IU13B2.Dyadic.InternalTree.Loom
