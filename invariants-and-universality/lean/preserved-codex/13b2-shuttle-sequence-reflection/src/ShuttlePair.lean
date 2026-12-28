import ShuttleReadAt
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

def linkedWitness (V : ZFCModel.{0}) (Q₀ R₀ A U f B k τ N p : V.obj)
    (O : IU11121.Forcing.Order V.toSets) (M : Presentation O)
    (Q : V.obj) (G : Set V.obj) (e : Inclusion V E)
    (I : Set V.obj) (g : Generic O I) (j : Inclusion E (extension M g)) :=
  let v := checkInclusion M g
  segment V I Q = G ∧ (∀ x, j.j (e.j x) = v.j x) ∧
    localEvaluation M A U f p τ N g ∧
    GraphTrace V Q₀ R₀ B k G v (g.name τ) ∧ ownSigned V A f Q₀ R₀ B k G v (g.name τ)

theorem extension_along (M : Presentation O) (g : Generic O I)
    {O' : IU11121.Forcing.Order V.toSets} (N : Presentation O') (h : Generic O' G)
    (d : segment V I Q = G) :
    ∃ j : Inclusion (extension N h) (extension M g),
      ∀ x, j.j ((checkInclusion N h).j x) = (checkInclusion M g).j x := by
  subst G
  obtain ⟨j,w,_⟩ := segment_inclusion M g N h
  exact ⟨j,w⟩

theorem paired_lift [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (k₀ : Cut V P J Q) (v : V.mem J V.omegaTwo) (d : V.sub R₀ Q)
    (M' : Presentation (internalOrder (cut_order sys.iter.orderOn k₀)))
    (h : Generic (internalOrder (cut_order sys.iter.orderOn k₀)) G)
    (u : V.mem q P) (l : Bank13B2.Prefix V q J q₀) (a : q₀ ∈ G)
    (w : readOnCut V L A U f Q₀ R₀ B k G)
    (z : ∀ {I}, ∀ g : Generic (internalOrder sys.iter.orderOn) I, q ∈ I →
      localEvaluation M A U f p τ N g ∧ GraphTrace V Q₀ R₀ B k I (checkInclusion M g) (g.name τ)) :
    ∃ I, ∃ g : Generic (internalOrder sys.iter.orderOn) I,
      ∃ j : Inclusion (extension M' h) (extension M g), q ∈ I ∧
        linkedWitness V Q₀ R₀ A U f B k τ N p _ M Q G (checkInclusion M' h) I g j := by
  obtain ⟨I,g,r,b⟩ := lift_given sys.iter v k₀ h u l a
  obtain ⟨j,t⟩ := extension_along M g M' h r
  obtain ⟨y,z₀⟩ := z g b
  have tr : GraphTrace V Q₀ R₀ B k G (checkInclusion M g) (g.name τ) := by
    rw [←r]
    exact ⟨z₀.1,fun x y m n e => z₀.2 x y m n ((root_segment d).mp e)⟩
  exact ⟨I,g,j,b,r,t,y,tr,(w.2 _ _).mpr ⟨tr.1,fun x y _ => tr.2 x y⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
