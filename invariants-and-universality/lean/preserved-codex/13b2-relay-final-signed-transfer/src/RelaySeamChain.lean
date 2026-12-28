import RelaySeamLower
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

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

structure Serviced (V : ZFCModel.{0}) (U J B R : V.obj) : Prop extends Serving V U J B R where
  sides : admitsCut V U (ciSide 1 2 0 3).choose

noncomputable def serviceLaws :=
  basicLaws [ciScreenSet.choose,ciRichSet.choose,(ciSide 1 2 0 3).choose]

theorem Serviced.exact (h : Serviced V U J B R) (k : Cut V B i Q) (m : V.mem i J ∨ i = J)
    (f : LocalFilter V Q R U G) (g : LocalFilter V Q R U I) (e : G ⊆ I) : G = I := by
  apply Set.Subset.antisymm e
  intro p a
  obtain ⟨u,v⟩ := g.inside _ a
  have n := h.earlyIn k m
  obtain ⟨D,d,w⟩ := from_sep (ciSide 1 2 0 3) h.sides h.transitive n
    (r₀ := push Q (push R (V.env p))) (in_push _ (in_push _ (fun _ => u) h.order) n)
  have t : forkSet V Q R p p D := fun x => (w x).trans
    (and_congr_right (fun _ => ⟨fun z => ⟨z,z⟩,And.left⟩))
  obtain ⟨x,z,_,l⟩ := f.meets _ d (fork_is_dense (cut_order h.law k) v t)
  obtain ⟨y,r,c,b⟩ := g.directed _ (e z) _ a
  exact f.weak _ z _ u v (((t _).mp l).2.1.resolve_right
    (fun no => no ⟨y,(g.inside _ r).2,c,b⟩))

structure SelectedRows (V : ZFCModel.{0}) (U B R : V.obj) (Z : Set V.obj) : Prop where
  valid : ∀ p ∈ Z, V.mem p B
  directed : ∀ p ∈ Z, ∀ q ∈ Z, ∃ r ∈ Z, V.atPair R r p ∧ V.atPair R r q
  meets : Hits V B R U Z

def takeRows (V : ZFCModel.{0}) (B R : V.obj) (Z : Set V.obj) :=
  {p | V.mem p B ∧ ∃ q ∈ Z, V.atPair R q p}

theorem SelectedRows.generated (h : Serving V U J B R) (g : SelectedRows V U B R G) :
    LocalFilter V B R U (takeRows V B R G) := by
  have incl : G ⊆ takeRows V B R G :=
    fun _ i => ⟨g.valid _ i,_,i,h.law.refl _ (g.valid _ i)⟩
  refine ⟨fun _ i => ⟨h.transitive _ h.carrier _ i.1,i.1⟩,?_,?_,?_,?_⟩
  · obtain ⟨p,i,_⟩ := g.meets B h.carrier ⟨refl _,fun _ i => ⟨_,i,h.law.refl _ i⟩⟩
    exact ⟨_,incl i⟩
  · rintro p ⟨m,q,v,e⟩ t _ n d
    exact ⟨n,q,v,h.law.transitive _ _ _ (g.valid _ v) m n e d⟩
  · rintro p ⟨m,q,v,e⟩ z ⟨n,t,u,d⟩
    obtain ⟨r,l,a,b⟩ := g.directed _ v _ u
    exact ⟨r,incl l,h.law.transitive _ _ _ (g.valid _ l) (g.valid _ v) m a e,
      h.law.transitive _ _ _ (g.valid _ l) (g.valid _ u) n b d⟩
  intro D d b
  obtain ⟨p,v,u⟩ := g.meets _ d b
  exact ⟨p,incl v,u⟩

end IU13B2.Dyadic.InternalTree.Loom
