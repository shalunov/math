import RelaySeamChain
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

def eventuallyInside (V : ZFCModel.{0}) (R i : V.obj) (G I : Set V.obj) :=
  ∀ p ∈ G, ∃ q ∈ G, V.atPair R q p ∧ ∃ x ∈ I, Bank13B2.Prefix V q i x

theorem SelectedRows.trace (h : Serviced V U J B R) (g : SelectedRows V U B R G)
    (k : Cut V B i Q) (m : V.mem i J) (f : LocalFilter V Q R U I)
    (t : eventuallyInside V R i G I) :
    segment V (takeRows V B R G) Q = I := by
  apply h.exact k (.inl m) (h.lower k m (g.generated h.toServing)) f
  rintro p ⟨⟨v,q,a,e⟩,r⟩
  obtain ⟨y,l,d,x,x₀,b⟩ := t _ a
  have j := h.law.transitive _ _ _ (g.valid _ l) (g.valid _ a) v d e
  have u := h.project.project m (g.valid _ l) b
  exact f.weak _ x₀ _ (h.transitive _ h.carrier _ v) r
    ((u.2.2.2 _ v ((k p).mp r).2).1 j)

theorem Serving.cut_whole (h : Serving V U J B R) : Cut V B J B :=
  fun _ => ⟨fun v => ⟨v,prefix_early (h.project _ v).1⟩,And.left⟩

theorem Serving.segment_at (h : Serving V U J B R)
    (k : Cut V B i Q) (m : V.mem i J ∨ i = J) (f : LocalFilter V B R U G) :
    LocalFilter V Q R U (segment V G Q) := by
  rcases m with u|rfl
  · exact h.lower k u f
  obtain rfl := cut_unique h.cut_whole k
  have eq : segment V G B = G :=
    Set.ext fun _ => ⟨fun t => t.1,fun e => ⟨e,(f.inside _ e).2⟩⟩
  rw [eq]
  exact f

theorem SelectedRows.slice (h : Serviced V U J B R) (g : SelectedRows V U B R G)
    (k : Cut V B j X) (m : V.mem j J ∨ j = J) (q : Cut V B i Q)
    (u : V.mem i J) (v : V.sub i j) (f : LocalFilter V Q R U I)
    (t : eventuallyInside V R i G I) :
    LocalFilter V X R U (segment V (takeRows V B R G) X) ∧
    segment V (segment V (takeRows V B R G) X) Q = I := by
  refine ⟨h.segment_at k m (g.generated h.toServing),?_⟩
  rw [← g.trace h q u f t]
  exact Set.ext fun _ => ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,cut_inside q k v _ z.2⟩,z.2⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
