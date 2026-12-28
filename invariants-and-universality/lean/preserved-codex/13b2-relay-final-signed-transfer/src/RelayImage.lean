import RelayChoice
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

def holdsImages (V : ZFCModel.{0}) (H : V.obj) :=
  ∀ a f b, V.mem a H → V.Map f a b → (∀ x, V.mem x a → V.mem (V.app f x) H) →
    ∃ r, V.mem r H ∧ ∀ x, V.mem x a → V.mem (V.app f x) r

theorem ambient_images (M : Presentation O) (g : Generic O G)
    (h : Universe V k χ H) (p : V.mem M.carrier H) (c : V.Product H M.carrier Z) :
    holdsImages (extension M g) (g.name Z) := by
  let E := extension M g
  have dom := (ambient_semantics M g c).domain
  intro a f b i m w
  obtain ⟨a',j,rfl⟩ := (dom _).mp i
  obtain ⟨t,rfl⟩ := as_name g f
  obtain ⟨B,l,r⟩ := choice_pool h (InternalTree.small_union h (InternalTree.small_union h j))
    p M.edges t
  obtain ⟨Y,y,s⟩ := ambient_set M g h p c l
  refine ⟨_,y,?_⟩
  intro x z
  obtain ⟨i,_,_,u,rfl⟩ := (g.members x a').mp z
  obtain ⟨n,d,e⟩ := (dom _).mp (w _ z)
  have t₀ : (entry 0 1 2).holds g.mem (g.name ∘ Arg V t i n) := by
    apply (holds_entry E.toSets _ E.laws 0 1 2).mpr
    change E.atPair (g.name t) (g.name i) (g.name n)
    rw [e]
    exact (m.2 _ z).2
  obtain ⟨q,o,v⟩ := (satisfaction M g _ _).mp t₀
  obtain ⟨a,l',b'⟩ := r _ _ (BinaryNames.childBound_has u) ((M.valid _).mpr (g.valid _ o))
    ⟨_,d,v⟩
  have k' : E.atPair (g.name t) (g.name i) (g.name a) :=
    (holds_entry E.toSets (g.name ∘ Arg V t i a) E.laws 0 1 2).mp
      ((satisfaction M g _ _).mpr ⟨_,o,b'⟩)
  exact (s _).mpr ⟨_,l',(map_at (M := E) m k').symm⟩

theorem holds_maps (h : SetAlgebra V H) (p : allSubsets V H) (k : holdsImages V H)
    (i : V.mem a H) (m : V.Map f a b) (w : ∀ x, V.mem x a → V.mem (V.app f x) H) :
    V.mem f H := by
  obtain ⟨_,r,z⟩ := k _ _ _ i m w
  obtain ⟨_,d,y⟩ := h.product i r
  apply p _ d
  intro x o
  obtain ⟨_,j,rfl⟩ := m.1 _ o
  exact (y _).mpr ⟨_,_,j,z _ j,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
