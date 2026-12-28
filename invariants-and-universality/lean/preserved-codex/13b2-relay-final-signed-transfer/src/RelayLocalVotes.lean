import RelayObserveReturn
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

def answersAt (V : ZFCModel.{0}) (F B x z v : V.obj) :=
  ∃ y, readsBefore V F x v y ∧ observedAt V B z y

def initialVotes (V : ZFCModel.{0}) (B f F p a : V.obj) :=
  ∀ x v z, V.atPair p x v → V.atPair f x z → V.mem x a → answersAt V F B x z v

theorem answersAt_fo (F B x z v : Nat) :
    Uniform (fun V s => answersAt V (s F) (s B) (s x) (s z) (s v)) := by
  unfold answersAt
  repeat first | apply readsBefore_fo | apply observedAt_fo | apply con | apply exF

theorem initialVotes_fo (B f F p a : Nat) :
    Uniform (fun V s => initialVotes V (s B) (s f) (s F) (s p) (s a)) := by
  unfold initialVotes
  repeat first | apply answersAt_fo | apply SyntaxAll.entryF | apply memF | apply allF | apply toF

theorem tracks_back (o : V.Ordinal i) (k : early V p i)
    (h : ∀ x v z, V.atPair p x v → V.atPair f x z → initialVotes V B f F p x →
      answersAt V F B x z v) : tracks V B f F p := by
  have t := first_gap o (push B (push f (push F (V.env p))))
    (fun s => initialVotes V (s 1) (s 2) (s 3) (s 4) (s 0))
    ⟨_,(initialVotes_fo 1 2 3 4 0).choose_spec V⟩
    (fun _ _ r x v z m n l => h x v z m n (r _ l))
  exact fun x v z m n => t i ((V.mem_succ _ _).mpr (.inr rfl)) x v z m n (k _ ⟨v,m⟩)

theorem initialVotes_iff (r : Bank13B2.Prefix V p a q) :
    initialVotes V B f F p a ↔ tracks V B f F q := by
  refine ⟨?_,fun h x v z m n l => h x v z ((restrict_pair r _ _).mpr ⟨m,l⟩) n⟩
  intro h x v z m n
  obtain ⟨b,c⟩ := (restrict_pair r _ _).mp m
  exact h x v z b n c

theorem prefix_image (e : Inclusion V E) (c : Bank13B2.Prefix V p i q) :
    Bank13B2.Prefix E (e.j p) (e.j i) (e.j q) := by
  intro t
  constructor
  · intro k
    obtain ⟨y,m,rfl⟩ := (e.members _ _).mp k
    obtain ⟨z,x,v,rfl,l⟩ := (c _).mp m
    exact ⟨(e.mem _ _).mpr z,_,_,e.ordered _ _,(e.mem _ _).mpr l⟩
  rintro ⟨k,x,v,rfl,l⟩
  obtain ⟨x₀,v₀,m,rfl,rfl⟩ := old_entries e k
  exact (e.graph _ _ _).mpr ((restrict_pair c _ _).mpr ⟨m,(e.mem _ _).mp l⟩)

end IU13B2.Dyadic.InternalTree.Loom
