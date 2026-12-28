import RelayLocalVotes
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

structure Traced (e : Inclusion V E) (X f i : V.obj) (B F : E.obj) (G : Set V.obj) : Prop where
  bound : V.Ordinal i
  caps : ∀ p, V.mem p X → early V p i
  seen : Visible e F G
  sub : E.sub F (e.j X)
  law : followsTo E (e.j X) B (e.j f) F (e.j i)

theorem traced_exists (M : Presentation O) (M' : Presentation O') (b : Generic O' I)
    (o : V.Ordinal i) (h : ∀ p, V.mem p M.carrier → early V p i) (f : V.obj) :
    ∃ F, Traced (checkInclusion M' b) M.carrier f i (filterObj M' b) F (recoverAt M M' f i b) := by
  let e := checkInclusion M' b
  obtain ⟨F,u,m⟩ := ledger (ordinal_up e o) (e.j M.carrier) (filterObj M' b) (e.j f)
  refine ⟨F,o,h,?_,u,m⟩
  intro y
  constructor
  · intro l
    obtain ⟨p,k,rfl⟩ := (e.members _ _).mp (u _ l)
    exact ⟨p,⟨k,_,u,m,l⟩,rfl⟩
  rintro ⟨p,⟨k,n⟩,rfl⟩
  exact (recorded_iff (ordinal_up e o) u m ((early_image e).mpr (h _ k))).mp n

variable {B' F' : E.obj}

theorem Traced.inside (tr : Traced e X f i B' F' G) (m : p ∈ G) : V.mem p X :=
  (e.mem _ _).mp (tr.sub _ ((visible_read _ tr.seen _).mpr m))

theorem Traced.criterion (tr : Traced e X f i B' F' G) (m : V.mem p X) :
    p ∈ G ↔ tracks E B' (e.j f) F' (e.j p) :=
  (visible_read _ tr.seen _).symm.trans
    (tr.law _ ((e.mem _ _).mpr m) ((early_image e).mpr (tr.caps _ m)))

theorem Traced.answer (tr : Traced e X f i B' F' G) (m : p ∈ G)
    (r : V.atPair p a v) (k : V.atPair f a z) :
    answersAt E F' B' (e.j a) (e.j z) (e.j v) :=
  (tr.criterion (tr.inside m)).mp m _ _ _ ((e.graph _ _ _).mpr r) ((e.graph _ _ _).mpr k)

theorem Traced.enter (tr : Traced e X f i B' F' G) (m : V.mem p X)
    (h : ∀ a v z, V.atPair p a v → V.atPair f a z →
      (∀ q, V.mem q X → Bank13B2.Prefix V p a q → q ∈ G) →
      answersAt E F' B' (e.j a) (e.j z) (e.j v)) : p ∈ G := by
  apply (tr.criterion m).mpr
  refine tracks_back (ordinal_up e tr.bound) ((early_image e).mpr (tr.caps _ m)) ?_
  intro x v z k u t
  obtain ⟨a,w,b,rfl,rfl⟩ := old_entries e k
  obtain ⟨z',rfl⟩ := original_end e u
  apply h _ _ _ b ((e.graph _ _ _).mp u)
  intro q m' pr
  exact (tr.criterion m').mpr ((initialVotes_iff (prefix_image e pr)).mp t)

theorem Traced.prefix (tr : Traced e X f i B' F' G) (m : p ∈ G)
    (u : V.mem q X) (pr : Bank13B2.Prefix V p a q) : q ∈ G := by
  apply (tr.criterion u).mpr
  intro x v z j k
  exact (tr.criterion (tr.inside m)).mp m x v z ((prefix_image e pr _).mp j).1 k

end IU13B2.Dyadic.InternalTree.Loom
