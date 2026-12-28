import RelayLocalSolution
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

theorem accept_back (o : V.Ordinal i) (k : early V p i)
    (h : ∀ x v, V.atPair p x v →
      (∀ z w, V.atPair p z w → V.mem z x → answersAt V F F z z w) → answersAt V F F x x v) :
    accepts V F p := by
  obtain ⟨f,t⟩ := V.relate i i (V.env p) (fun s => s 0 = s 1) (by int16410)
  change V.Rel i i f (fun x y => x = y) at t
  have z : tracks V F f F p := by
    refine tracks_back o k ?_
    intro x v y r u n
    have m := k _ ⟨v,r⟩
    obtain ⟨a,b,c,d,e⟩ := t.1 _ u
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    obtain rfl := (t.2 _ _ c d).mp u
    exact h x v r (fun z w g l =>
      n z w z g ((t.2 _ _ (o.1 _ m _ l) (o.1 _ m _ l)).mpr rfl) l)
  intro x v r
  have m := k _ ⟨v,r⟩
  exact z x v x r ((t.2 _ _ m m).mpr rfl)

structure Actual (e : Inclusion V E) (X i : V.obj) (F : E.obj) (G : Set V.obj) : Prop where
  bound : V.Ordinal i
  caps : ∀ p, V.mem p X → early V p i
  seen : Visible e F G
  sub : ∀ p ∈ G, V.mem p X
  test : ∀ p, V.mem p X → (accepts E F (e.j p) ↔ p ∈ G)

variable {B' F' : E.obj}

theorem Actual.enter (tr : Actual e X i F' G) (m : V.mem p X)
    (h : ∀ a v, V.atPair p a v →
      (∀ q, V.mem q X → Bank13B2.Prefix V p a q → q ∈ G) →
      answersAt E F' F' (e.j a) (e.j a) (e.j v)) : p ∈ G := by
  apply (tr.test _ m).mp
  refine accept_back (ordinal_up e tr.bound) ((early_image e).mpr (tr.caps _ m)) ?_
  intro x v k t
  obtain ⟨a,w,b,rfl,rfl⟩ := old_entries e k
  apply h a w b
  intro q m' pr
  apply (tr.test _ m').mp
  intro z y u
  obtain ⟨d,r⟩ := (restrict_pair (prefix_image e pr) _ _).mp u
  exact t z y d r

theorem Actual.prefix (tr : Actual e X i F' G) (m : p ∈ G)
    (u : V.mem q X) (pr : Bank13B2.Prefix V p a q) : q ∈ G :=
  (tr.test _ u).mp fun _ _ k =>
    (tr.test p (tr.sub _ m)).mpr m _ _ ((prefix_image e pr _).mp k).1

end IU13B2.Dyadic.InternalTree.Loom
