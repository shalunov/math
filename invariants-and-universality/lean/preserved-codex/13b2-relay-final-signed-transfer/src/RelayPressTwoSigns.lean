import RelayPressLimit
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

open IU13B1.Reflection

def bothDiagrams (V : ZFCModel.{0}) (A X : V.obj) (l : List Formula)
    (π z a b : V.obj) :=
  ∀ x y, V.mem x X → V.mem y X → ∀ β : Prop,
    (V.atPair A x y ↔ β) ↔ signedAmong V X l π z a b x y β

def exactDiagrams (V : ZFCModel.{0}) (A : V.obj) (l : List Formula)
    (π z a b : V.obj) :=
  ∀ x y, V.mem x (C V) → V.mem y (C V) → ∀ β : Prop,
    (V.atPair A x y ↔ β) ↔ possibleDiagram V l π z a b x y β

theorem bothDiagrams.image (e : Inclusion V E) (d : Grid V π) {B : E.obj}
    (g : V.Rel (C V) (C V) A (fun x y => E.atPair B (e.j x) (e.j y))) :
    bothDiagrams E B (e.j (C V)) l (e.j π) (e.j z) (e.j a) (e.j b) ↔
      exactDiagrams V A l π z a b := by
  constructor
  · intro i x y u v β
    rw [g.2 _ _ u v]
    exact (i _ _ ((e.mem _ _).mpr u) ((e.mem _ _).mpr v) β).trans (signedAmong.exact e d _ _ _ _ _ _ _)
  intro i x y u v β
  obtain ⟨x,u',rfl⟩ := (e.members _ _).mp u
  obtain ⟨y,v',rfl⟩ := (e.members _ _).mp v
  have eq : V.atPair A x y ↔ E.atPair B (e.j x) (e.j y) := g.2 _ _ u' v'
  rw [←eq,signedAmong.exact e d]
  exact i _ _ u' v' β

variable {sys : System V P L T D₀ φ ψ}
    {M₁ : Presentation (internalOrder sys.iter.orderOn)} {g₁ : Generic (internalOrder sys.iter.orderOn) G}
    {D₁ : (extension M₁ g₁).obj}

theorem ActualRows.conclude (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V)
    {π z a b A X : (extension M₁ g₁).obj}
    (u : Bank13B2.unbounded (extension M₁ g₁) X)
    (v : (extension M₁ g₁).sub X (extension M₁ g₁).omegaTwo)
    (r : ∀ i, (extension M₁ g₁).mem i X →
      bothDiagrams (extension M₁ g₁) A ((extension M₁ g₁).app D₁ i) l π z a b) :
    exactDiagrams (extension M₁ g₁) A l π z a b := by
  intro x y p q β
  refine Iff.trans ?_ (t.limit hc u v p q).symm
  constructor
  · intro h i w
    obtain ⟨j,k,d,m,n⟩ := ((t.soon hc p).join (t.soon hc q)).often u v _ w
    exact ⟨_,k,d,m,n,(r _ k _ _ m n β).mp h⟩
  intro h
  obtain ⟨_,k,_,m,n,a⟩ := h _ (extension M₁ g₁).laws.omegaTwo_spec.2.1
  exact (r _ k _ _ m n β).mpr a

end IU13B2.Dyadic.InternalTree.Loom
