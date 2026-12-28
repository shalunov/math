import RelayStockGuard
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


def onPairs (V : ZFCModel.{0}) (C R L : V.obj) :=
  ∀ p, V.mem p C → ∀ q, V.mem q C → (V.atPair R p q ↔ V.atPair L p q)

theorem onPairs.image (h : onPairs V C₀ R L) (e : Inclusion V E) :
    onPairs E (e.j C₀) (e.j R) (e.j L) := by
  intro x b y t
  obtain ⟨_,i,rfl⟩ := (e.members _ _).mp b
  obtain ⟨_,j,rfl⟩ := (e.members _ _).mp t
  rw [e.graph,e.graph,h _ i _ j]

theorem onPairs.light (h : onPairs V C₀ R L) (b : V.mem p C₀) :
    shines V A C₀ R Z i n p I ↔ shines V A C₀ L Z i n p I :=
  exists_congr fun _ => and_congr_right fun x => and_congr (h _ b _ x) Iff.rfl

theorem onPairs.swap (h : onPairs V C₀ R L) (b : V.mem p C₀) (c : V.mem q C₀) :
    Bank13B2.common V C₀ R p q ↔ Bank13B2.common V C₀ L p q :=
  exists_congr fun _ => and_congr_right fun x => and_congr (h _ x _ b) (h _ x _ c)

theorem onPairs.read (h : onPairs V C₀ R L)
    (d : readBench V U V.omega V.empty i A C₀ L Z k F H) :
    readBench V U V.omega V.empty i A C₀ R Z k F H := by
  obtain ⟨B,b,g,l,z,q,m,a⟩ := d
  refine ⟨B,b,g,l,z,?_,?_,a⟩
  · intro p p₀ v u y j w r
    obtain ⟨x,f,e⟩ := q p p₀ v u y j w r
    refine ⟨x,fun _ n => (f _ n).trans (h.light p₀).symm,?_⟩
    intro q' v₀ a i b j c d t
    exact (h.swap p₀ v₀).mpr (e q' v₀ a i b j c d t)
  intro D n v
  apply m _ n
  refine ⟨v.1,?_⟩
  intro p p₀
  obtain ⟨y,i,j⟩ := v.2 _ p₀
  exact ⟨y,i,(h _ (v.1 _ i) _ p₀).mp j⟩

end IU13B2.Dyadic.InternalTree.Loom
