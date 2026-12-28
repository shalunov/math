import RelayGameCompare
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

theorem fourMatrix.comparison {R : V.obj → V.obj → Prop} (d : Grid V π)
    (p : fourMatrix V R) (q : fourMatrix V (fun x y => ¬R x y)) :
    fourMatrix V (fun x y => relationWF V V.omega π x ↔ R x y) := by
  obtain ⟨f,g,k⟩ := splitChart.obtain_maps d
  obtain ⟨P,r,a⟩ := p
  obtain ⟨Q,s,b⟩ := q
  refine ⟨fun x y u v => compares V π P Q x y (V.app f u) (V.app g u) (V.app f v) (V.app g v),
    ?_,fun x y m n => compare_quantifiers d k P Q x y (a _ _ m n) (b _ _ m n)⟩
  intro x y u v m n l o
  obtain ⟨α,i,t⟩ := compose l k.1
  obtain ⟨β,j,w⟩ := compose l k.2.1
  obtain ⟨γ,c,z⟩ := compose o k.1
  obtain ⟨δ,e,h⟩ := compose o k.2.1
  apply (union_event ((sink_event d m c).both (r _ _ _ _ m n i e))
    ((sink_event d m i).neg.both (s _ _ _ _ m n j e))).agree
  intro a b
  rw [z _ b,t _ b,h _ b,w _ b]
  rfl

theorem fourMatrix.secondPair {P : V.obj → V.obj → Prop} (p : fourMatrix V P)
    (a : BorelMap V f) (b : BorelMap V g) :
    fourMatrix V (fun _ y => P (V.app f y) (V.app g y)) := by
  obtain ⟨Q,r,s⟩ := p
  refine ⟨fun _ y => Q (V.app f y) (V.app g y),?_,
    fun _ _ _ m => s _ _ (a.1.2 _ m).1 (b.1.2 _ m).1⟩
  intro _ y u v _ m h k
  obtain ⟨_,i,t⟩ := compose m a
  obtain ⟨_,j,w⟩ := compose m b
  apply (r _ _ _ _ i j h k).agree
  intro x l
  rw [t _ l,w _ l]

def comparisonGame (V : ZFCModel.{0}) (π A f g : V.obj) (β : Prop) (x y : V.obj) :=
  relationWF V V.omega π x ↔ (V.atPair A (V.app f y) (V.app g y) ↔ β)

theorem comparisonGame.matrices (h : mountedSigns V A) (d : Grid V π)
    (a : BorelMap V f) (b : BorelMap V g) (β : Prop) :
    fourMatrix V (comparisonGame V π A f g β) ∧
    fourMatrix V (fun x y => ¬ comparisonGame V π A f g β x y) := by
  have step (z : Prop) : fourMatrix V (comparisonGame V π A f g z) := by
    apply fourMatrix.comparison d ((h.matrices z).secondPair a b)
    exact ((h.matrices (¬z)).secondPair a b).change (fun _ _ _ _ => by tauto)
  exact ⟨step β,(step (¬β)).change (fun _ _ _ _ => by unfold comparisonGame; tauto)⟩

end IU13B2.Dyadic.InternalTree.Loom
