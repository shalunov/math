import RelayRowGrab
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

theorem RowBoard.project [Countable V.obj] (b : RowBoard V Y L A₁ G)
    (s : V.sub A A₁) (z : V.mem A A₁) (n : V.mem N A₁)
    (v : boundedRows V A Y N) (i : p ∈ G)
    (h : ∀ I, Generic (internalOrder b.order) I → p ∈ I →
      LocalFilter V P L A (projectedHit V N I)) :
    LocalFilter V P L A (projectedHit V N G) := by
  have old (x) (j : x ∈ projectedHit V N G) := (v.pair j.choose_spec.2).1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x m
    obtain ⟨_,l,d⟩ := b.holds i m
    obtain ⟨_,g,w⟩ := generate (internalOrder b.order) (b.localG.inside _ l).2
    exact (h _ g (d _ g w).1).inside _ (d _ g w).2
  · obtain ⟨_,_,t⟩ := b.grab z n i (by
      intro I g u
      obtain ⟨_,q⟩ := (h _ g u).inhabited
      exact ⟨_,((h _ g u).inside _ q).1,q⟩)
    exact ⟨_,t⟩
  · intro x m y a u d
    obtain ⟨_,l,r⟩ := b.holds i m
    exact b.grab_one (s _ a) n l (fun _ g t =>
      (h _ g (r _ g t).1).weak _ (r _ g t).2 _ a u d)
  · intro x m y t
    obtain ⟨_,a,d⟩ := b.common _ _ _ z (s _ (old _ m)) (s _ (old _ t))
    obtain ⟨_,l,r⟩ := b.holds i m
    obtain ⟨_,k,o⟩ := b.holds l t
    obtain ⟨q,w,e⟩ := b.grab a n k (by
      intro I g u
      obtain ⟨v₀,v₁⟩ := o _ g u
      obtain ⟨p₀,x₀⟩ := r _ g v₀
      obtain ⟨_,j,b,c⟩ := (h _ g p₀).directed _ x₀ _ v₁
      exact ⟨_,(d _).mpr ⟨((h _ g p₀).inside _ j).1,b,c⟩,j⟩)
    exact ⟨_,e,((d _).mp w).2⟩
  intro D m d
  obtain ⟨_,w,e⟩ := b.grab (s _ m) n i (by
    intro I g u
    obtain ⟨_,x,_,v⟩ := (h _ g u).meets _ m d
    exact ⟨_,v,x⟩)
  exact ⟨_,e,old _ e,w⟩

end IU13B2.Dyadic.InternalTree.Loom
