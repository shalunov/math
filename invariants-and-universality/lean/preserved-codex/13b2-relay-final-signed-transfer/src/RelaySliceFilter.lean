import RelaySliceDemand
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

theorem Reindex.slice_filter (w : Reindex V P L k χ H A U f D forms)
    (it : Iteration V P L T D₀) (m : ∀ φ ∈ asks ciInter, φ ∈ forms)
    (q : Cut V P a Q) (r : Cut V P J R) (a₀ : V.mem a V.omegaTwo) (a₁ : V.mem a A)
    (j : V.mem J V.omegaTwo) (j₀ : V.mem J A) (sub : V.sub a J)
    (h : LocalFilter V R L A G) : LocalFilter V Q L A (segment V G Q) := by
  have restrict {p} (u : p ∈ G) : ∃ y, y ∈ segment V G Q ∧
      ∀ z, V.mem z Q → V.atPair L p z → V.atPair L y z := by
    obtain ⟨x,e⟩ := prefix_exists V p a
    obtain ⟨k,v,b,_⟩ := it.projections.restrict _ a₀ _ _ ((r _).mp (h.inside _ u).2).1 e
    have x₀ := w.basic.2.2.2.2.2.1 _ _ _ (h.inside _ u).1 a₁ e
    have x₁ := (q _).mpr ⟨k,prefix_early e⟩
    exact ⟨_,⟨h.weak _ u _ x₀ (cut_inside q r sub _ x₁) v,x₁⟩,
      fun z d => b _ ((q _).mp d).1 ((q _).mp d).2⟩
  obtain ⟨_,p⟩ := h.inhabited
  obtain ⟨_,u,_⟩ := restrict p
  refine ⟨fun _ l => ⟨(h.inside _ l.1).1,l.2⟩,⟨_,u⟩,
    fun _ l _ a k b => ⟨h.weak _ l.1 _ a (cut_inside q r sub _ k) b,k⟩,?_,?_⟩
  · intro p u q v
    obtain ⟨_,k,d,t⟩ := h.directed _ u.1 _ v.1
    obtain ⟨_,x,b⟩ := restrict k
    exact ⟨_,x,b _ u.2 d,b _ v.2 t⟩
  intro D d l
  obtain ⟨_,b,k,z⟩ := w.slice_demand it m q r a₀ j j₀ sub d l
  obtain ⟨_,v,x,i⟩ := h.meets _ b k
  obtain ⟨_,u,n,y⟩ := z _ i x
  exact ⟨_,⟨h.weak _ v _ n (cut_inside q r sub _ (l.1 _ u)) y,l.1 _ u⟩,n,u⟩

theorem projected_prior (h : boundedRows V A X N) (c : agrees V Q N K G) (t : ∀ x, x ∈ projectedHit V N G → V.mem x Q) :
    projectedHit V N (segment V G X) = segment V (projectedHit V K G) Q := by
  rw [h.cut]
  ext x
  exact ⟨fun m => ⟨(c _ (t _ m)).mpr m,t _ m⟩,fun m => (c _ m.2).mp m.1⟩

end IU13B2.Dyadic.InternalTree.Loom
