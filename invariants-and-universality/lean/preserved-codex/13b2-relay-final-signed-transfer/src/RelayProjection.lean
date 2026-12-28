import RelayPull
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

theorem candidate_segment (it : Iteration V P L T D₀)
    (w : Rise.Ready V P L A) (i : V.mem a V.omegaTwo) (j : V.mem a A)
    (c : Cut V P a Q) (h : LocalFilter V P L A G) : LocalFilter V Q L A (segment V G Q) := by
  have restrict {p} (m : p ∈ G) : ∃ y, y ∈ segment V G Q ∧
      ∀ z, V.mem z Q → V.atPair L p z → V.atPair L y z := by
    obtain ⟨x,e⟩ := prefix_exists V p a
    obtain ⟨k,v,b,_⟩ := it.projections.restrict _ i _ _ (h.inside _ m).2 e
    have x₀ := w.2.2.2.2.2.1 _ _ _ (h.inside _ m).1 j e
    exact ⟨_,⟨h.weak _ m _ x₀ k v,(c _).mpr ⟨k,prefix_early e⟩⟩,
      fun z d => b _ ((c _).mp d).1 ((c _).mp d).2⟩
  obtain ⟨p,r⟩ := h.inhabited
  obtain ⟨_,m,_⟩ := restrict r
  refine ⟨fun _ l => ⟨(h.inside _ l.1).1,l.2⟩,⟨_,m⟩,
    fun _ l _ a k b => ⟨h.weak _ l.1 _ a ((c _).mp k).1 b,k⟩,?_,?_⟩
  · intro p u q v
    obtain ⟨_,k,d,t⟩ := h.directed _ u.1 _ v.1
    obtain ⟨_,x,b⟩ := restrict k
    exact ⟨_,x,b _ u.2 d,b _ v.2 t⟩
  intro D d l
  obtain ⟨B,b,k,z⟩ := w.2.2.2.2.2.2.2.1 _ d (fun _ n => ((c _).mp (l.1 _ n)).1)
  obtain ⟨_,v,x,m⟩ := h.meets B b (full_demand it i c k l)
  obtain ⟨_,u,n,y⟩ := z _ m x
  exact ⟨_,⟨h.weak _ v _ n ((c _).mp (l.1 _ u)).1 y,l.1 _ u⟩,n,u⟩

theorem projected_own (d : Collapse V H A U f forms) (i : V.mem Q A)
    (G : Set V.obj) : ownFilter V A f (segment V G Q) =
    segment V (ownFilter V A f G) (V.app f Q) := by
  ext x
  constructor
  · rintro ⟨p,k,⟨m,n⟩,rfl⟩
    exact ⟨⟨_,k,m,rfl⟩,(d.reflects k i).mpr n⟩
  rintro ⟨⟨_,k,m,rfl⟩,n⟩
  exact ⟨_,k,⟨m,(d.reflects k i).mp n⟩,rfl⟩

theorem visible_segment (v : Visible e G₀ G) (Q : V.obj) :
    ∃ B, Visible e B (segment V G Q) := by
  obtain ⟨B,b⟩ := E.cut G₀ (E.env (e.j Q)) (fun s => E.mem (s 0) (s 1)) (by int16410)
  refine ⟨_,fun x => (b _).trans ?_⟩
  constructor
  · rintro ⟨m,n⟩
    obtain ⟨y,t,rfl⟩ := (v _).mp m
    exact ⟨_,⟨t,(e.mem _ _).mp n⟩,rfl⟩
  rintro ⟨_,⟨m,n⟩,rfl⟩
  exact ⟨(v _).mpr ⟨_,m,rfl⟩,(e.mem _ _).mpr n⟩

end IU13B2.Dyadic.InternalTree.Loom
