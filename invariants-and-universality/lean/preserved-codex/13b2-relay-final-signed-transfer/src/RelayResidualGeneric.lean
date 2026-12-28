import RelayResidualDecide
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

def imageFilter (e : Inclusion V E) (G : Set V.obj) : Set E.obj :=
  { y | ∃ p ∈ G, e.j p = y }

theorem image_entry (e : Inclusion V E) (G : Set V.obj) (p : V.obj) :
    e.j p ∈ imageFilter e G ↔ p ∈ G := by
  constructor
  · rintro ⟨q,m,t⟩
    exact e.inj _ _ t ▸ m
  exact fun h => ⟨p,h,rfl⟩

theorem residual_generic (it : Iteration V P L T D₀) (j : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (M : Presentation (internalOrder (cut_order it.orderOn c)))
    (g : Generic (internalOrder it.orderOn) G)
    (h : Generic (internalOrder (cut_order it.orderOn c)) (segment V G Q))
    {X : (extension M h).obj} (w : Residual V P a (segment V G Q) (checkInclusion M h) X) :
    Generic (internalOrder (w.orderOn it.orderOn)) (imageFilter (checkInclusion M h) G) := by
  let e := checkInclusion M h
  obtain ⟨p,b⟩ := g.nonempty
  apply (meeting_iff _).mpr
  refine ⟨?_,⟨_,(image_entry e G p).mpr b⟩,?_,?_,?_⟩
  · rintro _ ⟨z,i,rfl⟩
    obtain ⟨q,u⟩ := prefix_exists V z a
    exact (w.old _).mpr ⟨g.valid _ i,q,at_prefix it ((meeting_iff _).mp g) j c i u,u⟩
  · rintro _ y ⟨z,i,rfl⟩ b d
    obtain ⟨v,t,rfl⟩ := (w y).mp b
    exact (image_entry e G v).mpr (g.weaker _ i _ ⟨g.valid _ i,t.1,(e.graph _ _ _).mp d⟩)
  · rintro _ _ ⟨x,i,rfl⟩ ⟨y,u,rfl⟩
    obtain ⟨r,v,r₁,r₂⟩ := g.directed _ i _ u
    exact ⟨e.j r,(image_entry e G _).mpr v,(e.graph _ _ _).mpr r₁.2.2,(e.graph _ _ _).mpr r₂.2.2⟩
  intro D d
  obtain ⟨x,i,k⟩ := residual_meet it j c M g h w d
  exact ⟨_,k,(image_entry e G _).mpr i⟩

theorem residual_global (it : Iteration V P L T D₀) (j : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (g : Generic (internalOrder (cut_order it.orderOn c)) G)
    {X : E.obj} (w : Residual V P a G e X) {Z : Set E.obj}
    (h : Generic (internalOrder (w.orderOn it.orderOn)) Z)
    {D : V.obj} (d : DenseOn V P L D) : ∃ p, V.mem p D ∧ e.j p ∈ Z := by
  obtain ⟨B,b⟩ := E.cut X (E.env (e.j D)) (fun s => E.mem (s 0) (s 1)) (by int16410)
  change ∀ y, E.mem y B ↔ E.mem y X ∧ E.mem y (e.j D) at b
  have k : DenseOn E X (e.j L) B := by
    refine ⟨fun _ i => ((b _).mp i).1,?_⟩
    intro y i
    obtain ⟨p,m,rfl⟩ := (w _).mp i
    obtain ⟨q,l,t,n⟩ := dense_fibre it j c ((meeting_iff _).mp g) d m
    exact ⟨e.j q,(b _).mpr ⟨(w.old q).mpr l,(e.mem _ _).mpr n⟩,(e.graph _ _ _).mpr t⟩
  obtain ⟨y,m,l⟩ := ((meeting_iff _).mp h).meets B k
  obtain ⟨p,i,rfl⟩ := (e.members _ _).mp ((b _).mp m).2
  exact ⟨p,i,l⟩

end IU13B2.Dyadic.InternalTree.Loom
