import RelayResidualGeneric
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

theorem residual_recover (it : Iteration V P L T D₀) (j : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (g : Generic (internalOrder (cut_order it.orderOn c)) G)
    {X : E.obj} (w : Residual V P a G e X) {Z : Set E.obj}
    (h : Generic (internalOrder (w.orderOn it.orderOn)) Z) :
    ∃ I, Generic (internalOrder it.orderOn) I ∧ segment V I Q = G ∧ imageFilter e I = Z := by
  let I := {p | e.j p ∈ Z}
  have inside (p) (x : p ∈ I) : InFibre V P a G p := (w.old _).mp (h.valid _ x)
  have lift (y) (u : y ∈ Z) : ∃ p ∈ I, e.j p = y := by
    obtain ⟨p,_,rfl⟩ := (w _).mp (h.valid _ u)
    exact ⟨p,u,rfl⟩
  have t : Meets V P L I := by
    refine ⟨fun _ x => (inside _ x).1,?_,?_,?_,fun _ d => residual_global it j c g w h d⟩
    · obtain ⟨y,u⟩ := h.nonempty
      obtain ⟨p,b,_⟩ := lift y u
      exact ⟨p,b⟩
    · intro p q u i b
      obtain ⟨m,r,r₀,v⟩ := inside p u
      obtain ⟨s,k⟩ := prefix_exists V q a
      obtain ⟨s₀,l,_⟩ := it.projections.restrict _ j _ _ i k
      have y := (it.projections.restrict _ j _ _ m v).2.2.1 _ s₀ (prefix_early k)
        (it.transitive _ _ _ m i s₀ b l)
      have z := g.weaker r r₀ _ ⟨g.valid _ r₀,(c _).mpr ⟨s₀,prefix_early k⟩,y⟩
      exact h.weaker _ u _ ⟨h.valid _ u,(w.old _).mpr ⟨i,s,z,k⟩,(e.graph _ _ _).mpr b⟩
    intro p q u v
    obtain ⟨y,y₀,b,d⟩ := h.directed _ u _ v
    obtain ⟨r,t,rfl⟩ := lift _ y₀
    exact ⟨r,t,(e.graph _ _ _).mp b.2.2,(e.graph _ _ _).mp d.2.2⟩
  refine ⟨I,(meeting_iff _).mpr t,maximal_filter (cut_order it.orderOn c)
    (Bank13B2.project it.projections j c t) ((meeting_iff _).mp g) ?_,?_⟩
  · rintro x ⟨l,m⟩
    obtain ⟨p₀,y,b,u⟩ := inside x l
    exact equal_prefix u (earlier_prefix it p₀ ((c _).mp m).2) ▸ b
  ext y
  constructor
  · rintro ⟨p,i,rfl⟩
    exact i
  exact lift y

end IU13B2.Dyadic.InternalTree.Loom
