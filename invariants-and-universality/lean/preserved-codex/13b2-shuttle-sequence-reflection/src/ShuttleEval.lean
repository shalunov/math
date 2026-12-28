import ShuttleLive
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem eval_down (c : Collapse V H A U f forms) (h : V.isTrans H)
    (a : ownApp ∈ forms) (b : ownLive ∈ forms) (s : V.mem F A)
    (w : V.mem g A) (i : V.mem X A) (j : V.mem Y A)
    (k : Read.Evaluation V X F Y g) :
    Read.Evaluation V (V.app f X) (V.app f F) (V.app f Y) (V.app f g) ∧
    ∀ x, V.mem x A → V.mem x X → V.mem (interpret V F x) A ∧
      interpret V (V.app f F) (V.app f x) = V.app f (interpret V F x) := by
  obtain ⟨m,eq⟩ := map_down c h a k.map w i j
  have down : Read.Evaluation V (V.app f X) (V.app f F) (V.app f Y) (V.app f g) := by
    refine ⟨own_trans c i k.trans,m,?_⟩
    intro y l z
    obtain ⟨x,u,d,rfl⟩ := (c.graph.image i).mp l
    rw [eq _ u d]
    have e := app_down c h a k.map w u d
    constructor
    · intro r
      obtain ⟨v,n,q,rfl⟩ := (c.graph.image e).mp r
      obtain ⟨t,o,rfl⟩ := (k.rule _ d _).mp q
      obtain ⟨p,v',p'⟩ := live_down c h b s u w n ⟨_,o,(k.map.2 _ (Read.stays k.trans d o)).2⟩
      exact ⟨p,v',map_at m p'⟩
    rintro ⟨y,⟨p,n,r⟩,rfl⟩
    obtain ⟨y',p',v,l,t,rfl,rfl⟩ := unpack_packet c u r
    have o : Read.Live V F x y' := ⟨_,(c.reflects l s).mp n,t⟩
    have y₀ := Read.stays k.trans d o
    rw [eq _ v y₀]
    exact (c.reflects (app_down c h a k.map w v y₀) e).mpr ((k.rule _ d _).mpr ⟨_,o,rfl⟩)
  refine ⟨down,?_⟩
  intro x u d
  unfold interpret
  rw [←(interprets _ _ _).choose_spec _ _ _ k d,
    ←(interprets _ _ _).choose_spec _ _ _ down ((c.reflects u i).mpr d)]
  exact ⟨app_down c h a k.map w u d,eq _ u d⟩

end IU13B2.Dyadic.InternalTree.Loom
