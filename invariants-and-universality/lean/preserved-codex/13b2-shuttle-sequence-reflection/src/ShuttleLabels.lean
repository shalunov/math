import ShuttleChild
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

def localLabels (V : ZFCModel.{0}) (P T : V.obj) :=
  (∀ i, V.mem i V.omega → ∃ u, V.atPair T i u) ∧
  ∀ i u, V.mem i V.omega → V.atPair T i u →
    (∀ j p, V.mem j i → V.mem p P → ∃ v, V.atPair T j v ∧ V.atPair u v p) ∧
    ∀ v p, V.atPair u v p → ∃ j, V.mem j i ∧ V.atPair T j v

theorem labels_down (c : Collapse V H A U f forms) (h : V.isTrans H)
    (a : ownChild ∈ forms) (t : V.mem T A) (d : V.mem u A)
    (m : V.mem P A) (k : Labels V P T) (b : V.atPair T V.omega u)
    (n : V.mem p A) (s : V.mem p P) : localLabels V (V.app f P) (V.app f T) := by
  constructor
  · intro i j
    obtain ⟨v,w,o⟩ := (k _ _ b).1 _ j
    obtain ⟨x,e,_⟩ := child_down c h a t (c.hull.digits _ j) d n ⟨v,w,o _ s⟩
    exact ⟨_,c.digit j ▸ e⟩
  intro i x j z
  obtain ⟨y,w,y₀,w₀,r,b',rfl⟩ := unpack_packet c t z
  obtain rfl := c.injective _ _ y₀ (c.hull.digits _ j) (b'.trans (c.digit j).symm)
  constructor
  · intro y q l o
    obtain ⟨p',p₀,p₁,rfl⟩ := (c.graph.image m).mp o
    obtain ⟨v,v₀,v₁⟩ := (k _ _ r).1 _ l
    have y₁ := V.omega_ord.1 _ j _ l
    obtain ⟨x',x₀,x₁⟩ := child_down c h a t (c.hull.digits _ y₁) w₀ p₀ ⟨v,v₀,v₁ _ p₁⟩
    exact ⟨_,c.digit y₁ ▸ x₀,x₁⟩
  intro v q l
  obtain ⟨b,c',b₀,_,l₀,rfl,_⟩ := unpack_packet c w₀ l
  obtain ⟨j',j₀,j₁⟩ := (k _ _ r).2 _ _ l₀
  have j₂ := V.omega_ord.1 _ j _ j₀
  have q := (c.graph_entry t (c.hull.digits _ j₂) b₀).mpr j₁
  exact ⟨_,j₀,c.digit j₂ ▸ q⟩

end IU13B2.Dyadic.InternalTree.Loom
