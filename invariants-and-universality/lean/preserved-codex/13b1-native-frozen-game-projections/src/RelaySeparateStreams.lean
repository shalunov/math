import RelaySeparateLimit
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

theorem locked_fall (d : Grid V π) (a : nestedRows V (C V) g) (l : locks V t g)
    (m : V.mem t (C V)) (b₀ : V.Map b V.omega V.omega) (p : ContinuousBits V f)
    (s : ∀ n, V.mem n V.omega → ∀ x, V.mem x (V.app g (V.succ n)) →
      ∃ y, V.atPair f x y ∧ Bit V π y (V.app b n) (V.app b (V.succ n))) :
    ¬relationWF V V.omega π (V.app f t) := by
  intro h
  apply h.no_stream b₀
  intro n v
  have r := V.laws.infinity.1.2 _ v
  obtain ⟨j,u,w⟩ := d.total (b₀.2 _ v).1 (b₀.2 _ r).1
  obtain ⟨k,k₀,q⟩ := p.2 j u
  have both : ∃ x, V.mem x (V.app g k) ∧ V.mem x (V.app g (V.succ n)) :=
    a.meet ⟨_,k₀,fun _ z => z⟩ ⟨_,r,fun _ z => z⟩
  obtain ⟨x,z,y⟩ := both
  have r₀ := (V.laws.power_spec _ _).mp (a.maps.2 _ k₀).1 _ z
  obtain ⟨_,e,i,v₁,w₁⟩ := s _ v _ y
  have eq : j = i := (map_at d.choose_spec.2.1 (address_iff.mp w)).symm.trans
    (map_at d.choose_spec.2.1 (address_iff.mp w₁))
  refine ⟨_,(q _ _ m r₀ (a.matches l k₀ z)).mpr ?_,w⟩
  rwa [eq,map_at p.1 e]

theorem linked.conflict (h : linked V V.omega π S f g p q) (s : SigmaC V S)
    (a : V.Product V.omega (V.power (C V)) A) (m : V.mem p A) (l : V.mem q A)
    (d : Grid V π) (u : ContinuousBits V f) (v : ContinuousBits V g) :
    ∃ t, V.mem t (C V) ∧ ¬relationWF V V.omega π (V.app f t) ∧
      ¬relationWF V V.omega π (V.app g t) := by
  obtain ⟨b,c,b₀,c₀,w⟩ := h.run s a m l
  obtain ⟨i,F,i₀,x,k⟩ := unpair_rows a b₀
  obtain ⟨j,H,j₀,y,z⟩ := unpair_rows a c₀
  have t (n) (r : V.mem n V.omega) := (w _ r).1.read (k _ r) (z _ r)
  have e (n) (r : V.mem n V.omega) :=
    (w _ r).2.1.read (k _ r) (k _ (V.laws.infinity.1.2 _ r))
  have e' (n) (r : V.mem n V.omega) :=
    (w _ r).2.2.read (z _ r) (z _ (V.laws.infinity.1.2 _ r))
  have left : nestedRows V (C V) F := ⟨x,fun _ r => (t _ r).nonempty s,fun _ r => (e _ r).1⟩
  have right : nestedRows V (C V) H :=
    ⟨y,fun _ r => ((t _ r).swap s ((V.laws.power_spec _ _).mp (x.2 _ r).1)).nonempty s,
      fun _ r => (e' _ r).1⟩
  obtain ⟨t₀,m₀,p₀⟩ := left.locks fun _ r => (e _ r).2.2
  obtain ⟨t₁,m₁,p₁⟩ := right.locks fun _ r => (e' _ r).2.2
  obtain rfl := locked_same s left right m₀ m₁ p₀ p₁ t
  exact ⟨_,m₀,locked_fall d left p₀ m₀ i₀ u (fun _ r => (e _ r).2.1),
    locked_fall d right p₁ m₀ j₀ v (fun _ r => (e' _ r).2.1)⟩

end IU13B2.Dyadic.InternalTree.Loom
