import RelayLevelOld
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

theorem old_mov [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (h : finalOrLess V i) (c : Cut V P i R) (d : Cut V P a Q)
    (l : V.mem a V.omegaTwo) (r : V.sub a i)
    (b : Generic (internalOrder (cut_order sys.iter.orderOn d)) I) {X : E.obj}
    (w : Residual V R a I e X)
    {B : E.obj} (k : ∀ z, V.mem z i → ¬support E B (e.j z) → V.mem z a)
    (n : ∀ z, V.mem z V.omegaTwo → support E B (e.j z) → V.sub a z) :
    MovingSide (mountedSite (w.orderOn (cut_order sys.iter.orderOn c))) (e.j T) (e.j D₀) B (e.j i) := by
  let M := mountedSite (w.orderOn (cut_order sys.iter.orderOn c))
  refine ⟨?_,ordinal_up e h.ord,?_,?_,?_,site_edges _ (residual_edges sys.iter c w n)⟩
  · obtain ⟨p,m⟩ := b.nonempty
    have j := b.valid p m
    have q := (d p).mp j
    exact ⟨e.j p,(w.old p).mpr ⟨((cut_under c d r p).mp j).1,p,m,earlier_prefix sys.iter q.1 q.2⟩⟩
  · intro p m
    obtain ⟨y,v,rfl⟩ := (w p).mp m
    exact (early_image e).mpr (((c y).mp v.1).2)
  · intro Z t
    exact old_sound sys h c d l r b w t (checkInclusion M t) (F := filterObj M t) (filter_mem M t)
  intro Z t p m
  obtain ⟨G,_,rfl,rfl⟩ := old_get sys h c d l r b w t
  exact old_inactive c e (checkInclusion M t) w
    (old_sound sys h c d l r b w t (checkInclusion M t) (F := filterObj M t) (filter_mem M t)) k m

end IU13B2.Dyadic.InternalTree.Loom
