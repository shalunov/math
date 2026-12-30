import B2AxisSizeActual
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


def uncountableHeight (V : ZFCModel.{0}) (κ : V.obj) :=
  V.Card κ ∧ V.mem V.omega κ

namespace uncountableHeight

variable (h : uncountableHeight V κ) (v₁ : levels V κ H)

theorem row (h : uncountableHeight V κ) (v₁ : levels V κ H) : rowLimit V κ H :=
  rowLimit.card h.1 v₁ h.2

include h v₁ in
theorem inside (o : V.Ordinal α) (m : V.mem α (V.app H κ)) : V.mem α κ :=
  ordinal_in_actual_rank h.1.1 v₁ (at_top _ _) o m

include h v₁ in
theorem omega : V.mem V.omega (V.app H κ) :=
  v₁.ordinals h.1.1 (at_top _ _) _ h.2

end uncountableHeight

theorem stageRegular.rankAtCard (h : uncountableHeight V κ) (v : levels V κ H)
    (m : V.mem β (V.app H κ)) (o : V.Ordinal β)
    (w : stageRegular V (V.app H κ) β) : V.Cofinality β β := by
  have tr := v.trans h.1.1 (at_top _ _)
  refine ⟨⟨o,?_⟩,?_,?_⟩
  · rintro a b ⟨g,k,_,d⟩
    apply w _ b _ ((h.row v).function (tr _ m _ b) m k) k
    intro x e
    obtain ⟨i,l,rfl⟩ := d _ e
    exact ⟨_,l,_,(k.2 _ l).2,.inl rfl⟩
  · obtain ⟨R,r⟩ := V.relate β β (V.env β) (fun s => s 0 = s 1) (by int16410)
    obtain ⟨g,k,u⟩ := select r (fun _ e => ⟨_,e,rfl⟩)
    exact ⟨_,k,fun x e => ⟨x,e,.inl (u _ e)⟩⟩
  rintro a b ⟨g,k,d⟩
  apply w _ b _ ((h.row v).function (tr _ m _ b) m k) k
  intro x e
  obtain ⟨i,l,t⟩ := d _ e
  exact ⟨_,l,_,(k.2 _ l).2,t⟩

theorem stageRegular.baseAtCard (h : uncountableHeight V κ) (v : levels V κ H)
    (m : V.mem β (V.app H κ)) (o : V.Ordinal β) (e : V.mem V.omega β)
    (w : stageRegular V (V.app H κ) β) (l : stageLevel V (V.app H κ) β A) : chartBase V A := by
  have b := h.inside v o m
  obtain ⟨L,s'⟩ := v.restrict h.1.1 b
  rw [(h.row v).identify b l,v.agree s' h.1.1 (below_top b) (at_top _ _)]
  exact chartBase.regular e (stageRegular.rankAtCard h v m o w) s'

theorem widthGuard.upAtCard (h : uncountableHeight V κ) (v : levels V κ H) (o : V.Ordinal ℓ)
    (m : V.mem ℓ (V.app H κ)) (r : widthGuard V (V.app H κ) V.omega ℓ) :
    Inaccessible V ℓ := by
  have t := v.trans h.1.1 (at_top _ _) _ m
  have reg : ∀ a, V.mem a ℓ → ∀ f, V.Map f a ℓ →
      ¬(∀ x, V.mem x ℓ → ∃ y, V.mem y a ∧ (x = V.app f y ∨ V.mem x (V.app f y))) := by
    intro a b f g u
    apply (r.2 _ b).1 _ ((h.row v).function (t _ b) m g) g
    intro x z
    obtain ⟨y,w,l⟩ := u _ z
    exact ⟨_,w,_,(g.2 _ w).1,(g.2 _ w).2,l⟩
  have card : V.Card ℓ := by
    refine ⟨o,?_⟩
    rintro a b ⟨f,g,_,d⟩
    apply reg _ b _ g
    intro x z
    obtain ⟨y,w,k⟩ := d _ z
    exact ⟨_,w,.inl k.symm⟩
  refine ⟨card,r.1,⟨card,?_,?_⟩,?_⟩
  · obtain ⟨R,z⟩ := V.relate ℓ ℓ (V.env ℓ) (fun s => s 0 = s 1) (by sets16410)
    change V.Rel ℓ ℓ R (fun x y => x = y) at z
    obtain ⟨f,g,d⟩ := select z (fun x b => ⟨_,b,rfl⟩)
    exact ⟨_,g,fun x b => ⟨_,b,.inl (d _ b)⟩⟩
  · rintro a b ⟨f,g,d⟩
    exact reg _ b _ g d
  intro a b
  obtain ⟨d,z,f,g,u,w⟩ := V.laws.choice (V.power a)
  rcases V.ord_compare z o with l|l
  · have atMost : V.AtMost ℓ (V.power a) := ZFCModel.trans (sub_bound l) (fixedBoundOnto g w)
    obtain ⟨p,mp,ip⟩ := atMost
    have y := (h.row v).power (t _ b)
    apply False.elim
    apply (r.2 _ b).2 _ y (fun _ k => (V.laws.power_spec _ _).mp k) _
      ((h.row v).function m y mp) mp
    exact ⟨fun _ k => ⟨_,mp.2 _ k⟩,fun _ k _ n _ _ a d => ip _ _ k n
      ((map_at mp a).trans (map_at mp d).symm)⟩
  exact ⟨_,l,_,g,u⟩

end IU13B2.Dyadic.InternalTree.Loom
