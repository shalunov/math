import B2TransferRowSubset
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


structure ownedQuotient (V : ZFCModel.{0}) (Z X j δ H A η k w T L p : V.obj)
    (S : returnData V) : Prop where
  path : upperPath V Z X j δ H
  lists : chartLists V Z
  low : V.mem η δ
  domain : V.mem A X
  level : stageLevel V X η A
  guard : widthGuard V X V.omega η
  bridge : ownedBridge V X A k w S
  reps : subtreeRoster V X S.I S.K S.E L
  target : V.isTrans T
  map : V.Map p L T
  onto : V.Onto p L T
  mem : subtreeMembership V S.F p

variable {S₀ : returnData V} {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


theorem ownedBridge.fullRows (a : ownedBridge V X A k w S₀)
    (p : upperPath V Z X j δ H) (c : chartLists V Z)
    (ed : V.mem η δ) (x : widthGuard V X V.omega η)
    (u : V.mem A X) (v : stageLevel V X η A) (l : V.mem w X) :
    ∃ T L q, ownedQuotient V Z X j δ H A η k w T L q S₀ := by
  obtain ⟨L,R,α,r,T,q,h,m⟩ := a.membership p c ed x u v l
  exact ⟨_,_,_,p,c,ed,u,v,x,a,h.reps,h.trans,h.collapse.2.1.map,h.onto,m⟩

include q₀ in
theorem ownedQuotient.chart : chartLists V X :=
  q₀.lists.moved q₀.path.target q₀.path.arrow

include q₀ in
theorem ownedQuotient.lowRow (e : V.mem D A) (m : V.sub D S₀.K)
    (y : V.mem f X) (l : V.Map f D A) : V.mem f A :=
  (q₀.path.owned _ q₀.low q₀.guard _ q₀.domain q₀.level).2.1 _ q₀.bridge.core.domain _
    (q₀.path.target _ q₀.domain _ e) m _ y l

include q₀ in
theorem ownedQuotient.sub : V.sub A X := q₀.path.target _ q₀.domain

end IU13B2.Dyadic.InternalTree.Loom
