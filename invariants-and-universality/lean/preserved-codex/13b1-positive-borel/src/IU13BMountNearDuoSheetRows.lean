import IU13BMountNearDuoGame
import IU13BMountPolicyCodeMatched
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
structure Rows (e₁ : Equipped a₁ Tree Subtype High Cap) (νH k X d x ξ w g h : M.obj) : Prop where
  shortMem : M.mem x e₁.atoms.types
  shortDom : M.atPair e₁.atoms.domain x d
  shortArity : M.atPair e₁.atoms.arity x (M.succ k)
  upperMap : M.Map g M.omega (M.app Tower (M.succ νH))
  upperTuple : NativeRule6Tuple M Tree X k νH g
  shortTruth : Loom.typeTruth M (M.app e₁.lang x) (M.app a₁.sats (M.succ νH)) g (M.app e₁.payload x)
  move : MovesAt a₁ νH d (M.succ k) g
  jump : M.mem d ξ
  small : M.mem ξ δ
  ready : M.mem w e₁.atoms.types
  dom : M.atPair e₁.atoms.domain w ξ
  arity : M.atPair e₁.atoms.arity w (M.succ (M.succ k))
  issued : w = Rule5.token M ξ (M.succ k) (M.app e₁.payload w)
  lowerMap : M.Map h M.omega (M.app Tower (triple M νL))
  lowerTuple : NativeRule6Tuple M Tree X k νL h
  lowerTruth : Loom.typeTruth M (M.app e₁.lang w) (M.app a₁.sats (triple M νL)) h (M.app e₁.payload w)

theorem rows (kw : M.mem k M.omega)
    (tbl : Catalogue.Reads M δ (M.app Tower (M.succ νH)) Table (fun d q g => MovesAt a₁ νH d q g))
    (xt : M.mem x e₁.atoms.types) (xd : M.atPair e₁.atoms.domain x d)
    (xa : M.atPair e₁.atoms.arity x (M.succ k))
    (hi : LowerRecord M M.empty M.omega Tower a₁.sats e₁.lang e₁.payload Table Tree k X
      νH (M.succ νH) x d B (M.succ k))
    (past : M.mem d ξ) (sm : M.mem ξ δ)
    (wt : M.mem w e₁.atoms.types) (wd : M.atPair e₁.atoms.domain w ξ)
    (wa : M.atPair e₁.atoms.arity w (M.succ (M.succ k)))
    (eq : w = Rule5.token M ξ (M.succ k) C)
    (lo : LowerRecord M M.empty M.omega Tower a₁.sats e₁.lang e₁.payload Catalog Tree k X
      νL (triple M νL) w ξ C (M.succ (M.succ k))) :
    ∃ g h, Rows e₁ νH k X d x ξ w g h := by
  obtain ⟨R,S,L,g,_,rk,sa,lc,pb,gm,tu,tr,rfl,cat⟩ := hi
  obtain ⟨R',S',L',h,_,rk',sa',lc',pb',hm,tu',tr',_⟩ := lo
  obtain ⟨_,rank⟩ := a₁.lev.1
  rw [←map_at rank rk] at gm
  rw [←map_at rank rk'] at hm
  rw [←map_at e₁.lm lc,←map_at a₁.satMap sa,←map_at e₁.pm pb] at tr
  rw [←map_at e₁.lm lc',←map_at a₁.satMap sa',←map_at e₁.pm pb'] at tr'
  rw [←map_at e₁.pm pb'] at eq
  exact ⟨g,h,xt,xd,xa,gm,slots_iff.mp tu,tr,
    (tbl _ _ _ (pair_domain e₁.dm xd).2 (M.laws.infinity.1.2 _ kw) gm).mp cat,
    past,sm,wt,wd,wa,eq,hm,slots_iff.mp tu',tr'⟩
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
