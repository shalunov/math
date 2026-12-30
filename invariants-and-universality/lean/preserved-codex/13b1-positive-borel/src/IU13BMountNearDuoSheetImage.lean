import IU13BMountNearDuoSheetGround
import IU13BMountNearDuoSheetLift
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
theorem image_offers (names : ExactNames e₁) (wood : Woodin M δ)
    (stable : Stable a₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (bt : M.mem (M.succ νH) (M.succ θ)) (db : M.mem δ νH)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (kw : M.mem k M.omega) (full : AcrossRanks a₁ (M.succ k) p Witness.query)
    (tbl : Catalogue.Reads M δ (M.app Tower (M.succ νH)) Table (fun d q g => MovesAt a₁ νH d q g))
    (step : ForwardStep e₁ Γ k s t A τ u d z (provisions e₁ Catalog (extra M νH Table Z))
      α ρ T j f μ V P' f') :
    Offers M P' M.empty M.omega (M.app f' Tower) (M.app f' a₁.sats) (M.app f' e₁.lang)
      (M.app f' e₁.payload) (M.app f' Table) (M.app f' Catalog) (M.app f' Tree) k
      (M.app f' νH) (M.succ (M.app f' νH)) (M.app f' νL) (triple M (M.app f' νL))
      (M.succ k) (M.succ (M.succ k)) δ (M.app f' e₁.atoms.types) (M.app f' e₁.atoms.domain)
      (M.app f' e₁.atoms.arity) (M.app f' Γ) (M.app f' a₁.codes) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ k)) := by
  have env := step.held
  obtain ⟨P,reg⟩ := env.original.region cf dt step.small
  have tr := env.lev.trans env.cf.1.1 (at_top _ _)
  obtain ⟨prov,t₀⟩ := ordered_parts tr env.keeps
  obtain ⟨zz,zcat⟩ := ordered_parts tr prov
  have cat := (ordered_parts tr zcat).1
  obtain ⟨hh,tail₀⟩ := ordered_parts tr zz
  have high := (ordered_parts tr tail₀).1
  obtain ⟨tw,t₁⟩ := ordered_parts tr t₀
  obtain ⟨sa,t₂⟩ := ordered_parts tr t₁
  obtain ⟨tx,t₃⟩ := ordered_parts tr t₂
  obtain ⟨gx,_⟩ := ordered_parts tr t₃
  obtain ⟨dx,cx,sx,dom,ar,px,lx⟩ := reg.tables e₁ cf
  have ou := env.includes _ reg.src.nat
  have hu := tr _ hh _ (at_top _ _)
  have ho := below_le a₁.ord bt (at_top _ _)
  have past := (room (ord_mem a₁.ord ho) gap).2.1
  have tu := env.includes _ (a₁.lev.ordinals a₁.ord (at_top _ _) _
    (a₁.ord.1 _ ho _ ((ord_mem a₁.ord ho).1 _ past _ (at_top _ _))))
  have nu := env.includes _ (a₁.lev.ordinals a₁.ord (at_top _ _) _ (below_le a₁.ord a₁.anchor (at_top _ _)))
  have td := reg.inc.1.1.1 _ reg.small _ reg.past
  have om := reg.lev.ordinals reg.inc.1.1 (below_top td) _ reg.strong.2.1
  have low x (h : M.mem x (M.app W τ)) :=
    env.includes _ (reg.src.trans _ reg.rank _ (reg.lev.mono reg.inc.1.1 (at_top _ _) td _ h))
  have sw := M.laws.infinity.1.2 _ kw
  have dw := M.laws.infinity.1.2 _ sw
  have kd := fixed_key stable td reg.strong sw
  obtain ⟨pd,bd⟩ := full.1.small td reg.strong
  have up := lift_offers env.arrow tr env.trans (tr _ ou _ M.laws.infinity.1.1) ou
    tw sa (env.includes _ lx) (env.includes _ px) high cat tx (tr _ ou _ kw) hu hh nu tu
    (tr _ ou _ sw) (tr _ ou _ dw) (env.includes _ dx) (env.includes _ sx)
    (env.includes _ dom) (env.includes _ ar) gx (env.includes _ cx) (low _ pd) (low _ bd) (low _ kd)
    (ground_offers names wood stable cf dt bt db gap kw full tbl env.cf.1.1 env.lev
      (env.cf.1.1.1 _ env.above _ dt))
  rw [env.natural reg M.laws.infinity.1.1,env.fixed reg om,env.natural reg kw,
    next_image env.arrow tr env.trans hh,triple_image env.arrow tr env.trans tu,
    env.natural reg sw,env.natural reg dw,(delta env reg step.small).1,env.fixed reg pd,
    env.fixed reg bd,env.fixed reg kd] at up
  exact up
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
