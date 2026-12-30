import IU13BMountNearProvisions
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

variable {Catalog root mark : M.obj}

theorem image_permits
    (env : Envelope a₁ α ρ τ T j f (takeAlong a₁ Tree Γ A (provisions e₁ Catalog Z)) μ V P' f')
    (reg : Regional M δ W (M.app Tower θ) P τ ρ f) (cf : M.Cofinality θ θ)
    (wood : Woodin M δ) (seven : RuleSeven e₁)
    (gap : M.mem (M.succ (triple M νL)) νH) (ht : M.mem (M.succ νH) (M.succ θ))
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (rt : M.atPair a₁.marks (M.ordered M.empty M.empty) root)
    (mt : M.atPair a₁.marks (M.ordered s t) mark)
    (cat : Catalogue.Reads M δ (M.app Tower (triple M νL)) Catalog
      (fun d q g => MovesAt a₁ (M.succ (M.succ νL)) d q g)) :
    M.mem Z (M.app V μ) ∧ OnImage e₁ f' Catalog Γ νH k s t root mark := by
  have tr := env.lev.trans env.cf.1.1 (at_top _ _)
  obtain ⟨prov,t₀⟩ := ordered_parts tr env.keeps
  obtain ⟨zu,r₀⟩ := ordered_parts tr prov
  obtain ⟨cx,r₁⟩ := ordered_parts tr r₀
  obtain ⟨hi,r₂⟩ := ordered_parts tr r₁
  obtain ⟨cap,r₃⟩ := ordered_parts tr r₂
  obtain ⟨exc,r₄⟩ := ordered_parts tr r₃
  obtain ⟨mx,r₅⟩ := ordered_parts tr r₄
  obtain ⟨ix,r₆⟩ := ordered_parts tr r₅
  obtain ⟨ina,st⟩ := ordered_parts tr r₆
  obtain ⟨tw,t₁⟩ := ordered_parts tr t₀
  obtain ⟨sa,t₂⟩ := ordered_parts tr t₁
  obtain ⟨tx,t₃⟩ := ordered_parts tr t₂
  obtain ⟨gx,_⟩ := ordered_parts tr t₃
  obtain ⟨dx,_,sx,dom,ar,px,lx⟩ := reg.tables e₁ cf
  have ou := env.includes _ reg.src.nat
  have ho := below_le a₁.ord ht (at_top _ _)
  have hu := env.includes _ (a₁.lev.ordinals a₁.ord (at_top _ _) _ ho)
  have tu := env.includes _ (a₁.lev.ordinals a₁.ord (at_top _ _) _
    (a₁.ord.1 _ ho _ ((ord_mem a₁.ord ho).1 _ gap _ (at_top _ _))))
  have nu := env.includes _ (a₁.lev.ordinals a₁.ord (at_top _ _) _ (below_le a₁.ord a₁.anchor (at_top _ _)))
  have td := reg.inc.1.1.1 _ reg.small _ reg.past
  have om := reg.lev.ordinals reg.inc.1.1 (below_top td) _ reg.strong.2.1
  obtain ⟨_,rr⟩ := reg.mark_rank (a₁ := a₁) rt
  obtain ⟨pair,mr⟩ := reg.mark_rank (a₁ := a₁) mt
  have raw := raw_small a₁ td reg.strong
  have low x (h : M.mem x (M.app W τ)) :=
    env.includes _ (reg.src.trans _ reg.rank _ (reg.lev.mono reg.inc.1.1 (at_top _ _) td _ h))
  have sw := M.laws.infinity.1.2 _ kw
  have dw := M.laws.infinity.1.2 _ sw
  have up := lift_permits env.arrow tr env.trans (tr _ ou _ M.laws.infinity.1.1) ou
    tw sa (env.includes _ lx) (env.includes _ px) cx tx (tr _ ou _ kw) nu tu
    (tr _ ou _ sw) (tr _ ou _ dw) (env.includes _ dx) (env.includes _ sx)
    (env.includes _ dom) (env.includes _ ar) hi cap exc mx ix ina st (low _ rr) (low _ mr)
    hu (low _ raw) gx (low _ pair)
    (ground_permits wood seven gap ht tree empty kw sm tm rt mt cat)
  rw [env.natural reg M.laws.infinity.1.1,env.fixed reg om,env.natural reg kw,
    triple_image env.arrow tr env.trans tu,env.natural reg sw,env.natural reg dw,
    env.fixed reg rr,env.fixed reg mr,env.fixed reg raw,env.fixed reg pair] at up
  exact ⟨zu,up⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
