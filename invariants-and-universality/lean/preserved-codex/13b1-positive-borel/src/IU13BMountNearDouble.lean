import IU13BMountNearMirrors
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

theorem ground_mirrors
    (agree : AgreesAt M Worlds Γ a₀.codes Tower a₀.sats νL νH)
    (present : M.mem Tree Worlds) (kw : M.mem k M.omega) :
    Mirrors M M.empty M.omega Tower a₀.sats e.lang e.payload Tree Γ νL νH k := by
  rintro a X _ vm u ⟨η,H,Sat,C,B,g,eq,rh,ss,lc,pb,gm,sl,truth,c,cb⟩
  obtain ⟨ρ,K,R,L,P,h,eq',rk,sr,ll,pp,hm,slots,ht⟩ :=
    e.double agree present kw vm (u := u) ⟨η,H,Sat,C,B,g,eq,rh,ss,lc,pb,gm,sl,truth⟩
  have bp := (map_at e.pm pb).symm.trans (map_at e.pm pp)
  exact ⟨ρ,K,R,L,P,h,eq',rk,sr,ll,pp,hm,slots,ht,c,bp ▸ cb⟩

theorem image_mirrors
    (env : Envelope a₁ α ρ τ T j f (takeAlong a₁ Tree Γ A Z) μ V P' f')
    (reg : Regional M δ W (M.app Tower θ) P τ ρ f) (cf : M.Cofinality θ θ)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (kw : M.mem k M.omega) (ht : M.mem (M.succ νH) (M.succ θ)) :
    Mirrors M M.empty M.omega (M.app f' Tower) (M.app f' a₁.sats)
      (M.app f' e₁.lang) (M.app f' e₁.payload) (M.app f' Tree) (M.app f' Γ)
      (M.app f' νL) (M.app f' νH) k := by
  have tr := env.lev.trans env.cf.1.1 (at_top _ _)
  obtain ⟨_,t₀⟩ := ordered_parts tr env.keeps
  obtain ⟨tw,t₁⟩ := ordered_parts tr t₀
  obtain ⟨sa,t₂⟩ := ordered_parts tr t₁
  obtain ⟨tx,t₃⟩ := ordered_parts tr t₂
  obtain ⟨gx,_⟩ := ordered_parts tr t₃
  obtain ⟨_,_,_,_,_,px,lx⟩ := reg.tables e₁ cf
  have ou := env.includes _ reg.src.nat
  have nu := env.includes _ (a₁.lev.ordinals a₁.ord (at_top _ _) _ (below_le a₁.ord a₁.anchor (at_top _ _)))
  have hu := env.includes _ (a₁.lev.ordinals a₁.ord (at_top _ _) _ (below_le a₁.ord ht (at_top _ _)))
  have td := reg.inc.1.1.1 _ reg.small _ reg.past
  have om := reg.lev.ordinals reg.inc.1.1 (below_top td) _ reg.strong.2.1
  have up := lift_mirrors env.arrow tr env.trans (tr _ ou _ M.laws.infinity.1.1)
    ou tw sa (env.includes _ lx) (env.includes _ px) tx gx nu hu (tr _ ou _ kw)
    (ground_mirrors (e := e₁) agree present kw)
  rw [env.natural reg M.laws.infinity.1.1,env.fixed reg om,env.natural reg kw] at up
  exact up

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
