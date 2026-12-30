import IU13BMountNearRawCut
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

theorem authorized_rows
    (wood : Woodin M δ) (seven : RuleSeven e)
    (ht : M.mem (triple M νL) (M.succ θ))
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (vm : M.Map X k Γ) (node : M.mem (M.ordered (M.ordered s t) X) Tree)
    (zd : M.mem z δ) :
    ∃ τ w h, M.mem z τ ∧ M.mem τ δ ∧ Inaccessible M τ ∧
      M.mem w e.atoms.types ∧ M.atPair e.atoms.domain w τ ∧ M.atPair e.atoms.arity w (M.succ (M.succ k)) ∧
      w = Rule5.token M τ (M.succ k) (M.app e.payload w) ∧ ElasticAt e w ∧
      M.Map h M.omega (M.app Tower (triple M νL)) ∧ NativeRule6Tuple M Tree X k νL h ∧
      Loom.typeTruth M (M.app e.lang w) (M.app a₀.sats (triple M νL)) h (M.app e.payload w) ∧
      M.atPair e.atoms.high w (M.succ k) ∧ M.atPair e.atoms.cap w (M.succ k) ∧
      e.atoms.node w M.empty M.empty ∧ e.atoms.node w s t ∧
      FullStretch e w τ (M.succ (M.succ k)) ∧
      BankIssue a₀ (M.succ (M.succ νL)) h (M.succ (M.succ k)) τ := by
  obtain ⟨b,v,h,zb,bd,_,vt,vd,va,_,_,hm,tu,old,_,_,rt,cur⟩ :=
    e.odd_row wood seven ht a₀.high tree empty kw sm tm vm node zd
  have cut := below_top (below_le a₀.ord ht (at_top _ _))
  have bp := below_top (at_top M νL)
  have up := a₀.lev.mono a₀.ord cut bp _ tree
  have tr := a₀.lev.trans a₀.ord cut
  have vx := (Current.fields tr (tr _ up _ node)).2
  have sw := M.laws.infinity.1.2 _ kw
  have kept : ∀ i, M.mem i (M.succ (M.succ k)) →
      M.mem (M.app h i) (M.app Tower (M.succ (M.succ νL))) := by
    intro i ik
    rcases (M.mem_succ _ _).mp ik with past|rfl
    · rcases M.pred _ (M.omega_ord.1 _ sw _ past) with rfl|⟨j,_,rfl⟩
      · rw [map_at hm tu.1]; exact up
      have jk := below_le (ord_mem M.omega_ord kw) past (at_top _ _)
      rw [map_at hm (tu.2.1 _ _ jk (vm.2 _ jk).2)]
      exact tr _ vx _ (vm.2 _ jk).2
    rw [map_at hm tu.2.2]
    exact a₀.lev.ordinals a₀.ord cut _ bp
  obtain ⟨τ,w,bt,td,ina,wt,wd,wa,tok,el,truth,full,bank⟩ :=
    e.strong_reply wood ht (below_top (below_top a₀.high)) sw hm kept bd
  have sub := e.enlarge vt wt vd wd va wa bt old truth
  have mark {a c} (hit : e.atoms.node v a c) : e.atoms.node w a c := by
    obtain ⟨p,pair,mem⟩ := (e.auth _ _ _).mp hit
    exact (e.auth _ _ _).mpr ⟨p,pair,sub _ mem⟩
  obtain ⟨hi,cap⟩ := e.canonical seven wt wa kw ht a₀.high tree hm tu truth
  exact ⟨τ,w,h,ina.1.1.1 _ bt _ zb,td,ina,wt,wd,wa,tok,el,hm,tu,truth,hi,cap,mark rt,mark cur,full,bank⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
