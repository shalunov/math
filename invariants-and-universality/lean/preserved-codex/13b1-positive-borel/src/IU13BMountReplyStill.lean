import IU13BMountReplyOrigin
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

structure Still (N : ZFCModel.{0}) (F : N.obj) (r : Loom.GStarRound N) : Prop where
  first : N.app F N.empty = N.empty
  one : N.app F N.one = N.one
  two : N.app F N.two = N.two
  date : N.app F r.n = r.n
  pointer : N.app F r.l = r.l
  length : N.app F r.k = r.k
  after : N.app F (N.succ r.k) = N.succ r.k
  word : N.app F r.t = r.t
  stem : N.app F r.s = r.s

theorem still (stage : Staged e₁ U α ρ d T j f μ V P' f' τ w r₁)
    (turn : Turn p₀ h₀ r₁) (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ) :
    Still M f' r₁ := by
  obtain ⟨_,reg⟩ := stage.held.original.region cf dt ad
  obtain ⟨nw,kw,tm,_,_,_,_,sm,_⟩ := turn.legal
  rw [e₁.bx] at sm
  have low {b : M.obj} (hb : M.mem b M.omega) := stage.held.natural reg hb
  have em := M.laws.infinity.1.1
  have ow := M.laws.infinity.1.2 _ em
  have tw := M.laws.infinity.1.2 _ ow
  refine ⟨low em,low ow,low tw,low nw,low turn.pointer,low kw,
    low (M.laws.infinity.1.2 _ kw),?_,?_⟩
  all_goals
    apply stage.held.fixed reg
    have dd := reg.inc.1.1.1 _ reg.small _ reg.past
    obtain ⟨L,lev⟩ := reg.lev.restrict reg.inc.1.1 dd
    rw [reg.lev.agree lev reg.inc.1.1 (below_top dd) (at_top _ _)]
    have tr := lev.trans reg.strong.1.1 (at_top _ _)
    have nat := Rule5.rank_omega_mem reg.strong lev
    have kd := tr _ nat _ kw
  · exact Rule5.rank_map_mem reg.strong lev kd nat tm
  exact Rule5.rank_map_mem reg.strong lev kd (tr _ nat _ tw) sm

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
