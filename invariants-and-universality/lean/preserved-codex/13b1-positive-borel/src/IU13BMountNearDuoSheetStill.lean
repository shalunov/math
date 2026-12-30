import IU13BMountNearDuoSheetGame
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
theorem AtCut.still (m₀ : AtCut e₁ d r₁.u R Z P f)
    (turn : Turn p₀ h₀ r₁) : Still M f r₁ := by
  obtain ⟨nw,kw,tm,_,_,_,_,sm,_⟩ := turn.legal
  rw [e₁.bx] at sm
  have em := M.laws.infinity.1.1
  have ow := M.laws.infinity.1.2 _ em
  have tw := M.laws.infinity.1.2 _ ow
  refine ⟨(m₀.nat em).2,(m₀.nat ow).2,(m₀.nat tw).2,(m₀.nat nw).2,(m₀.nat turn.pointer).2,
    (m₀.nat kw).2,(m₀.nat (M.laws.infinity.1.2 _ kw)).2,?_,?_⟩
  all_goals
    apply m₀.fixed
    obtain ⟨L,lev⟩ := a₁.stages.restrict a₁.inc.1.1 m₀.below
    rw [a₁.stages.agree lev a₁.inc.1.1 (below_top m₀.below) (at_top _ _)]
    have tr := lev.trans m₀.strong.1.1 (at_top _ _)
    have nat := Rule5.rank_omega_mem m₀.strong lev
    have kd := tr _ nat _ kw
  · exact Rule5.rank_map_mem m₀.strong lev kd nat tm
  exact Rule5.rank_map_mem m₀.strong lev kd (tr _ nat _ tw) sm

theorem Link.witnessed (turn : Turn p₀ h₀ r₁) (link : Attached e₁)
    (ud : M.atPair e₁.atoms.domain r₁.u d) (cut : Shorter e₁ r₁.k r₁.u d x)
    (full : AcrossRanks a₁ (M.succ r₁.k) p Witness.query)
    (decl : Link M C d (M.succ (M.succ r₁.k)) p (M.app a₁.enc M.empty)
      (key a₁ (M.succ r₁.k)) (M.app e₁.payload x) R)
    (codes : M.sub C a₁.codes) (small : M.sub R (M.app W δ)) :
    ∀ v, M.mem v R → WitnessedReply e₁ r₁.u d x r₁.k p v := by
  obtain ⟨_,kw,_,ut,ua,_⟩ := turn.legal
  have read := restored link kw ut ud ua cut full decl codes small
  have rows := decl.rows (e₁ := e₁) (M.laws.infinity.1.2 _ kw) (pair_domain e₁.dm ud).2 codes small
  intro v vr
  obtain ⟨vt,va,n,nd,vd,_⟩ := rows _ vr
  obtain ⟨_,_,_,_,_,test⟩ := decl _ vr
  exact ⟨vt,by rwa [map_at e₁.dm vd],va,test,(read _ vr).2⟩
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
