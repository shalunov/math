import IU13BMountNearDuoSheetReaderLiftReact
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
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}

structure PolicyRows (p₀ : Policy e₁ Clock νH) (X : M.obj) : Prop where
  tape : M.mem p₀.book.Tape X
  ranked : M.mem p₀.book.Ranked X
  posts : M.mem p₀.posts X
  reach : M.mem p₀.reach X
  raw : M.mem p₀.raw X
  edges : M.mem p₀.edges X
  filter : M.mem p₀.filter X
  tapes : M.mem p₀.book.Y X
  inputs : M.mem p₀.book.InputsT X

theorem policy_rows (tx : M.isTrans X) (box : M.mem (full_box p₀ h₀ r₁ U) X) :
    PolicyRows p₀ X := by
  obtain ⟨rows,extra⟩ := act_rows tx (offered_parts tx box).1
  obtain ⟨_,_,tm,im⟩ := offered_parts tx extra
  have b := rows.given
  exact ⟨rows.m20,b.m13,b.m14,b.m16,rows.m23,b.m15,b.m1,tm,im⟩

theorem digits_low (m₀ : AtCut e₁ d u R Z P f)
    (kw : M.mem k M.omega) (tm : M.Map t k M.omega) (sm : M.Map s k M.two) :
    M.mem t (M.app W d) ∧ M.mem s (M.app W d) := by
  obtain ⟨L,lev⟩ := a₁.stages.restrict a₁.inc.1.1 m₀.below
  rw [a₁.stages.agree lev a₁.inc.1.1 (below_top m₀.below) (at_top _ _)]
  have tr := lev.trans m₀.strong.1.1 (at_top _ _)
  have nat := Rule5.rank_omega_mem m₀.strong lev
  have kd := tr _ nat _ kw
  have tw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  exact ⟨Rule5.rank_map_mem m₀.strong lev kd nat tm,
    Rule5.rank_map_mem m₀.strong lev kd (tr _ nat _ tw) sm⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
