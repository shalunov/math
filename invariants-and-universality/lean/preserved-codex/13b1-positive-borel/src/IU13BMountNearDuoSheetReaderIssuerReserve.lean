import IU13BMountNearDuoSheetReaderTermRank
import IU13BMountNearDuoSheetReaderRegularSupply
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
variable {Q : M.obj}

theorem RegularSupply.inside (s : RegularSupply M X M.omega δ)
    (c : RegularCut M X b H Q) (db : M.mem δ b) (loc : Local M X)
    (wd : M.mem M.omega δ) (rd : M.mem ρ δ) (br : M.mem β ρ)
    (tb : M.mem τ β) (atC : M.atPair H β C) :
    ∃ K, Window M Q H δ K ∧ M.mem C K ∧
      ∀ D, M.mem D C → M.sub τ D → ∀ E, M.mem E Q →
        ∀ V, LowTerms M Q τ D ρ E V → NoCofinalMap M Q V δ := by
  obtain ⟨ina,K,_,w,wide⟩ := s
  have o := ina.1
  have bd := o.1 _ rd _ br
  have td := o.1 _ bd _ tb
  obtain ⟨atK,sk,J,y,h⟩ := below_regular c loc db wd ina w
  have ck := (c.hist.below (below_top db) atK bd atC).1
  refine ⟨K,⟨wd,sk,atK,J,y,h⟩,ck,?_⟩
  intro D dc sub E eq V short
  have l := c.relative_local loc (c.hist.ord.1 _ db _ wd)
  have dk := y.hist.transitive (at_top _ _) y.top _ ck _ dc
  have vk := term_rank y l (c.hist.bounds c.top c.lim) wd
    (y.ordinals _ td) dk (y.ordinals _ rd) sub eq short
  exact grade_bound (wide _ vk) (loc.trans _ c.inner)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


