import IU13BMountNearDuoSheetReaderIncludeRank
import IU13BMountNearDuoSheetReaderPowerFits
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
variable {N Q Q' H' : M.obj}

theorem landing_inclusion
    (old : RegularCut M P ρ J L) (into : M.sub L Y)
    (later : RegularCut M Y α H A) (drop : M.mem ρ α)
    (an : M.mem A N) (tn : M.isTrans N) : M.sub L N := by
  obtain ⟨D,d⟩ := later.hist.exists_at (below_top drop)
  have lower := old.hist.common (later.hist.lower drop) old.top d
  have da := (later.hist.below (at_top _ _) later.top drop d).2
  exact fun y yl => tn _ an _ (da _ (lower _ yl (into _ yl)))

theorem capacity_at_landing
    (src : RegularCut M N α U A) (drop : M.mem ρ α)
    (old : RegularCut M P ρ J L) (p : Local M P)
    (ina : RankInaccessibleAt M P ρ) (wr : M.mem M.omega ρ)
    (into : M.sub L N) (big : RegularCut M N b H C) (n' : Local M N)
    (rb : M.mem ρ b) (cp : M.mem C P) :
    Capacity.Limit M N ρ := by
  have rn := src.hist.trans _ src.hist.height _ drop
  exact limit_of_inaccessible n' rn (carry_inaccessible old p ina wr into big n' rb cp)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


