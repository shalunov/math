import IU13BMountNearDuoSheetReaderWideSelect
import IU13BMountWidthJoined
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
open RankSets IU13B1.Neeman.Derived
variable {κ : M.obj}
variable {T' R' P' G' f' : M.obj}

theorem wide_constants (tab : SourceTables M X κ ρ E F H K l r)
    (src : LocalStage M X) (small : Shelters M X β C) (large : Shelters M Z β C)
    (wr : M.mem M.omega ρ)
    (sub : M.sub C X) (inc : M.sub C Z)
    (m₀ : Plane M C κ ρ E F H T R P G) (m₁ : Plane M Z κ ρ E F H T' R' P' G')
    (el₀ : Elementary M C P f) (el₁ : Elementary M Z P' f')
    (co₀ : Constants M C κ G M.omega P f) (co₁ : Constants M Z κ G' M.omega P' f')
    (xx : M.mem x C) : M.app f x = M.app f' x := by
  obtain ⟨L,lx,ul,tr⟩ := m₀.bounds _ (m₀.loc.pair m₀.crit xx)
  have kl := tr _ ul κ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have xl := tr _ ul x ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨B,_,chart⟩ := src.loc.bounded_chart src.bounds tab.crit (sub _ lx)
    tab.supp tab.unary (tr _ kl)
  have low := agrees_chart chart (within_rank small sub m₀.crit lx)
  have high := agrees_chart chart (across_rank large small inc sub m₀.crit lx)
  exact two_constants m₀ m₁ el₀ el₁ co₀ co₁ wr inc lx tr low high xl

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
