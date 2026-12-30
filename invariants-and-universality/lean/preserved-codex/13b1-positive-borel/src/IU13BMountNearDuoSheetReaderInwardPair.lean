import IU13BMountNearDuoSheetReaderInwardRank
import IU13BMountNearDuoSheetReaderBackedRow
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
variable {X₂ A₂ B₂ f₂ : M.obj} (fold : Counted M X₂ A₂ B₂ f₂)

def HeldRanks (M : ZFCModel.{0}) (δ X P τ ρ β C L : M.obj) :=
  M.mem M.omega τ ∧ M.mem τ β ∧ M.mem β ρ ∧ M.mem ρ δ ∧
  (RankInaccessibleAt M X β ∧ WideRank M X β C) ∧
  (RankInaccessibleAt M P β ∧ WideRank M P β C) ∧
  RankInaccessibleAt M P ρ ∧ WideRank M P ρ L

include fold in
theorem Counted.inward_pair
    (xa : M.mem X A₂) (pa : M.mem P A₂) (da : M.mem δ A₂)
    (ta : M.mem τ A₂) (ra : M.mem ρ A₂) (ba : M.mem β A₂)
    (ca : M.mem C A₂) (la : M.mem L A₂)
    (tx : M.isTrans X) (tp : M.isTrans P) (dx : M.mem δ X) (dp : M.mem δ P)
    (wt : M.mem M.omega τ) (rd : M.mem ρ δ) (c : CommonCut M δ ρ X P τ β C B)
    (lp : M.mem L P) (en : Encloses M P M.omega ρ L) :
    HeldRanks M (M.app f₂ δ) (M.app f₂ X) (M.app f₂ P) (M.app f₂ τ)
      (M.app f₂ ρ) (M.app f₂ β) (M.app f₂ C) (M.app f₂ L) := by
  have t := (fold.mem fold.cut.hull.nat ta).mpr wt
  rw [fold.cut.omega] at t
  exact ⟨t,(fold.mem ta ba).mpr c.between,(fold.mem ba ra).mpr c.upper,(fold.mem ra da).mpr rd,
    fold.inward_rank xa tx ba ca (tx _ dx _ c.bound) c.cp c.left c.wc,
    fold.inward_rank pa tp ba ca (tp _ dp _ c.bound) c.cx c.right c.wc',
    fold.inward_rank pa tp ra la (tp _ dp _ rd) lp en.1 en.2.1⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


