import IU13BMountNearDuoSheetReaderSquares
import IU13BMountNearDuoSheetReaderGroundSections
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
theorem Returns.regions (path : Returns e₁ τ w R Z P f L) :
    SectionTables M P (M.app f (M.app W δ)) ∧ Squares M (M.app f (M.app W δ)) ∧
      M.sub δ (M.app f (M.app W δ)) ∧ M.sub L (M.app f (M.app W δ)) := by
  have m₀ := path.step
  have tr := m₀.source
  have tp := m₀.target
  have el := m₀.arrow
  have sub := tr _ path.rank
  have tables := (transport_local (sectionTables_code 0) el tr tp 0
    (fun _ => M.app W δ) path.rank (fun _ _ => path.rank)).mp (ground_sections a₁.inc a₁.stages sub)
  have prod := (transport_local (squares_code 0) el tr tp 0
    (fun _ => M.app W δ) path.rank (fun _ _ => path.rank)).mp (squares a₁.inc a₁.stages)
  have inδ := (el.sub_iff tr tp path.dx path.rank).mpr (a₁.stages.ordinals a₁.inc.1.1 (at_top _ _))
  rw [path.still] at inδ
  have vd : M.mem (M.app W τ) (M.app W δ) :=
    (a₁.stages.2 _ (at_top _ _) _).mpr ⟨τ,m₀.below,fun _ a => a⟩
  have vp := (el.sub_iff tr tp (sub _ vd) path.rank).mpr
    (a₁.stages.mono a₁.inc.1.1 (at_top _ _) m₀.below)
  exact ⟨tables,prod,inδ,fun _ h => vp _ (path.large _ h)⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
