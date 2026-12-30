import IU13BMountNearDuoSheetReaderCopiedSites
import IU13BMountNearDuoSheetReaderFixedIndex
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)

variable {l : M.obj} {Cₛ : Snapshot M}
variable (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)

variable {π G₁ H₁ P₁ : M.obj}

variable (ex : Execution p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ D K left right z r U p G)
variable (sel : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F H g v ξ π)

variable (it : Iterated M Clock (M.app V μ) U G L O J T A F)

variable {A₀ F₀ R₀ : M.obj}


variable {Q Λ Ψ Δ Ξ Y₀ W₁ D₀ α₀ r₀ : M.obj}
variable (cp : Comparison M δ W d (M.app V μ) Clock Tree p U L T A F Y₀ Y R₀ I X A₀ B f π W' W₁ C Q Λ Ψ Δ Ξ)
variable (tbl : PlaceTable M (M.app f Λ) T (M.app f Ψ) (M.app Ξ M.empty) Q D₀)

include ex cp tbl in
theorem Comparison.domain_mem : M.mem D₀ (M.app V μ) := by
  obtain ⟨_,_,level,_⟩ := ex.data.seed.anchor
  have rx := ex.data.seed.room
  exact PlaceTable.resident rx.cm (rx.cm.1.1.1 _ rx.dm _ a₁.inc.2.1) rx.lev
    (level.cut.rank _ (Counted.low ex cp.full.frame)) cp.inRoot cp.localCopy.rank tbl

include ex it cp tbl in
theorem Comparison.sites (iw : M.mem i M.omega) :
    M.atPair (M.app (M.app C i) D₀) i (M.app Ξ i) := by
  obtain ⟨_,_,level,home⟩ := ex.data.seed.anchor
  have m := level.cut
  have rx := ex.data.seed.room
  have stage := cp.roots.stage _ iw
  have dst := ((moving_stage_iff level home).mp stage).2.cut
  have root := cp.copy.inside _ M.laws.infinity.1.1
  rw [it.base] at root
  obtain ⟨I',ix⟩ := ex.fixed_indexes cp.inRoot
  have pos := cp.copy.positions _ iw
  rw [cp.cols.image _ iw] at pos
  obtain ⟨W₂,lev⟩ := a₁.stages.restrict a₁.inc.1.1 m.below
  have eq := a₁.stages.agree lev a₁.inc.1.1 (below_top m.below) (at_top _ _)
  have bb := ex.index_cut.2
  have low (j : M.obj) (jw : M.mem j M.omega) :=
    Counted.under ex cp.full.frame (cp.localCopy.rank _ jw)
  have sub := m.rank
  have fix := stage.2.2.1
  rw [eq] at low sub fix bb
  exact PlaceTable.transport rx.cm (rx.cm.1.1.1 _ rx.dm _ a₁.inc.2.1) rx.lev stage.1
    rx.cut dst cp.inRoot root (Comparison.domain_mem ex cp tbl) ex.ok ix m.strong lev bb sub fix low
    cp.localCopy.tree tbl pos (cp.copy.inside _ iw)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


