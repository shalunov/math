import IU13BMountNearDuoSheetReaderCarryCut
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
theorem original_room (inc : Inaccessible M δ)
    (cm : M.Cofinality μ μ) (lev : levels M μ V) (tm : M.mem θ μ) (dm : M.mem δ μ) :
    StageRoom M δ θ μ V (M.app V μ) := by
  have wm := cm.1.1.1 _ dm _ inc.2.1
  have stock := initial_stock cm wm lev
  obtain ⟨W,st⟩ := lev.restrict cm.1.1 dm
  exact ⟨cm,lev,tm,dm,⟨stock.toLocal,stock.bounds,stock.lists⟩,
    ⟨stock.toFragment,stock.lists,Cut.finite_cuts lev⟩,
    fun _ h => Los.initial_selects cm wm lev (cm.1.1.1 _ dm _ h),
    ground_shelter inc st cm.1.1 lev dm⟩

theorem initial_cut
    (stage : Staged e₁ U α ρ d T j f μ V P' f' τ w r₁)
    (reg : Inaccessible M ρ) (tz : M.mem τ z) (zi : Inaccessible M z)
    (zr : M.mem z ρ) (zd : M.mem z δ)
    (oi : M.Ordinal i) (bound : M.mem (M.app f' d) i) :
    ∃ C B, CommonCut M δ i (M.app V μ) P' τ z C B := by
  obtain ⟨W',j₀,E',F',H',K',l',r',T',R',G',lev,_,_,_,ext⟩ := stage.held.tables
  have cut := ext.source.cut
  have ra := ext.source.below
  obtain ⟨J,q⟩ := lev.restrict cut.1.1 ra
  have eq := lev.agree q cut.1.1 (below_top ra) (at_top _ _)
  have old := ext.inside
  have low := lev.mono cut.1.1 (at_top _ _) ra
  have right := ext.covered
  rw [eq] at low right
  have left : M.sub (M.app J ρ) (M.app V μ) := fun _ a => old _ (low _ a)
  have tx := stage.held.lev.trans stage.held.cf.1.1 (at_top _ _)
  have tp := stage.held.trans
  have tr := reg.1.1.1 _ zr _ tz
  obtain ⟨cp,wc⟩ := below_rank reg q tx left zr
  obtain ⟨cx,wc'⟩ := below_rank reg q tp right zr
  obtain ⟨bp,wb⟩ := below_rank reg q tx left tr
  obtain ⟨bx,wb'⟩ := below_rank reg q tp right tr
  obtain ⟨F,s₀⟩ := q.restrict reg.1.1 zr
  have lower := q.mono reg.1.1 (at_top _ _) zr
  rw [q.agree s₀ reg.1.1 (below_top zr) (at_top _ _)] at lower
  exact ⟨_,_,tz,oi.1 _ bound _ (ext.jump _ zr),zd,
    native_rank_inaccessible_true zi s₀ (fun _ a => left _ (lower _ a)),
    native_rank_inaccessible_true zi s₀ (fun _ a => right _ (lower _ a)),
    cp,cx,wc,wc',bp,bx,wb,wb'⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

