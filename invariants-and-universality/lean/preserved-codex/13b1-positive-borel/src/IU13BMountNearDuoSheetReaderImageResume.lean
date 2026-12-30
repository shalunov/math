import IU13BMountNearDuoSheetReaderGroundResume
import IU13BMountNearDuoSheetReaderImageImprint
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
theorem image_resume
    (delay : Current.Delay M D S Γ Tree)
    (stable : Stable a₁) (jw : M.mem j M.omega)
    (ht : M.mem (triple M νL) (M.succ θ))
    (kw : M.mem k M.omega) (sm : M.Map s k M.two) (tm : M.Map t k M.omega)
    (mark : M.atPair a₁.marks (M.ordered s t) m)
    (high : AcrossCovers a₁ (M.succ (M.succ j)) c (Face.oneDown Branch.query))
    (stage : StageLevel p₀ I₀ E₀ d u R (M.app V μ) X f)
    (data : PadData e₁ Γ νH Catalog Table (M.app V μ))
    (room : StageRoom M δ θ μ V X) :
    Resume M X M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
      (M.app f e₁.payload) (M.app f Catalog) (M.app f Tree) (M.app f Γ) j (M.app f νL)
      (triple M (M.app f νL)) (M.succ (M.succ j)) δ (M.app f e₁.atoms.types)
      (M.app a₁.enc M.empty) (key a₁ k) c k s t m := by
  have step := stage.cut
  have stock := stage.kit.stock
  obtain ⟨_,_,cat,tu⟩ := data.unpack step.source
  have z₀ := step.nat (a₁.addr.enc.2 M.empty M.laws.infinity.1.1).1
  have qs := step.nat (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ jw))
  have br := (high.1.small step.below step.strong).1
  have ke := fixed_key stable step.below step.strong kw
  have om := a₁.stages.ordinals a₁.inc.1.1 (below_top step.below) _ step.strong.2.1
  obtain ⟨pair,md⟩ := stage.kit.under _ _ mark
  obtain ⟨sd,td⟩ := ordered_parts (a₁.stages.trans a₁.inc.1.1 (below_top step.below)) pair
  have law := lift_resume step.arrow step.source step.target stock.data.d0 stock.data.d2
    stock.rz stock.sz stock.lz step.pay cat stock.tree data.gx (step.nat jw).1 stock.low tu
    qs.1 stock.dx step.types z₀.1 (step.rank _ ke) (step.rank _ br) (step.nat kw).1
    (step.rank _ sd) (step.rank _ td) (step.rank _ md)
    (ground_resume delay stable jw ht kw sm tm mark data.cat high room.cm.1.1 room.lev room.dm)
  rw [(step.nat M.laws.infinity.1.1).2,step.fixed _ om,z₀.2,step.fixed _ ke,step.fixed _ br,
    qs.2,(step.nat jw).2,(step.nat kw).2,step.fixed _ sd,step.fixed _ td,step.fixed _ md,
    stage.fix,triple_image step.arrow step.source step.target tu] at law
  exact law
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

