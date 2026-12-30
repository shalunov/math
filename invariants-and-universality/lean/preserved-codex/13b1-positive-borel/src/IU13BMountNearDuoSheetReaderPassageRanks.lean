import IU13BMountNearDuoSheetReaderJournal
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
variable {r₂ r₃ : Loom.GStarRound M}
variable (way : Passage p₀ I₀ E₀ d u R Z X P f h g h₀ r₁ i)
include way

theorem Passage.rises
    (ans : Ascending p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂ i ξ k₀) :
    M.sub (M.app g (M.app (M.app f W) i)) (M.app (M.app h W) k₀) := by
  have m₀ := way.now.stage.cut
  have m₁ := way.next.cut
  have k := way.now.stage.kit
  have low := lift_rankchain m₀.arrow m₀.source m₀.target k.stock.dx k.stages k.rank
    (rank_chain a₁.inc a₁.stages)
  rw [way.now.stage.fix] at low
  obtain ⟨L,lr,val,_⟩ := low.1 _ way.now.book.below
  have mem := image_mem way.step m₀.target m₁.target (m₀.arrow.1.2 _ k.rank).1 lr
  have up := image_entry way.step m₀.target m₁.target (m₀.arrow.1.2 _ k.stages).1 val.1
  rw [←way.comp _ k.rank] at mem
  rw [←way.comp _ k.stages] at up
  have chain := lift_rankchain m₁.arrow m₁.source m₁.target k.stock.dx k.stages k.rank
    (rank_chain a₁.inc a₁.stages)
  obtain ⟨A,_,ka,_,_,sub⟩ := chain.1 _ ans.below
  have ord := image_ordinal m₁.arrow m₁.source m₁.target k.stock.dx a₁.inc.1.1
  rw [val.read,ka.read]
  exact sub _ (ord.1 _ ans.below _ ans.older) ans.older _ mem up

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
