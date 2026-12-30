import IU13BMountNearDuoSheetReaderPassageCert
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

theorem Passage.inheritSlot
    (ans : Ascending p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂ i ξ k₀)
    (jn : M.mem j r₁.n)
    (entry : Tabled e₁ f (M.app (M.app f p₀.book.Tape) h₀) (M.app (M.app f W) i) j r₃) :
    M.atPair (M.app (M.app h p₀.book.Tape) y) j (Loom.packet (shiftOld M g r₃)) := by
  have m₀ := way.now.stage.cut
  have tx := m₀.target
  have tp := way.next.cut.target
  have k := way.now.stage.kit
  have tm := image_map m₀.arrow m₀.source tx k.stock.data.d18 k.rows.tapes k.rows.tape p₀.scheme.mount.tape
  have tapex := (cell tx (m₀.arrow.1.2 _ k.rows.tape).1 (tm.2 _ way.now.move.hist).2).2
  have slot := image_entry way.step tx tp tapex entry.saved
  rw [packet_image way.step tx tp (cell tx tapex entry.saved).2,way.shape entry,
    way.natural (M.omega_ord.1 _ way.now.move.legal.1 _ jn)] at slot
  exact ans.tape _ slot

theorem Passage.retain
    (ans : Ascending p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂ i ξ k₀) :
    Retains p₀ f h g h₀ y r₁.n i :=
  fun _ jn _ entry => ⟨way.fixes _ entry.lower,way.inheritSlot ans jn entry⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
