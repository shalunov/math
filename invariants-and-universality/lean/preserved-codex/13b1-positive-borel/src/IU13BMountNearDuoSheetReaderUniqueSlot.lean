import IU13BMountNearDuoSheetReaderSingle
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
theorem unique_slot (now : Sitting p₀ I₀ E₀ d u R Z X f h₀ r₁ i)
    (first : M.atPair (M.app (M.app f p₀.book.Tape) h₀) j (Loom.packet r₂))
    (second : M.atPair (M.app (M.app f p₀.book.Tape) h₀) j (Loom.packet r₃)) :
    r₂ = r₃ := by
  have m := now.stage.cut
  have k := now.stage.kit
  have tx := m.target
  have hist := k.stock.data.d18
  have tp := k.rows.tape
  have uniq : TapesUnique M X (M.app f p₀.book.H) (M.app f p₀.book.Tape) :=
    (transport_local (tapesUnique_code 0 1) m.arrow m.source tx 1
      (push p₀.book.H (fun _ => p₀.book.Tape)) tp
      (fun i _ => push_read hist (fun _ => tp) i)).mp (unique_table p₀ Z)
  have tm := image_map m.arrow m.source tx hist k.rows.tapes tp p₀.scheme.mount.tape
  have read := (tm.2 _ now.move.hist).2
  have ax := (cell tx (m.arrow.1.2 _ tp).1 read).2
  obtain ⟨jx,a⟩ := cell tx ax first
  exact Loom.packet_inj (uniq _ now.move.hist _ ax read _ jx _ a _ (cell tx ax second).2 first second)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
