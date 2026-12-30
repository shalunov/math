import IU13BMountNearDuoSheetReaderInputBits
import IU13BMountNearDuoSheetReaderLogPrefix
import IU13BMountNearDuoSheetReaderDialogue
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

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d Z u τ₀ w₀ D K left right)

include sys
theorem RunSystem.dialogue (ok : DefaultEmpty M) (z : M.obj) :
    ∃ r, M.mem r (M.power M.omega) ∧ Dialogue M Clock K D left right z r := by
  obtain ⟨U,run⟩ := sys.log ok z
  obtain ⟨p,bits⟩ := sys.bits ok run
  obtain ⟨r,hr,odd⟩ := odd_set ok Clock p
  exact ⟨r,hr,U,p,run,bits,bits.1,fun i iw => ⟨sys.input ok run bits iw,odd i iw⟩⟩

theorem RunSystem.causal (ok : DefaultEmpty M) (iw : M.mem i M.omega)
    (bit : ∀ j, M.mem j (M.succ i) → (M.mem j z ↔ M.mem j z₁))
    (first : Dialogue M Clock K D left right z r)
    (second : Dialogue M Clock K D left right z₁ t) : M.mem i r ↔ M.mem i t := by
  obtain ⟨U,p,run,bits,read⟩ := first
  obtain ⟨V,p',run',bits',read'⟩ := second
  have nw := M.laws.infinity.1.2 _ (sys.clk.1.2 _ iw).1
  have same := sys.prefix ok iw bit run run' _ nw (at_top _ _)
  rw [← (read.2 _ iw).2,← (read'.2 _ iw).2,bits.common bits' nw same]

theorem RunSystem.replies (ok : DefaultEmpty M) :
    ∃ g, ReplyCausal M g ∧ ∀ z, M.mem z (M.power M.omega) →
      Dialogue M Clock K D left right z (M.app g z) := by
  obtain ⟨r,h⟩ := CodeWith.rel (Q := Dialogue M Clock K D left right)
    (code_dialogue ok Clock K D left right 1 0) (M.power M.omega) (M.power M.omega)
  obtain ⟨g,mg,all⟩ := select h (fun z _ => sys.dialogue ok z)
  exact ⟨g,⟨mg,fun _ iw _ _ x y bit => sys.causal ok iw bit (all _ x) (all _ y)⟩,all⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

