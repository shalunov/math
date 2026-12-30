import IU13BMountNearDuoSheetReaderMapped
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

theorem inherited (m : AtCut e₁ d r₁.u R Z P f)
    (turn : Turn p₀ h₀ r₁) (tape : M.mem p₀.book.Tape Z)
    (step : Continued p₀ I₀ E₀ h₀ r₁ f P w flag want b y r₂)
    (iw : M.mem i M.omega) (entry : M.atPair (M.app p₀.book.Tape h₀) i (Loom.packet r₃)) :
    M.atPair (M.app (M.app f p₀.book.Tape) y) i (Loom.packet (moved M f r₃)) := by
  have hm := (p₀.scheme.mount.tape.2 _ turn.hist).2
  obtain ⟨hx,tx⟩ := cell m.source tape hm
  have px := (cell m.source tx entry).2
  have val : Val M (M.app f p₀.book.Tape) (M.app f h₀) (M.app f (M.app p₀.book.Tape h₀)) :=
    (transport_local (val_code 0 1 2) m.arrow m.source m.target 2
      (push p₀.book.Tape (fun _ => h₀)) tx (fun j _ => push_read tape (fun _ => hx) j)).mp
      (val_pair p₀.scheme.mount.tape hm)
  have row := image_entry m.arrow m.source m.target tx entry
  rw [(m.nat iw).2,packet_image m.arrow m.source m.target px] at row
  apply step.prior.extended
  rw [val.read]
  exact row
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
