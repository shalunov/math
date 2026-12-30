import IU13BMountNearDuoSheetReaderCert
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

theorem image_cert (m : AtCut e₁ d r₁.u R Z P f)
    (marks : M.mem a₁.marks Z) (turn : Turn p₀ h₀ r₁)
    (keep : Keeps M (M.app p₀.book.Tape h₀) (M.app (M.app f p₀.book.Tape) y) r₁.n f)
    (ledger : GroundLedger p₀ h₀ r₁.n) (hi : M.mem i r₁.n) (slot : Stored p₀ h₀ i r₃) :
    ImageCert e₁ f r₃.k r₃.w := by
  obtain ⟨v,row,cert⟩ := ledger _ hi
  obtain rfl := slot.unique turn row
  have fixed := (keep _ hi _ slot.saved).1
  have wt := (m.arrow.mem_iff (m.source _ m.types _ slot.lower) m.types).mpr slot.lower
  have ar := image_entry m.arrow m.source m.target m.arity cert.arity
  have high := image_entry m.arrow m.source m.target m.high cert.high
  have cap := image_entry m.arrow m.source m.target m.cap cert.cap
  have sw := M.laws.infinity.1.2 _ slot.arity
  rw [fixed] at wt
  rw [fixed,(m.nat (M.laws.infinity.1.2 _ sw)).2] at ar
  rw [fixed,(m.nat sw).2] at high cap
  exact ⟨wt,ar,high,cap,blank_image m marks slot.lower fixed cert.blank⟩

theorem image_ledger (m : AtCut e₁ d r₁.u R Z P f)
    (marks : M.mem a₁.marks Z) (turn : Turn p₀ h₀ r₁)
    (ledger : GroundLedger p₀ h₀ r₁.n) (last : ImageCert e₁ f r₁.k w)
    (step : Grows p₀ I₀ E₀ h₀ r₁ f P d ξ w flag want b y r₂ k₀) :
    ImageLedger p₀ f y r₂.n := by
  intro i hi
  rw [step.step.date] at hi
  rcases (M.mem_succ _ _).mp hi with old|rfl
  · obtain ⟨r,slot⟩ := old_cell turn old
    exact ⟨shiftOld M f r,(step.fixed _ old _ slot.saved).2,
      image_cert (r₃ := r) m marks turn step.fixed ledger old slot⟩
  exact ⟨NativeGstar.withRaw (shiftAnswer M f r₁ w) b,step.step.prior.last,last⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
