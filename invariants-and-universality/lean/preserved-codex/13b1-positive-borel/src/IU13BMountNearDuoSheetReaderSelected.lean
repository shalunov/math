import IU13BMountNearDuoSheetReaderApply
import IU13BMountNearDuoSheetReaderLedger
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

def SelectedCross (p₀ : Policy e₁ Clock νH) (h₀ : M.obj) (r₁ : Loom.GStarRound M)
    (f P w b y : M.obj) (r₂ : Loom.GStarRound M) :=
  r₂.k ≠ M.empty →
  ∃ r : Loom.GStarRound M,
    ((r₂.l = r₁.n ∧ r = NativeGstar.withRaw (shiftAnswer M f r₁ w) b) ∨
     (M.mem r₂.l r₁.n ∧ ∃ v, Stored p₀ h₀ r₂.l v ∧ r = shiftOld M f v)) ∧
    M.atPair (M.app (M.app f p₀.book.Tape) y) r₂.l (Loom.packet r) ∧
    Loom.GStarPred M r₂.k r.k r₂.t r.t ∧
    M.atPair (M.app f e₁.atoms.exceeds) r₂.u r.w ∧
    M.app (M.app (M.app f p₀.book.Inputs) y) r₂.l = r.x ∧
    ImageCert e₁ f r.k r.w ∧ OnImage e₁ f P r₂ r

theorem selected_cross (m : AtCut e₁ d r₁.u R Z P f) (turn : Turn p₀ h₀ r₁)
    (marks : M.mem a₁.marks Z) (power : M.mem (M.power a₁.codes) Z)
    (law : Future e₁ E₀ f P) (ledger : GroundLedger p₀ h₀ r₁.n) (last : ImageCert e₁ f r₁.k w)
    (step : Grows p₀ I₀ E₀ h₀ r₁ f P d ξ w flag want b y r₂ k₀) :
    SelectedCross p₀ h₀ r₁ f P w b y r₂ := by
  intro nz
  obtain ⟨r,kind,row,pred,edge,bit⟩ := step.ref nz
  have cert : ImageCert e₁ f r.k r.w := by
    rcases kind with ⟨_,rfl⟩|⟨hi,v,slot,rfl⟩
    · exact last
    exact image_cert (r₃ := v) m marks turn step.fixed ledger hi slot
  exact ⟨r,kind,row,pred,edge,bit,cert,on_image m marks power law step.step.next cert pred edge⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
