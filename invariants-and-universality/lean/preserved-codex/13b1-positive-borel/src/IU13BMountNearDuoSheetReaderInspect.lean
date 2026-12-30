import IU13BMountNearDuoSheetReaderLast
import IU13BMountNearDuoSheetReaderShape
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

def References (p₀ : Policy e₁ Clock νH) (h₀ : M.obj) (r₁ : Loom.GStarRound M)
    (f w b y : M.obj) (r₂ : Loom.GStarRound M) :=
  r₂.k ≠ M.empty →
  (r₂.l = r₁.n ∧ Loom.GStarPred M r₂.k r₁.k r₂.t r₁.t ∧
    M.atPair (M.app f e₁.atoms.exceeds) r₂.u w ∧
    M.app (M.app (M.app f p₀.book.Inputs) y) r₂.l = b) ∨
  (M.mem r₂.l r₁.n ∧ ∃ r : Loom.GStarRound M, Stored p₀ h₀ r₂.l r ∧
    M.atPair (M.app (M.app f p₀.book.Tape) y) r₂.l (Loom.packet (remap M f r)) ∧
    Loom.GStarPred M r₂.k r.k r₂.t r.t ∧
    M.atPair (M.app f e₁.atoms.exceeds) r₂.u (M.app f r.w) ∧
    M.app (M.app (M.app f p₀.book.Inputs) y) r₂.l = r.x)

theorem references (m : AtCut e₁ d r₁.u R Z P f) (turn : Turn p₀ h₀ r₁)
    (o : Data p₀ I₀ E₀ Z) (tape : M.mem p₀.book.Tape Z)
    (step : Continued p₀ I₀ E₀ h₀ r₁ f P w flag want b y r₂) :
    References p₀ h₀ r₁ f w b y r₂ := by
  intro nz
  rcases where_previous step nz with old | last
  · obtain ⟨r,slot⟩ := old_cell turn old
    have row := inherited m turn tape step step.next.pointer slot.saved
    rw [slot.shape m] at row
    exact .inr ⟨old,r,slot,row,(referenced m.arrow m.source m.target o tape step.next nz row).2⟩
  exact .inl ⟨last,last_reference m o tape step nz last⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
