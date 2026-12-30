import IU13BMountNearDuoSheetReaderRegistered
import IU13BMountNearDuoSheetReaderRegularIssued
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
variable {Q N row : M.obj}

def CertifiedEntry (M : ZFCModel.{0}) (δ X P K N g τ η Q W packet : M.obj) :=
  ∃ row u ρ B β C L Y j l t, packet = M.ordered row (M.ordered L (M.ordered β C)) ∧
    row = M.ordered (M.ordered u B) ρ ∧ Entry M δ X P K N g τ η Q W row ∧
    Mounted M δ X P τ ρ β C B Y j l t L N g ∧
    ∃ Ω d, Ω = M.omega ∧ d = δ ∧ SupportRead M P Ω d C τ j L ρ η

theorem code_certified_entry (ok : DefaultEmpty M) {δ : M.obj} (od : M.Ordinal δ)
    (X P K N g τ η Q W row : Nat) :
    CodeWith M (fun q => CertifiedEntry M δ (q X) (q P) (q K) (q N) (q g) (q τ) (q η) (q Q) (q W) (q row)) := by
  unfold CertifiedEntry
  repeat' first
  | apply code_mounted ok od
  | apply code_support ok
  | apply code_entry ok od
  | apply CodeWith.some
  | apply CodeWith.both
  | apply TermWith.eq
  | apply param_var
  | apply param_fixed
  | apply TermWith.ordered

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


