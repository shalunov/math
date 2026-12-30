import IU13BMountNearDuoSheetReaderRegisterRow
import IU13BMountNearDuoSheetReaderMounted
import IU13BMountNearDuoSheetReaderPairCode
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

def Entry (M : ZFCModel.{0}) (δ X P K N g τ η Q W row : M.obj) :=
  ∃ ρ β C B Y j l t L E F H S T R G k,
    row = (M.ordered (M.ordered (M.ordered (M.ordered (M.ordered (M.ordered (M.ordered (M.ordered (M.ordered (M.ordered k G) T) S) H) F) E) t) l) B) ρ) ∧
    M.mem τ η ∧ M.mem η ρ ∧ Mounted M δ X P τ ρ β C B Y j l t L N g ∧
    Registration M C P j τ ρ E F H S ∧
    M.mem E K ∧ M.mem F K ∧ M.mem H K ∧ M.mem S K ∧
    Carrier M Q τ ρ E F T R W G ∧ Constants M Q τ G M.omega W k ∧
    (∀ x, M.mem x Q → M.app k x = M.app g x)

theorem code_entry (ok : DefaultEmpty M) {δ : M.obj} (od : M.Ordinal δ)
    (X P K N g τ η Q W row : Nat) :
    CodeWith M (fun q => Entry M δ (q X) (q P) (q K) (q N) (q g) (q τ) (q η) (q Q) (q W) (q row)) := by
  unfold Entry
  repeat' first
  | apply code_mounted ok od
  | apply code_registration ok
  | apply code_carrier ok
  | apply code_omega_constants ok
  | apply CodeWith.some
  | apply CodeWith.both
  | apply TermWith.mem
  | apply TermWith.eq
  | apply param_var
  | apply TermWith.ordered
  all_goals playcode ok

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
