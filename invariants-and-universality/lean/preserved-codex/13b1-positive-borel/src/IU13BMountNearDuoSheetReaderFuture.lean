import IU13BMountNearDuoSheetReaderGround
import IU13BMountNearDuoSheetReaderLift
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
open IU16410.ZFCModel.Bank13B2 RankSets

def Future (e₁ : Equipped a₁ Tree Subtype High Cap) (E₀ f P : M.obj) :=
  Reveals M P M.empty M.omega M.two (M.app f δ) (M.app f Tower) (M.app f a₁.sats)
    (M.app f e₁.lang) (M.app f e₁.payload) (M.app f a₁.marks) (M.app f e₁.atoms.types)
    (M.app f e₁.atoms.arity) (M.app f e₁.atoms.high) (M.app f e₁.atoms.cap)
    (M.app f e₁.atoms.exceeds) (M.app f E₀)

theorem future (m : AtCut e₁ d u R Z P f)
    (o : Data p₀ I₀ E₀ Z) (st : Cut.LocalStock M Z) (dx : M.mem δ Z)
    (rz : M.mem Tower Z) (sz : M.mem a₁.sats Z) (lz : M.mem e₁.lang Z)
    (sv : RuleSeven e₁) (accept : ∀ v, M.mem v E₀ → Placed e₁ v) :
    Future e₁ E₀ f P := by
  have up := lift_reveals m.arrow m.source m.target o.d0 o.d2 o.d3 dx rz sz lz m.pay
    o.d11 m.types m.arity m.high m.cap o.d9 o.d20 (reveals_source st rz sz lz m.pay sv accept)
  obtain ⟨omega,fix⟩ := actual_selected_omega_fixed m.arrow m.source m.target o.d2
  have ew := M.laws.infinity.1.1
  have tw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ ew)
  rw [omega,fix _ ew,fix M.two tw] at up
  exact up
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
