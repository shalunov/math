import IU13BMountNearDuoCovered
import IU13BMountNearDuoProgram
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

def operand (a₀ : Materials M δ W θ Tower νL Pool Par) (q : M.obj) :=
  M.ordered M.omega (M.ordered M.empty (M.ordered M.one (M.ordered Par (M.ordered a₀.var (M.ordered (M.app W M.omega) (M.ordered (M.power a₀.PP) (M.ordered (Frame.child M) (M.ordered (Frame.masks M) (M.ordered a₀.enc (M.ordered a₀.main (q)))))))))))

def Require : Contract := fun N U δ K d a =>
  Split N K (fun Ω l1 =>
  Split N l1 (fun Zero l2 =>
  Split N l2 (fun One l3 =>
  Split N l3 (fun Par l4 =>
  Split N l4 (fun Var l5 =>
  Split N l5 (fun Stamp l6 =>
  Split N l6 (fun PowerP l7 =>
  Split N l7 (fun Child l8 =>
  Split N l8 (fun Masks l9 =>
  Split N l9 (fun EncName l10 =>
  Split N l10 (fun namedδ q =>
  Covered N U δ Ω Zero One Par Var Stamp PowerP Child Masks EncName namedδ q d a)))))))))))

theorem require_code : Coded Require :=
  Scope.changeCode (split_code 1 (split_code 0 (split_code 0 (split_code 0 (split_code 0 (split_code 0 (split_code 0 (split_code 0 (split_code 0 (split_code 0 (split_code 0 
    (covered_code 22 21 19 17 15 13 11 9 7 5 3 1 0 24 25))))))))))))
    (fun _ _ _ => Iff.rfl)

theorem require_iff (a₀ : Materials M δ W θ Tower νL Pool Par) :
    Require M U δ (operand a₀ q) d a ↔
    Covered M U δ M.omega M.empty M.one Par a₀.var (M.app W M.omega) (M.power a₀.PP) (Frame.child M) (Frame.masks M) a₀.enc a₀.main q d a := by
  simp only [Require,operand,split_iff]

end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
