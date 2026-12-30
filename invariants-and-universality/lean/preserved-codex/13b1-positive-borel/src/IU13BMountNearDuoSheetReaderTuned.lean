import IU13BMountNearDuoSheetReaderChecking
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
def tuning (a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty) (q : M.obj) :=
  (M.ordered M.omega (M.ordered M.empty (M.ordered M.one (M.ordered a₁.var (M.ordered (M.app W M.omega) (M.ordered (M.power a₁.PP) (M.ordered (Frame.child M) (M.ordered (Frame.masks M) (M.ordered a₁.enc (M.ordered a₁.main (M.ordered q (M.succ q))))))))))))

def run_test : TwinQuery := fun N U δ d K A y =>
  Split N K (fun Ω z1 =>
  Split N z1 (fun Zero z2 =>
  Split N z2 (fun One z3 =>
  Split N z3 (fun Var z4 =>
  Split N z4 (fun Stamp z5 =>
  Split N z5 (fun PowerP z6 =>
  Split N z6 (fun Child z7 =>
  Split N z7 (fun Masks z8 =>
  Split N z8 (fun EncName z9 =>
  Split N z9 (fun namedδ z10 =>
  Split N z10 (fun q n =>
  Checking N U δ d Ω Zero One Var Stamp PowerP Child Masks EncName namedδ q n A y)))))))))))

theorem run_test_iff :
    run_test M U δ d (tuning a₁ q) A y ↔
      Checking M U δ d M.omega M.empty M.one a₁.var (M.app W M.omega) (M.power a₁.PP) (Frame.child M) (Frame.masks M) a₁.enc a₁.main q (M.succ q) A y := by
  simp only [run_test,tuning,split_iff]

theorem run_test_code : TwinCoded run_test :=
  Scope.changeCode (split_code 2 (split_code 0 (split_code 0 (split_code 0 (split_code 0 (split_code 0 (split_code 0 (split_code 0 (split_code 0 (split_code 0 (split_code 0 
    (checking_code 22 23 21 19 17 15 13 11 9 7 5 3 1 0 25 26)))))))))))) (fun _ _ _ => Iff.rfl)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
