import IU13BMountWitnessBox
import IU13BMountWitnessSplit
import IU13BMountWitnessRanks
import IU13BMountWitnessStable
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
def Inside (N : ZFCModel.{0}) (H Low Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw F EncName q e S t Vt C B : N.obj) : Prop :=
  N.isTrans H ∧ (N.mem Low H ∧
    N.mem Small H ∧
    N.mem Ω H ∧
    N.mem Zero H ∧
    N.mem One H ∧
    N.mem Two H ∧
    N.mem Three H ∧
    N.mem Four H ∧
    N.mem Five H ∧
    N.mem Six H ∧
    N.mem Seven H ∧
    N.mem Par H ∧
    N.mem Var H ∧
    N.mem namedδ H ∧
    N.mem δ H ∧
    N.mem Raw H ∧
    N.mem F H ∧
    N.mem EncName H ∧
    N.mem q H ∧
    N.mem e H ∧
    N.mem S H ∧
    N.mem t H ∧
    N.mem Vt H ∧
    N.mem C H ∧
    N.mem B H) ∧
  RankedRows N H Low Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw F EncName q e S t Vt C B

theorem trans_code (H : Nat) : Scope.codesIn (fun N _ r => N.isTrans (r H)) :=
  changeCode (ciBall H (ciBall 0 (ciMem 0 (H+2)))) (fun _ _ _ => Iff.rfl)

def Body (N : ZFCModel.{0}) (U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q n A τ B H Low Small Vt : N.obj) : Prop :=
  ∃ p, N.mem p U ∧ ∃ S, N.mem S U ∧ ∃ C, N.mem C U ∧ ∃ s, N.mem s U ∧
  ∃ f, N.mem f U ∧
  N.mem p Low ∧ Valid N H Low Small Ω Zero One p ∧ Bundle N Low Small Ω Zero One p f ∧
  Spell N q n Low f A s A ∧
  Inside N H Low Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw F EncName n p S τ Vt C B

def Rows (N : ZFCModel.{0}) (U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q w A : N.obj) : Prop :=
  ∃ η, N.mem η U ∧ ∃ i, N.mem i U ∧ ∃ α, N.mem α U ∧ ∃ τ, N.mem τ U ∧
  ∃ Low, N.mem Low U ∧ ∃ H, N.mem H U ∧ ∃ Small, N.mem Small U ∧ ∃ Vt, N.mem Vt U ∧
  ∃ n, N.mem n U ∧ ∃ B, N.mem B U ∧ ∃ b, N.mem b U ∧
  Strata N U δ η i α τ Low H Small Vt ∧ n = N.succ q ∧ b = N.ordered n B ∧
  w = N.ordered τ b ∧ Body N U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q n A τ B H Low Small Vt

def query : LocalQuery := fun N U δ z A =>
  Split N z (fun K w =>
  Split N K (fun Ω z1 =>
  Split N z1 (fun Zero z2 =>
  Split N z2 (fun One z3 =>
  Split N z3 (fun Two z4 =>
  Split N z4 (fun Three z5 =>
  Split N z5 (fun Four z6 =>
  Split N z6 (fun Five z7 =>
  Split N z7 (fun Six z8 =>
  Split N z8 (fun Seven z9 =>
  Split N z9 (fun Par z10 =>
  Split N z10 (fun Var z11 =>
  Split N z11 (fun namedδ z12 =>
  Split N z12 (fun Raw z13 =>
  Split N z13 (fun F z14 =>
  Split N z14 (fun EncName q =>
  Rows N U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q w A))))))))))))))))


theorem query_iff :
    query M U δ (M.ordered (key a₀ q) w) A ↔
      Rows M U δ M.omega M.empty M.one M.two (tag M 3) (tag M 4) (tag M 5) (tag M 6) (tag M 7) Par a₀.var a₀.main a₀.rawStock a₀.F a₀.enc q w A := by
  simp only [query,key,split_iff]

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
