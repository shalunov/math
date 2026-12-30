import IU13BMountWitnessDisplay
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
def OpenLast (N : ZFCModel.{0}) (U δ Ω Zero One Two Three Four Five Six Seven Par Var z11 w A : N.obj) : Prop :=
  Split N z11 (fun namedδ z12 =>
  Split N z12 (fun Raw z13 =>
  Split N z13 (fun F z14 =>
  Split N z14 (fun EncName q =>
  Rows N U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q w A))))

theorem OpenLast_code (δ Ω Zero One Two Three Four Five Six Seven Par Var z11 w A : Nat) :
    Scope.codesIn (fun N U r => OpenLast N U (r δ) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five) (r Six) (r Seven) (r Par) (r Var) (r z11) (r w) (r A)) :=
  changeCode (split_code z11 (split_code 0 (split_code 0 (split_code 0
    (Rows_code (δ+8) (Ω+8) (Zero+8) (One+8) (Two+8) (Three+8) (Four+8) (Five+8) (Six+8) (Seven+8) (Par+8) (Var+8) 7 5 3 1 0 (w+8) (A+8)))))) (fun _ _ _ => Iff.rfl)

def OpenNext (N : ZFCModel.{0}) (U δ Ω Zero One Two Three Four Five z7 w A : N.obj) : Prop :=
  Split N z7 (fun Six z8 =>
  Split N z8 (fun Seven z9 =>
  Split N z9 (fun Par z10 =>
  Split N z10 (fun Var z11 =>
  OpenLast N U δ Ω Zero One Two Three Four Five Six Seven Par Var z11 w A))))

theorem OpenNext_code (δ Ω Zero One Two Three Four Five z7 w A : Nat) :
    Scope.codesIn (fun N U r => OpenNext N U (r δ) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five) (r z7) (r w) (r A)) :=
  changeCode (split_code z7 (split_code 0 (split_code 0 (split_code 0
    (OpenLast_code (δ+8) (Ω+8) (Zero+8) (One+8) (Two+8) (Three+8) (Four+8) (Five+8) 7 5 3 1 0 (w+8) (A+8)))))) (fun _ _ _ => Iff.rfl)

def OpenFirst (N : ZFCModel.{0}) (U δ Ω Zero One z3 w A : N.obj) : Prop :=
  Split N z3 (fun Two z4 =>
  Split N z4 (fun Three z5 =>
  Split N z5 (fun Four z6 =>
  Split N z6 (fun Five z7 =>
  OpenNext N U δ Ω Zero One Two Three Four Five z7 w A))))

theorem OpenFirst_code (δ Ω Zero One z3 w A : Nat) :
    Scope.codesIn (fun N U r => OpenFirst N U (r δ) (r Ω) (r Zero) (r One) (r z3) (r w) (r A)) :=
  changeCode (split_code z3 (split_code 0 (split_code 0 (split_code 0
    (OpenNext_code (δ+8) (Ω+8) (Zero+8) (One+8) 7 5 3 1 0 (w+8) (A+8)))))) (fun _ _ _ => Iff.rfl)

theorem query_code : EncodableQuery query :=
  changeCode (split_code 1 (split_code 1 (split_code 0 (split_code 0
    (OpenFirst_code 8 5 3 1 0 6 10))))) (fun _ _ _ => Iff.rfl)

theorem compile (a₀ : Materials M δ W θ Tower νL Pool Par) (qw : M.mem q M.omega) :
    ∃ p, AcrossRanks a₀ q p query :=
  a₀.compile_query query_code qw

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
