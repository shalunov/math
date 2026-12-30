import IU13BMountWitnessExpress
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
def PayloadTest (N : ZFCModel.{0}) (U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q w A η i α τ Low H Small Vt : N.obj) : Prop :=
  ∃ n, N.mem n U ∧ ∃ B, N.mem B U ∧ ∃ b, N.mem b U ∧
  Strata N U δ η i α τ Low H Small Vt ∧ n = N.succ q ∧ b = N.ordered n B ∧
  w = N.ordered τ b ∧ Body N U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q n A τ B H Low Small Vt

theorem PayloadTest_code (δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q w A η i α τ Low H Small Vt : Nat) :
    Scope.codesIn (fun N U r => PayloadTest N U (r δ) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five) (r Six) (r Seven) (r Par) (r Var) (r namedδ) (r Raw) (r F) (r EncName) (r q) (r w) (r A) (r η) (r i) (r α) (r τ) (r Low) (r H) (r Small) (r Vt)) :=
  changeCode (ciSome (ciSome (ciSome (ciAnd (Strata_code (δ+3) (η+3) (i+3) (α+3) (τ+3) (Low+3) (H+3) (Small+3) (Vt+3))
      (ciAnd (next_code (q+3) 2)
      (ciAnd (ciOrdered 0 2 1)
      (ciAnd (ciOrdered (w+3) (τ+3) 0)
      (Body_code (δ+3) (Ω+3) (Zero+3) (One+3) (Two+3) (Three+3) (Four+3) (Five+3) (Six+3) (Seven+3) (Par+3) (Var+3) (namedδ+3) (Raw+3) (F+3) (EncName+3) (q+3) 2 (A+3) (τ+3) 1 (H+3) (Low+3) (Small+3) (Vt+3)))))))))
    (fun _ _ _ => Iff.rfl)

def LayerTest (N : ZFCModel.{0}) (U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q w A η i α τ : N.obj) : Prop :=
  ∃ Low, N.mem Low U ∧ ∃ H, N.mem H U ∧ ∃ Small, N.mem Small U ∧ ∃ Vt, N.mem Vt U ∧

  PayloadTest N U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q w A η i α τ Low H Small Vt

theorem LayerTest_code (δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q w A η i α τ : Nat) :
    Scope.codesIn (fun N U r => LayerTest N U (r δ) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five) (r Six) (r Seven) (r Par) (r Var) (r namedδ) (r Raw) (r F) (r EncName) (r q) (r w) (r A) (r η) (r i) (r α) (r τ)) :=
  changeCode (ciSome (ciSome (ciSome (ciSome (PayloadTest_code (δ+4) (Ω+4) (Zero+4) (One+4) (Two+4) (Three+4) (Four+4) (Five+4) (Six+4) (Seven+4) (Par+4) (Var+4) (namedδ+4) (Raw+4) (F+4) (EncName+4) (q+4) (w+4) (A+4) (η+4) (i+4) (α+4) (τ+4) 3 2 1 0)))))
    (fun _ _ _ => Iff.rfl)

theorem Rows_code (δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q w A : Nat) :
    Scope.codesIn (fun N U r => Rows N U (r δ) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five) (r Six) (r Seven) (r Par) (r Var) (r namedδ) (r Raw) (r F) (r EncName) (r q) (r w) (r A)) :=
  changeCode (ciSome (ciSome (ciSome (ciSome (LayerTest_code (δ+4) (Ω+4) (Zero+4) (One+4) (Two+4) (Three+4) (Four+4) (Five+4) (Six+4) (Seven+4) (Par+4) (Var+4) (namedδ+4) (Raw+4) (F+4) (EncName+4) (q+4) (w+4) (A+4) 3 2 1 0)))))
    (fun _ _ _ => Iff.rfl)

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
