import IU13BMountWitnessHeight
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
def Strata (N : ZFCModel.{0}) (U δ η i α τ Low H Small Vt : N.obj) : Prop :=
  
  N.Ordinal η ∧ N.mem δ η ∧ i = N.succ η ∧ N.mem α δ ∧ RankInaccessibleAt N U α ∧
  N.mem τ α ∧ WideRank N U η Low ∧ WideRank N U i H ∧
  WideRank N U α Small ∧ WideRank N U τ Vt

theorem Strata_code (δ η i α τ Low H Small Vt : Nat) :
    Scope.codesIn (fun N U r => Strata N U (r δ) (r η) (r i) (r α) (r τ) (r Low) (r H) (r Small) (r Vt)) :=
  changeCode (ciAnd (ordinal_code η)
      (ciAnd (ciMem δ η)
      (ciAnd (next_code η i)
      (ciAnd (ciMem α δ)
      (ciAnd (native_rank_inaccessible_code α)
      (ciAnd (ciMem τ α)
      (ciAnd (wide_code η Low)
      (ciAnd (wide_code i H)
      (ciAnd (wide_code α Small)
      (wide_code τ Vt))))))))))
    (fun _ _ _ => Iff.rfl)

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
