import IU13BMountWitnessInnerRow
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
theorem Body_code (δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q n A τ B H Low Small Vt : Nat) :
    Scope.codesIn (fun N U r => Body N U (r δ) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five) (r Six) (r Seven) (r Par) (r Var) (r namedδ) (r Raw) (r F) (r EncName) (r q) (r n) (r A) (r τ) (r B) (r H) (r Low) (r Small) (r Vt)) :=
  changeCode (ciSome (ciSome (ciSome (ciSome (ciSome (ciAnd (ciMem 4 (Low+5))
      (ciAnd (Valid_code (Low+5) (Small+5) (Ω+5) (Zero+5) (One+5) 4)
      (ciAnd (bundle_code (Low+5) (Small+5) (Ω+5) (Zero+5) (One+5) 4 0)
      (ciAnd (spell_code (q+5) (n+5) (Low+5) 0 (A+5) 1 (A+5))
      (inside_code (H+5) (Low+5) (Small+5) (Ω+5) (Zero+5) (One+5) (Two+5) (Three+5) (Four+5) (Five+5) (Six+5) (Seven+5) (Par+5) (Var+5) (namedδ+5) (δ+5) (Raw+5) (F+5) (EncName+5) (n+5) 4 3 (τ+5) (Vt+5) 2 (B+5)))))))))))
    (fun _ _ _ => Iff.rfl)

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
