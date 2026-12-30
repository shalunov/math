import IU13BMountNearLevels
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
open Face
def StackBody (N : ZFCModel.{0}) (U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q Small t Vt B A k l : N.obj) :=
  ∃ L, N.mem L U ∧ ∃ η, N.mem η U ∧ ∃ p, N.mem p L ∧ ∃ S, N.mem S U ∧ ∃ C, N.mem C U ∧
  LowerUniverse N U L η ∧ Valid N U L Small Ω Zero One p ∧
  Contains N L Small Zero One p q A ∧
  Listed N L Small Zero One p k ∧ (∃ β, N.mem β L ∧ η = N.succ β ∧ ReadValue N L Small Zero One p l β) ∧
  RankedRows N U L Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw F EncName q p S t Vt C B

theorem stack_body_code (δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q Small t Vt B A k l : Nat) :
    Scope.codesIn (fun N U r => StackBody N U (r δ) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five)
      (r Six) (r Seven) (r Par) (r Var) (r namedδ) (r Raw) (r F) (r EncName) (r q) (r Small) (r t) (r Vt) (r B) (r A) (r k) (r l)) :=
  Scope.changeCode (Scope.ciSome (Scope.ciSome (Scope.ciBex 1 (Scope.ciSome (Scope.ciSome
    (Scope.ciAnd (LowerUniverse_code 4 3)
    (Scope.ciAnd (Valid_code 4 (Small+5) (Ω+5) (Zero+5) (One+5) 2)
    (Scope.ciAnd (contains_code 4 (Small+5) (Zero+5) (One+5) 2 (q+5) (A+5))
    (Scope.ciAnd (listed_code 4 (Small+5) (Zero+5) (One+5) 2 (k+5))
    (Scope.ciAnd (Scope.ciBex 4 (Scope.ciAnd (next_code 0 4) (Scope.value_code 5 (Small+6) (Zero+6) (One+6) 3 (l+6) 0)))
    (RankedRows_code 4 (Small+5) (Ω+5) (Zero+5) (One+5) (Two+5) (Three+5) (Four+5) (Five+5)
      (Six+5) (Seven+5) (Par+5) (Var+5) (namedδ+5) (δ+5) (Raw+5) (F+5) (EncName+5)
      (q+5) 2 1 (t+5) (Vt+5) 0 (B+5)))))))))))) (fun _ _ _ => Iff.rfl)
def Rows (N : ZFCModel.{0}) (U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName k w A : N.obj) :=
  Split N w (fun d term => Split N term (fun q B =>
    ∃ l, N.mem l Ω ∧ ∃ α, N.mem α δ ∧ ∃ Small, N.mem Small U ∧ ∃ Vt, N.mem Vt U ∧
    l = N.succ k ∧ q = N.succ l ∧ SmallRanks N U δ α d Small Vt ∧
    StackBody N U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q Small d Vt B A k l))

theorem rows_code (δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName k w A : Nat) :
    Scope.codesIn (fun N U r => Rows N U (r δ) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five)
      (r Six) (r Seven) (r Par) (r Var) (r namedδ) (r Raw) (r F) (r EncName) (r k) (r w) (r A)) :=
  Scope.changeCode (split_code w (split_code 0 (Scope.ciBex (Ω+4) (Scope.ciBex (δ+5)
    (Scope.ciSome (Scope.ciSome (Scope.ciAnd (next_code (k+8) 3) (Scope.ciAnd (next_code 3 5)
    (Scope.ciAnd (small_code (δ+8) 2 7 1 0)
    (stack_body_code (δ+8) (Ω+8) (Zero+8) (One+8) (Two+8) (Three+8) (Four+8) (Five+8)
      (Six+8) (Seven+8) (Par+8) (Var+8) (namedδ+8) (Raw+8) (F+8) (EncName+8) 5 1 7 0 4 (A+8) (k+8) 3)))))))))) 
    (fun _ _ _ => Iff.rfl)


end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
