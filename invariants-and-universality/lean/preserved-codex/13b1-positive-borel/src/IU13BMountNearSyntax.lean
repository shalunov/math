import IU13BMountNearBody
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
def Rows (N : ZFCModel.{0}) (U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q w A : N.obj) : Prop :=
  Split N w (fun Small part => Split N part (fun t rest => Split N rest (fun Vt B =>
  Body N U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q Small t Vt B A)))

theorem rows_code (δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q w A : Nat) :
    Scope.codesIn (fun N U r => Rows N U (r δ) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five)
      (r Six) (r Seven) (r Par) (r Var) (r namedδ) (r Raw) (r F) (r EncName) (r q) (r w) (r A)) :=
  Scope.changeCode (split_code w (split_code 0 (split_code 0
    (body_code (δ+6) (Ω+6) (Zero+6) (One+6) (Two+6) (Three+6) (Four+6) (Five+6)
      (Six+6) (Seven+6) (Par+6) (Var+6) (namedδ+6) (Raw+6) (F+6) (EncName+6) (q+6) 5 3 1 0 (A+6)))))
    (fun _ _ _ => Iff.rfl)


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

def OpenLast (N : ZFCModel.{0}) (U δ Ω Zero One Two Three Four Five Six Seven Par Var z11 w A : N.obj) : Prop :=
  Split N z11 (fun namedδ z12 =>
  Split N z12 (fun Raw z13 =>
  Split N z13 (fun F z14 =>
  Split N z14 (fun EncName q =>
  Rows N U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q w A))))

theorem OpenLast_code (δ Ω Zero One Two Three Four Five Six Seven Par Var z11 w A : Nat) :
    Scope.codesIn (fun N U r => OpenLast N U (r δ) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five) (r Six) (r Seven) (r Par) (r Var) (r z11) (r w) (r A)) :=
  Scope.changeCode (split_code z11 (split_code 0 (split_code 0 (split_code 0
    (rows_code (δ+8) (Ω+8) (Zero+8) (One+8) (Two+8) (Three+8) (Four+8) (Five+8) (Six+8) (Seven+8) (Par+8) (Var+8) 7 5 3 1 0 (w+8) (A+8)))))) (fun _ _ _ => Iff.rfl)

def OpenNext (N : ZFCModel.{0}) (U δ Ω Zero One Two Three Four Five z7 w A : N.obj) : Prop :=
  Split N z7 (fun Six z8 =>
  Split N z8 (fun Seven z9 =>
  Split N z9 (fun Par z10 =>
  Split N z10 (fun Var z11 =>
  OpenLast N U δ Ω Zero One Two Three Four Five Six Seven Par Var z11 w A))))

theorem OpenNext_code (δ Ω Zero One Two Three Four Five z7 w A : Nat) :
    Scope.codesIn (fun N U r => OpenNext N U (r δ) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five) (r z7) (r w) (r A)) :=
  Scope.changeCode (split_code z7 (split_code 0 (split_code 0 (split_code 0
    (OpenLast_code (δ+8) (Ω+8) (Zero+8) (One+8) (Two+8) (Three+8) (Four+8) (Five+8) 7 5 3 1 0 (w+8) (A+8)))))) (fun _ _ _ => Iff.rfl)

def OpenFirst (N : ZFCModel.{0}) (U δ Ω Zero One z3 w A : N.obj) : Prop :=
  Split N z3 (fun Two z4 =>
  Split N z4 (fun Three z5 =>
  Split N z5 (fun Four z6 =>
  Split N z6 (fun Five z7 =>
  OpenNext N U δ Ω Zero One Two Three Four Five z7 w A))))

theorem OpenFirst_code (δ Ω Zero One z3 w A : Nat) :
    Scope.codesIn (fun N U r => OpenFirst N U (r δ) (r Ω) (r Zero) (r One) (r z3) (r w) (r A)) :=
  Scope.changeCode (split_code z3 (split_code 0 (split_code 0 (split_code 0
    (OpenNext_code (δ+8) (Ω+8) (Zero+8) (One+8) 7 5 3 1 0 (w+8) (A+8)))))) (fun _ _ _ => Iff.rfl)

theorem query_code : EncodableQuery query :=
  Scope.changeCode (split_code 1 (split_code 1 (split_code 0 (split_code 0
    (OpenFirst_code 8 5 3 1 0 6 10))))) (fun _ _ _ => Iff.rfl)

theorem compile (a₀ : Materials M δ W θ Tower νL Pool Par) (qw : M.mem q M.omega) :
    ∃ p, AcrossCovers a₀ q p query :=
  a₀.compile_cover query_code qw


end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
