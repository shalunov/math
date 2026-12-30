import IU13BMountWitnessScreen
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

open IU13B2.Dyadic.InternalTree
variable {X P : M.obj}

def Required (N : ZFCModel.{0}) (X R A u : N.obj) :=
  ∀ v, N.mem v X → N.mem v R → graphIn N X A v u

theorem dispatch (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (rm : M.mem R X) (am : M.mem A X) (um : M.mem u X)
    (law : ∀ v, M.mem v R → M.atPair A v u) (wt : M.mem w (M.app f R)) :
    M.atPair (M.app f A) w (M.app f u) := by
  have test₀ : Adm M (fun Z v => Required M Z (v 1) (v 2) (v 3)) :=
    ((Emb.member M 0 1).imp (graphIn_adm_wide M 4 2 0 3
      (by decide) (by decide) (by decide))).all 0
  have ground : Required M X R A u :=
    fun _ vx vr => (graphIn_iff tx am vx um).mpr (law _ vr)
  let row := fun i : Nat => if i = 1 then R else A
  have low i (_ : i < 3) : M.mem (row i) X := by
    unfold row
    split <;> assumption
  have upper : Required M P (M.app f R) (M.app f A) (M.app f u) :=
    (elementary_transfer_parameters el test₀ 3 row um low).mp ground
  have wp := tp _ (el.1.2 _ rm).1 _ wt
  exact (graphIn_iff tp (el.1.2 _ am).1 wp (el.1.2 _ um).1).mp (upper _ wp wt)

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
