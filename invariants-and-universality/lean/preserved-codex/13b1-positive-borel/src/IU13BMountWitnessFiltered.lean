import IU13BMountWitnessDispatch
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

theorem pass_filter (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (rm : M.mem R X) (bm : M.mem B X) (am : M.mem A X) (um : M.mem u X)
    (pm : M.mem p X) (law : ∀ v, M.mem v R → M.mem p (M.app B v) → M.atPair A v u)
    (map : M.Map B T C) (hit : M.mem w (M.app f R)) (xb : M.mem x P)
    (wb : M.atPair (M.app f B) w x) (px : M.mem (M.app f p) x) :
    M.atPair (M.app f A) w (M.app f u) := by
  have valid : Adm M (fun Z v => PayloadRule M Z (v 2) (v 3) (v 4) (v 5) (v 6)) :=
    ((Emb.member M 0 2).imp ((graphIn_adm_wide M 7 3 0 1 (by decide) (by decide) (by decide)).imp
      ((Emb.member M 6 1).imp (graphIn_adm_wide M 7 4 0 5 (by decide) (by decide) (by decide))))
      |>.all 1 |>.all 0)
  have guard : PayloadRule M X R B A u p := by
    intro v vx b bx vr vb pb
    have eq := map_at map ((graphIn_iff tx bm vx bx).mp vb)
    exact (graphIn_iff tx am vx um).mpr (law _ vr (eq.symm ▸ pb))
  let row := fun i : Nat => if i = 2 then R else if i = 3 then B else if i = 4 then A else u
  have small i (_ : i < 6) : M.mem (row i) X := by
    unfold row
    split
    · exact rm
    split
    · exact bm
    split <;> assumption
  have up : PayloadRule M P (M.app f R) (M.app f B) (M.app f A) (M.app f u) (M.app f p) :=
    (elementary_transfer_parameters el valid 6 row pm small).mp guard
  have wp := tp _ (el.1.2 _ rm).1 _ hit
  exact (graphIn_iff tp (el.1.2 _ am).1 wp (el.1.2 _ um).1).mp
    (up _ wp _ xb hit ((graphIn_iff tp (el.1.2 _ bm).1 wp xb).mpr wb) px)

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
