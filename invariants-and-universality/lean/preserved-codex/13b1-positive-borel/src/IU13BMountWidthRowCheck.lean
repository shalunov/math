import IU13BMountNearDuoSheetReaderWideLocal
import IU13BMountSeparation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
open IU16410.ZFCModel.Bank13B2 IU13B1.RankClock
namespace Derived
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c δ W' : M.obj}
set_option maxHeartbeats 20000000
def RowCheck (M : ZFCModel.{0}) (p : Shape) (X a i : M.obj) :=
  ∃ S, M.mem S X ∧ ∃ U, M.mem U X ∧ OrderedIn M X a S U ∧
  ∃ r, M.mem r X ∧ ∃ s, M.mem s X ∧ ∃ t, M.mem t X ∧ ∃ b, M.mem b X ∧
    OrderedIn M X b r s ∧ OrderedIn M X i b t ∧ p.inside M X S U (Neeman.triple M r s t)

theorem row_check_adm (M : ZFCModel.{0}) (p : Shape) :
    Adm M (fun X v => RowCheck M p X (v 2) (v 4)) := by
  have a := ordered_test M 2 5 6 (by decide) (by decide) (by decide)
  have r := ordered_test M 3 0 1 (by decide) (by decide) (by decide)
  have s := ordered_test M 4 3 2 (by decide) (by decide) (by decide)
  have u := p.adm M 5 6 (by decide) (by decide)
  have test := (((r.and (s.and u)).some 3).some 2 |>.some 1).some 0
  refine (((a.and test).some 6).some 5).congr ?_
  intro X v
  simp (disch := decide) only [RowCheck,slots,Function.update_self,Function.update_of_ne]
end Derived
end IU13B1.Neeman
