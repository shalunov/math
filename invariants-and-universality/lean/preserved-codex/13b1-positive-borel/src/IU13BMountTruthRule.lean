import IU13BMountTruthSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace Calculus
open HullCode
variable {f h b c d t' I' T' : M.obj}

def TruthRule (M : ZFCModel.{0}) : Predicate M := fun P p b s y =>
  ∃ S, M.mem S P ∧ ∃ a, M.mem a P ∧ OrderedIn M P p S a ∧
  ∃ z, M.mem z P ∧ ∃ w, M.mem w P ∧ OrderedIn M P a z w ∧
  ∃ n, M.mem n P ∧ ∃ V, M.mem V P ∧ graphIn M P S n V ∧
  ∃ E, M.mem E P ∧ OrderedIn M P y n E ∧ SubIn M P E V ∧
  ∃ c, M.mem c P ∧ OrderedIn M P b n c ∧
  ∃ i, M.mem i P ∧ ∃ d, M.mem d P ∧ OrderedIn M P c i d ∧
  ∃ j, M.mem j P ∧ ∃ h, M.mem h P ∧ OrderedIn M P d j h ∧
    InternalStep M P z w n V i j h s E

theorem truth_adm (M : ZFCModel.{0}) : Expressible M (TruthRule M) := by
  have dh := ordered_wide M 15 11 12 (by decide) (by decide) (by decide)
  have ci := ordered_wide M 14 10 15 (by decide) (by decide) (by decide)
  have bn := ordered_wide M 0 8 14 (by decide) (by decide) (by decide)
  have yn := ordered_wide M 3 8 13 (by decide) (by decide) (by decide)
  have e := ((member M 18 13).imp (member M 18 9)).all 18
  have g := graphIn_adm_wide M 24 4 8 9 (by decide) (by decide) (by decide)
  have az := ordered_wide M 7 5 6 (by decide) (by decide) (by decide)
  have ps := ordered_wide M 2 4 7 (by decide) (by decide) (by decide)
  have l := ((dh.and (step_adm M)).some 12).some 11
  have r := ((ci.and l).some 15).some 10
  have z := (yn.and (e.and ((bn.and r).some 14))).some 13
  have u := ((g.and z).some 9).some 8
  have t := ((az.and u).some 6).some 5
  exact ((ps.and t).some 7).some 4
end Calculus
end IU13B1.Neeman
