import IU13BMountWitnessAction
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

open HullCode.Book

def UseMap (M : ZFCModel.{0}) (P n A s : M.obj) :=
  ∃ t, M.mem t P ∧ t = s ∧ ∃ m, M.mem m P ∧ m = n ∧ ∃ a, M.mem a P ∧ a = A ∧ MapInRank M P m a t

def ActionTest (M : ZFCModel.{0}) : Predicate M := fun P d b s y =>
  ∃ z, M.mem z P ∧ ∃ u, M.mem u P ∧ OrderedIn M P d z u ∧
  ∃ A, M.mem A P ∧ ∃ v, M.mem v P ∧ OrderedIn M P u A v ∧
  ∃ I, M.mem I P ∧ ∃ J, M.mem J P ∧ OrderedIn M P v I J ∧
  ∃ a, M.mem a P ∧ OrderedIn M P b z a ∧
  ∃ c, M.mem c P ∧ ∃ i, M.mem i P ∧ OrderedIn M P a c i ∧
  ∃ n, M.mem n P ∧ M.mem i n ∧ ∃ E, M.mem E P ∧
  ∃ t, M.mem t P ∧ OrderedIn M P t n E ∧ graphIn M P I c t ∧ UseMap M P n A s ∧
  ∃ D, M.mem D P ∧ ReadSet M P A D (RowWitness M P E s i) ∧ graphIn M P J D y

theorem action_adm (M : ZFCModel.{0}) : Expressible M (ActionTest M) := by
  have m : Adm M (fun P v => UseMap M P (v 13) (v 6) (v 1)) :=
    ((equal M 3 1).and (((equal M 0 13).and
      (((equal M 1 6).and (mapInRank_adm M)).some 1)).some 0)).some 3
  have w := rowWitness_adm M 14 1 12 17 (by decide) (by decide) (by decide) (by decide)
  have g := graphIn_adm_wide M 28 9 16 3 (by decide) (by decide) (by decide)
  have r := ((((member M 17 16).iff ((member M 17 6).and w)).all 17).and g).some 16
  have e := ordered_wide M 15 13 14 (by decide) (by decide) (by decide)
  have l := graphIn_adm_wide M 28 8 11 15 (by decide) (by decide) (by decide)
  have t := ((member M 12 13).and (((e.and (l.and (m.and r))).some 15).some 14)).some 13
  have h := ordered_wide M 10 11 12 (by decide) (by decide) (by decide)
  have b := ordered_wide M 0 4 10 (by decide) (by decide) (by decide)
  have a := (b.and (((h.and t).some 12).some 11)).some 10
  have j := ordered_wide M 7 8 9 (by decide) (by decide) (by decide)
  have u := ordered_wide M 5 6 7 (by decide) (by decide) (by decide)
  have d := ordered_wide M 2 4 5 (by decide) (by decide) (by decide)
  exact ((d.and (((u.and (((j.and a).some 9).some 8)).some 7).some 6)).some 5).some 4
end Calculus
end IU13B1.Neeman
