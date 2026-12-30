import IU13BMountCodeInside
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

namespace HullCode
variable {f h b c d t' v' w' I' : M.obj}

theorem checked_adm (M : ZFCModel.{0}) :
    Adm M (fun P s => CheckedIn M P (s 3) (s 5) (s 9)) := by
  have a := graphIn_adm_wide M 15 4 10 11 (by decide) (by decide) (by decide)
  have b := graphIn_adm_wide M 15 9 11 12 (by decide) (by decide) (by decide)
  have c := graphIn_adm_wide M 15 6 10 12 (by decide) (by decide) (by decide)
  have u := ((a.imp ((b.and c).some 12)).all 11).all 10
  have v := ((c.imp ((a.and b).some 11)).all 12).all 10
  have z := ordered_test M 0 2 4 (by decide) (by decide) (by decide)
  have w := ordered_test M 7 2 6 (by decide) (by decide) (by decide)
  have t := graphIn_adm_wide M 15 5 7 1 (by decide) (by decide) (by decide)
  have d := graphIn_adm_wide M 15 9 0 1 (by decide) (by decide) (by decide)
  have e := ((((z.and (w.and (t.and (u.and v)))).some 7).some 6).some 4).some 2
  exact ((d.imp ((member M 0 3).and e)).all 1).all 0

def Trace (M : ZFCModel.{0}) (P p z : M.obj) :=
  ∃ B, M.mem B P ∧ ∃ m, M.mem m P ∧ OrderedIn M P p B m ∧
    ∃ K, M.mem K P ∧ ∃ A, M.mem A P ∧ OrderedIn M P m K A ∧
      ∃ c, M.mem c P ∧ ∃ y, M.mem y P ∧ OrderedIn M P z c y ∧ M.mem c B ∧ M.mem y A ∧
        ∃ I, M.mem I P ∧ CheckedIn M P B K I ∧ graphIn M P I c y

theorem trace_adm (M : ZFCModel.{0}) :
    Adm M (fun P s => Trace M P (s 2) (s 4)) := by
  have p := ordered_test M 2 3 0 (by decide) (by decide) (by decide)
  have b := ordered_test M 0 5 6 (by decide) (by decide) (by decide)
  have z := ordered_test M 4 7 8 (by decide) (by decide) (by decide)
  have i := graphIn_adm_wide M 10 9 7 8 (by decide) (by decide) (by decide)
  have a := ((checked_adm M).and i).some 9
  have r := ((z.and ((member M 7 3).and ((member M 8 6).and a))).some 8).some 7
  exact ((p.and ((b.and r).some 6 |>.some 5)).some 0).some 3
end HullCode
end IU13B1.Neeman
