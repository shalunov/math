import IU13BMountWide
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

theorem comp_adm (M : ZFCModel.{0}) :
    Adm M (fun P v => CompositeIn M P (v 5) (v 6) (v 8) (v 9) (v 10) (v 12) (v 16) (v 17) (v 13)) := by
  have minus := ((member M 18 13).iff ((member M 18 9).and (member M 18 16).neg)).all 18
  have both := ((member M 18 13).iff ((member M 18 16).and (member M 18 17))).all 18
  have a := (equal M 10 8).and ((equal M 12 5).and minus)
  have b := (equal M 10 8).and ((equal M 12 6).and both)
  have c := (member M 10 8).and ((equal M 12 5).and (any_row_adm M))
  exact a.or (b.or c)

theorem two_adm (M : ZFCModel.{0}) :
    Adm M (fun P v => TwoIn M P (v 5) (v 6) (v 8) (v 16) (v 17) (v 1)) := by
  have a := ordered_wide M 18 8 16 (by decide) (by decide) (by decide)
  have b := ordered_wide M 19 8 17 (by decide) (by decide) (by decide)
  have u := ordered_wide M 20 5 18 (by decide) (by decide) (by decide)
  have v := ordered_wide M 21 6 19 (by decide) (by decide) (by decide)
  have s := ((member M 22 1).iff ((equal M 22 20).or (equal M 22 21))).all 22
  exact ((((a.and (b.and (u.and (v.and s)))).some 21).some 20).some 19).some 18

theorem step_adm (M : ZFCModel.{0}) :
    Adm M (fun P v => InternalStep M P (v 5) (v 6) (v 8) (v 9) (v 10) (v 11) (v 12) (v 1) (v 13)) := by
  have x := (equal M 12 5).and (at_row_adm M True)
  have y := (equal M 12 6).and (at_row_adm M False)
  have p := (member M 10 8).and ((member M 11 8).and ((equal M 1 5).and (x.or y)))
  have d := ((member M 18 16).imp (member M 18 9)).all 18
  have f := ((member M 18 17).imp (member M 18 9)).all 18
  have l := ((d.and (f.and ((two_adm M).and (comp_adm M)))).some 17).some 16
  exact p.or ((equal M 11 8).and l)
end Calculus
end IU13B1.Neeman
