import IU13BMountTruthDecode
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

theorem ordered_wide (M : ZFCModel.{0}) (u x y : Nat)
    (hu : u < 32) (hx : x < 32) (hy : y < 32) :
    Adm M (fun X v => OrderedIn M X (v u) (v x) (v y)) := by
  have l := ((member M 34 32).iff ((equal M 34 x).or (equal M 34 x))).all 34
  have r := ((member M 34 33).iff ((equal M 34 x).or (equal M 34 y))).all 34
  have h := ((member M 34 u).iff ((equal M 34 32).or (equal M 34 33))).all 34
  refine (((l.and (r.and h)).some 33).some 32).congr ?_
  intro X v
  simp (disch := omega) only [OrderedIn,IsPair,Function.update_self,Function.update_of_ne]

theorem at_row_adm (M : ZFCModel.{0}) (a : Prop) :
    Adm M (fun P v => ReadSet M P (v 9) (v 13) (AtRow M P (v 10) (v 11) a)) := by
  have u := graphIn_adm_wide M 30 18 10 19 (by decide) (by decide) (by decide)
  have w := graphIn_adm_wide M 30 18 11 20 (by decide) (by decide) (by decide)
  have z : Adm M (fun _ v => (a ∧ v 19 = v 20) ∨ (¬a ∧ M.mem (v 19) (v 20))) := by
    by_cases k : a
    · simpa only [k,true_and,not_true_eq_false,false_and,or_false] using equal M 19 20
    simpa only [k,false_and,not_false_eq_true,true_and,false_or] using member M 19 20
  have r := ((u.and (w.and z)).some 20).some 19
  exact ((member M 18 13).iff ((member M 18 9).and r)).all 18

theorem any_row_adm (M : ZFCModel.{0}) :
    Adm M (fun P v => ReadSet M P (v 9) (v 13) (AnyRow M P (v 16) (v 10))) := by
  have u := graphIn_adm_wide M 30 18 20 21 (by decide) (by decide) (by decide)
  have v := graphIn_adm_wide M 30 19 20 21 (by decide) (by decide) (by decide)
  have a := (((equal M 20 10).neg).imp ((u.imp v).all 21)).all 20
  have r := ((member M 19 16).and a).some 19
  exact ((member M 18 13).iff ((member M 18 9).and r)).all 18
end Calculus
end IU13B1.Neeman
