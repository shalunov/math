module
public import PfaffManyBank14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
open Lift14
variable {I:Type} {m d:ℕ} {R:Type} [CommRing R]
def energyM (e:Fin m→Bool) (j:Fin m→Fin d) (H:Poly (d+m)) (x:Space d) := eval (lift e j x) H
theorem sm (e:Fin m→Bool) (j:Fin m→Fin d) (k:ℕ) : ContDiff ℝ k (lift e j) := by
  apply contDiff_pi.mpr;intro u;cases u using Fin.addCases with
  | left i=>simpa only [lift,Fin.append_left] using (contDiff_apply ℝ (fun _:Fin d=>ℝ) i)
  | right i=>
    simp only [lift,Fin.append_right]
    cases h:e i
    · exact Real.contDiff_arctan.comp (contDiff_apply ℝ _ _)
    exact Real.contDiff_exp.comp (contDiff_apply ℝ _ _)
theorem esm (e:Fin m→Bool) (j:Fin m→Fin d) (H:Poly (d+m)) (k:ℕ) : ContDiff ℝ k (energyM e j H) := (poly_smooth H k).comp (sm e j k)
def velocity (e:Fin m→Bool) (j:Fin m→Fin d) (x v:Space d) :=
  Fin.append v (fun i=>num (e i) (value (e i) (x (j i)))/den (e i) (x (j i))*v (j i))
theorem lift_d (e:Fin m→Bool) (j:Fin m→Fin d) {c:ℝ→Space d} {t:ℝ} {v:Space d} (hc:HasDerivAt c v t) :
    HasDerivAt (fun s=>lift e j (c s)) (velocity e j (c t) v) t := by
  apply hasDerivAt_pi.mpr;intro i;cases i using Fin.addCases with
  | left k=>simpa only [lift,velocity,Fin.append_left] using hasDerivAt_pi.mp hc k
  | right k=>simpa only [lift,velocity,Fin.append_right] using value_deriv (e k) (hasDerivAt_pi.mp hc (j k))
def deltaP (e:Fin m→Bool) (j:Fin m→Fin d) (i:Fin m) : MvPolynomial (Fin (d+m)) R := den (e i) (X ((j i).castAdd m))
def denom (e:Fin m→Bool) (j:Fin m→Fin d) : MvPolynomial (Fin (d+m)) R := ∏i,deltaP e j i
def weighted (e:Fin m→Bool) (j:Fin m→Fin d) (i:Fin m) : MvPolynomial (Fin (d+m)) R := ∏h∈Finset.univ.erase i,deltaP e j h
def jetM (e:Fin m→Bool) (j:Fin m→Fin d) (H:MvPolynomial (Fin (d+m)) R) (k:Fin d) :=
  denom e j*pderiv (k.castAdd m) H + ∑i,if j i=k then weighted e j i*num (e i) (X (i.natAdd d))*pderiv (i.natAdd d) H else 0
theorem delta_val (e:Fin m→Bool) (j:Fin m→Fin d) (x:Space d) (i:Fin m) :
    eval (lift e j x) (deltaP e j i)=den (e i) (x (j i)) := by simp only [deltaP,eval_den,eval_X,lift,Fin.append_left]
theorem denom_ne (e:Fin m→Bool) (j:Fin m→Fin d) (x:Space d) : eval (lift e j x) (denom e j)≠0 := by
  simp only [denom,map_prod,delta_val];exact Finset.prod_ne_zero_iff.mpr fun i _=>den_ne _ _
theorem weighted_mul (e:Fin m→Bool) (j:Fin m→Fin d) (x:Space d) (i:Fin m) :
    eval (lift e j x) (weighted e j i)*den (e i) (x (j i))=eval (lift e j x) (denom e j) := by
  rw [←delta_val,←map_mul];congr 1;exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)

theorem gradientM (e:Fin m→Bool) (j:Fin m→Fin d) (H:Poly (d+m)) (x:Space d) (k:Fin d) :
    eval (lift e j x) (jetM e j H k)=eval (lift e j x) (denom e j)*grad (energyM e j H) x k := by
  let v : Space d:=Pi.single k 1
  have L:=poly_deriv H (lift_d e j (line_d x v))
  have Rhs:=((esm e j H 1).differentiable (by simp) (Lift14.line x v 0)).hasFDerivAt.comp_hasDerivAt 0 (line_d x v)
  have same:=L.unique Rhs
  simp only [line0] at same
  change _ = _*fderiv ℝ _ x v
  rw [←same]
  simp only [jetM,map_add,map_sum,map_mul,pairing,Fin.sum_univ_add,velocity,Fin.append_left,Fin.append_right,mul_add]
  set w:=lift e j x
  have single : (∑i:Fin d,eval w (pderiv (i.castAdd m) H)*v i)=eval w (pderiv (k.castAdd m) H) := by simp [v,Pi.single_apply]
  rw [single,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl;intro i _
  by_cases yes:j i=k
  · simp only [yes,ite_true,map_mul,eval_num,eval_X,v,Pi.single_eq_same,mul_one]
    have eq:=weighted_mul e j x i
    change eval w (weighted e j i)*den (e i) (x (j i))=eval w (denom e j) at eq
    have targ:w (i.natAdd d)=value (e i) (x (j i)) := Fin.append_right _ _ _
    rw [targ,←eq,←yes];field_simp [den_ne]
  simp [yes,v]
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
