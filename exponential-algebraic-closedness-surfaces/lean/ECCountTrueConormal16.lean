module
public import ECCountGeneratorConormal16
public import ECCountLogConormal16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab StrictCone
variable {K:Type}[Field K][Algebra ℂ K]{k n m:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
variable {hq:Generic V q}{hc:ClosedG V}{A:Rows k n}{C:Rows m n}
theorem read_eval_sum (G:LaurentRing (slowField q A) m):
    relativeEval hq hc A C G =
    ∑i:G.coeff.support,(G.coeff i:totalField q)*toricMon (i:Row m) (fun j=>genericMon q (C j)):=by
  conv_lhs=>rw [←sum_coeff_single G]
  change relativeEval hq hc A C (∑i∈G.coeff.support,single i (G.coeff i))=_
  rw [map_sum,←Finset.sum_coe_sort]
  apply Finset.sum_congr rfl;intro i _
  simp only [relativeEval,lift_single,Algebra.smul_def];rfl
theorem read_axis_sum (G:LaurentRing (slowField q A) m)(j:Fin m):
    relativeEval hq hc A C (euler (axisWeight j) G)=
    torusSlope (I:=G.coeff.support) (fun i=>(G.coeff i:totalField q)) Subtype.val (fun i=>genericMon q (C i)) j:=by
  conv_lhs=>rw [←sum_coeff_single G]
  change relativeEval hq hc A C (euler _ (∑i∈G.coeff.support,single i (G.coeff i)))=_
  rw [map_sum,map_sum,←Finset.sum_coe_sort]
  unfold torusSlope
  apply Finset.sum_congr rfl;intro i _
  rw [euler_single_smul,map_smul]
  simp only [relativeEval,lift_single,Algebra.smul_def];rfl
/-- The actual numerator on the entire old hypersurface has a nonzero
logarithmic normal, evaluated with its true printed multiplicative factor. -/
theorem PhysicalGenerator.live_sums {F:LaurentRing (slowField q A) m}(D:PhysicalGenerator hq hc A C F)
    (pr:Prime F)(ker:∀T,relativeEval hq hc A C T=0↔F∣T):
    let G:=includeCoeffs q A m D.eqn
    let b: G.coeff.support → totalField q:=fun i=>G.coeff i
    let y:=fun j=>genericMon q (C j)
    (∑i,b i*toricMon (i:Row m) y)=0 ∧ ∃j,torusSlope b Subtype.val y j≠0:=by
  intro G b y
  have z:relativeEval hq hc A C G=0:=(ker _).mpr (by rw [show G=single 0 (algebraMap _ _ D.mul)*F from D.numerator];exact dvd_mul_left _ _)
  obtain ⟨j,e⟩:=D.vertical_live hq hc A C pr ker
  exact ⟨(read_eval_sum G).symm.trans z,j,fun dead=>e ((read_axis_sum G j).trans dead)⟩
end EAC.ResultI.Weighted15.Block16
end
