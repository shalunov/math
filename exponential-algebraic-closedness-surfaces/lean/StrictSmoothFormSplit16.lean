module
public import StrictOrdinaryCoefficient16
public import StrictHardSplitting16
public import OrdinaryCommonNormals16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Toric16.General16 Ordinary16 Normal14 Density
variable {d n e:ℕ} {W:Set (Point n)} {L:Layout W d}

def Catalogue.smoothHard (C:Catalogue L)(l₀ l₁:Cut n)(X Y U V:Rate n)(ε:ℝ)(z:Rate n):ℝ:=
  ∫u,(standard n).f u*hard C l₀ l₁ (fun y=>normal.f (ε⁻¹ • y)/ε^2) X Y U V (z-ε • u)

theorem Catalogue.smoothHard_eq (C:Catalogue L)(M:Model W e)(l₀ l₁:Cut n)(X Y U V:Rate n){ε:ℝ}(ep:0<ε)(z:Rate n):
    C.smoothHard l₀ l₁ X Y U V ε z=∑i:Occupied C.occ,
      C.coefficient i (quotientMap L.frame i.val.2.val l₀ l₁) ε z*pieceBlade L.frame i.val.2.val l₀ l₁ X Y U V:=by
  let Q:=fun i:Occupied C.occ=>quotientMap L.frame i.val.2.val l₀ l₁
  let F:=fun i:Occupied C.occ=>Density.raw (realRows L.frame).toContinuousLinearMap (Q i) (patch C.walls i.val.1.val) normal.f (C.occ i.val.1 i.val.2) ε
  let b:=fun i:Occupied C.occ=>pieceBlade L.frame i.val.2.val l₀ l₁ X Y U V
  have fi(i:Occupied C.occ):Integrable (fun u=>(standard n).f u*F i (z-ε • u)):=coeff_integrable _ _ (patch_open C.walls i.val.1.val).measurableSet normal.smooth.continuous.measurable (standard n).integrable (Nat.cast_nonneg _) normal.upper_pos.le normal.bounds _
  have ae:∀ᵐu:Rate n,regular C.walls (realRows L.frame (z-ε • u)):=
    ((volume.measurePreserving_sub_left z).quasiMeasurePreserving.comp (Measure.quasiMeasurePreserving_smul volume ep.ne')).ae (C.ae_regular M)
  calc _ = ∫u,∑i:Occupied C.occ,((standard n).f u*F i (z-ε • u))*b i:=by
             apply integral_congr_ae;filter_upwards [ae] with u reg
             rw [C.split_regular _ _ _ _ _ _ _ _ _ reg,Finset.mul_sum]
             apply Finset.sum_congr rfl;intro i _;exact (mul_assoc ..).symm
       _ = _:=by
         rw [integral_finsetSum _ (fun i _=>(fi i).mul_const _)]
         apply Finset.sum_congr rfl;intro i _;rw [integral_mul_const];rfl

theorem Catalogue.common_support (C:Catalogue L)(A:Rows 2 n){k:Branch d n}(kf:k∈L.jets)(kp:k.range=(realRows A).ker)(i:Occupied C.occ):
    ∃r:ℝ,0<r ∧ ∀ε:ℝ,0<ε→∀z:Rate n,z∉thickening (r*ε) (C.bank i).carrier→
      C.coefficient i (quotientMap L.frame i.val.2.val (rowMap (A 0)) (rowMap (A 1))) ε z=0:=
  C.coefficient_support i _ (quotient_kernel L A kf kp i.val.2.property).le
end EAC.ResultI.StrictCone.Newton16
end
