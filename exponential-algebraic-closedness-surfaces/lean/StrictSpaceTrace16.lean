module
public import StrictSpaceDiagonal16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Weighted15.Fan EAC.Tropical Toric16.General16 Ordinary16 Normal14 Density
variable {n d e:ℕ} {W:Set (Point n)}{L:Layout W d}
def spatialDensity (F:FourField n)(g:Vec 2→Vec n)(u:Vec 2):ℂ:=
  ∑b,∑l,∑a,∑k,F k a l b (g u)*polyDet (doubleBank k a emptyRows) g u*conj (polyDet (doubleBank l b emptyRows) g u)
theorem spatial_trace {S:Set (Vec n)}(pr:ClosedPrime S)(up:¬AtLeast S id 3)(π:Vec n→Vec 2)
    (F:FourField n)(ct:∀k a l b,Continuous (F k a l b))(f:Vec n→ℂ)(fc:Continuous f)(fs:HasCompactSupport f):
    spatialAction S π f F=∫u,frameTrace S π (fun g v=>f (g v)*spatialDensity F g v) u:=by
  let G:=fun (b l a k:Fin n)=>coeffForm (fun y=>f y*F k a l b y) (doubleBank k a emptyRows) (doubleBank l b emptyRows)
  let T:=fun b l a k=>frameTrace S π (G b l a k)
  have hi (b l a k):Integrable (T b l a k) volume:=coeffForm_integrable S pr up π _ _ _ (fc.mul (ct ..)) fs.mul_right
  change (∑b,∑l,∑a,∑k,∫u,T b l a k u)=_
  calc _=∫u,∑b,∑l,∑a,∑k,T b l a k u:=by
              simp_rw [integral_finsetSum _ (fun _ _=>integrable_finsetSum _ (fun _ _=>integrable_finsetSum _ (fun _ _=>integrable_finsetSum _ (fun _ _=>hi ..)))),
                integral_finsetSum _ (fun _ _=>integrable_finsetSum _ (fun _ _=>integrable_finsetSum _ (fun _ _=>hi ..))),
                integral_finsetSum _ (fun _ _=>integrable_finsetSum _ (fun _ _=>hi ..)),integral_finsetSum _ (fun _ _=>hi ..)]
       _=_:=by
           apply integral_congr_ae;apply ae_of_all;intro u
           by_cases h:Nonempty (FiberFrame S π u)
           · let D:=Classical.choice h
             change (∑b,∑l,∑a,∑k,frameTrace S π (G b l a k) u)=_
             simp only [frameTrace,dif_pos h,spatialDensity,Finset.mul_sum]
             let H:=fun b l a k (j:D.J)=>G b l a k (D.g j) u
             have eq:(∑b,∑l,∑a,∑k,∑j,H b l a k j)=∑j,∑b,∑l,∑a,∑k,H b l a k j:=by
               simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun k j=>H _ _ _ k j)]
               simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun a (j:D.J)=>∑k,H _ _ a k j)]
               simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun l (j:D.J)=>∑a,∑k,H _ l a k j)]
               exact Finset.sum_comm
             change (∑b,∑l,∑a,∑k,∑j,H b l a k j)=_
             rw [eq];simp only [H,G,coeffForm,mul_assoc,D]
           · simp [T,frameTrace,h]
theorem Catalogue.spaceF_cont (C:Catalogue L)(m:Model W e)(A:Rows 2 n){ε:ℝ}(ep:0<ε)(k a l b:Fin n):
    Continuous (C.spaceF A ε realVector k a l b):=by
  have rc:Continuous (realVector (n:=n)):=continuous_pi fun j=>Complex.continuous_re.comp (continuous_apply j)
  unfold Catalogue.spaceF;rw [C.smoothHard_eq_mollified _ _ _ _ _ _ ep]
  exact Complex.continuous_ofReal.comp ((mollified_smooth C m _ _ _ ((nrKernel_smooth _).differentiable (by simp)) _ (fullKernel_compact _ ep) (fullKernel_smooth ..) ..).continuous.comp rc)
end EAC.ResultI.StrictCone.Newton16
end
