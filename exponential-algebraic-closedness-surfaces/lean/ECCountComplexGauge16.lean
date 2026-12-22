module
public import ECCountActiveGauge16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
namespace EAC.ResultI.StrictCone.OrdLift16
open EAC.ResultI.Count HP Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14
open Phase15 Freeze15 Freeze15.Hol Freeze15.Rows FlatSlice16
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}{Γ:Set (WeightCone (n-B.h))}
theorem extend_on_real {k d:ℕ} (A:Space d→ₗ[ℝ]Space k)(a:Space d):extendReal A (liftWeight a)=liftWeight (A a):=by
  have re:realVector (liftWeight a)=a:=rfl
  have im:imagVec (liftWeight a)=0:=rfl
  funext j;apply Complex.ext
  · exact congrFun ((extend_read A _).1.trans (congrArg A re)) j
  · exact congrFun ((extend_read A _).2.trans ((congrArg A im).trans (map_zero A))) j

theorem CoordinatesAt.slow_complexification (C:CoordinatesAt F b)(an:AnalyticAt ℂ L.S (center b))
    (w:Vec 2)(j:F.I):(fderiv ℂ C.res (imagCenter C.v) w) j.val=extendReal C.J w j.val:=by
  let D:=fderiv ℂ C.res (imagCenter C.v)
  have eq(a:Space 2):D (liftWeight a) j.val=extendReal C.J (liftWeight a) j.val:=by
    rw [extend_on_real];apply Complex.ext
    · rfl
    · exact (C.derivative an).2.2 j a
  have dec:w=liftWeight (realVector w)+Complex.I •liftWeight (imagVec w):=by
    funext i;apply Complex.ext <;> simp [liftWeight,realVector,imagVec,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im]
  change D w j.val=_
  rw [dec,map_add,map_add,map_smul,map_smul,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,eq,eq]

namespace OrdinaryPath
variable (T:OrdinaryPath C Γ){a:ℕ}{base:Set (Vec a)}{τ:Vec 3→CoordRing base→ₐ[ℂ]ℂ}
theorem graph_gauge (generic:∀q:Row n,wt q (L.leading b)=0↔L.identical q)(an:AnalyticAt ℂ L.S (center b))
    (D:LiveBank base (n-B.h) τ (center C.v))(θ:Tor (n-B.h))(z:Vec 2):
    Fin.cons 1 (fun j=>Phase15.scale θ j*Complex.exp (fderiv ℂ C.res (imagCenter C.v) z j))∈HSupport D.data.w (T.freeze D).s ↔
    Fin.cons 1 (fun j=>Phase15.scale θ j*Complex.exp (extendReal C.J z j))∈HSupport D.data.w (T.freeze D).s:=by
  let a:=fderiv ℂ C.res (imagCenter C.v) z
  let e:=extendReal C.J z
  let g:=a-e
  let y:Vec (n-B.h+1):=Fin.cons 1 (fun j=>Phase15.scale θ j*Complex.exp (e j))
  have zero(j)(h:j∈F.I):g j=0:=sub_eq_zero.mpr (C.slow_complexification an z ⟨_,h⟩)
  have eq:diagV (expV (Fin.cons 0 g)) y=Fin.cons 1 (fun j=>Phase15.scale θ j*Complex.exp (a j)):=by
    funext j;cases j using Fin.cases with
    | zero=>simp [diagV,expV,y]
    | succ j=>change Complex.exp (a j-e j)*(Phase15.scale θ j*Complex.exp (e j))=Phase15.scale θ j*Complex.exp (a j)
              rw [mul_left_comm,←Complex.exp_add,sub_add_cancel]
  exact eq ▸ T.active_gauge generic D g zero y
end OrdinaryPath
end EAC.ResultI.StrictCone.OrdLift16
end

