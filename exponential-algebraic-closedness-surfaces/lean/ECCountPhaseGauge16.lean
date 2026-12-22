module
public import ECCountPlaneFrame16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module Matrix
namespace EAC.ResultI.StrictCone.OrdLift16
open EAC.ResultI.Count HP Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14
open Phase15 Freeze15 Freeze15.Hol Freeze15.Rows FlatSlice16
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}
variable {L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}{F:ResidualFrame L B}{b:WeightCone 2}
variable {C:CoordinatesAt F b}{Γ:Set (WeightCone (n-B.h))}
namespace OrdinaryPath
variable (T:OrdinaryPath C Γ)
def wave (θ:Tor (n-B.h))(z:Vec 2):Vec (n-B.h):=fun j=>Phase15.scale θ j*Complex.exp (fderiv ℂ C.res (imagCenter C.v) z j)
def baseHit (q:Vec (n-B.h)):Vec 2:=liftWeight (C.read (realVector q))

theorem phase_translate (q:Vec (n-B.h))(r:T.normMap (realVector q)=0)(z:Vec 2)(θ:Tor (n-B.h)):
  diagV (Fin.cons 1 (Phase15.scale (θ-angle (imagVec q)))) (Fin.cons 1 (expo (q+extendReal C.J z)))=
    Fin.cons 1 (fun i=>Phase15.scale θ i*Complex.exp (extendReal C.J (baseHit (C:=C) q+z) i)):=by
  let target:=angle (imagVec q)
  have law (i):Phase15.scale (θ-target) i*Phase15.scale target i=Phase15.scale θ i:=by
    change (AddCircle.toCircle ((θ i)-(target i)):ℂ)*(AddCircle.toCircle (target i):ℂ)=(AddCircle.toCircle (θ i):ℂ)
    rw [←Circle.coe_mul,←AddCircle.toCircle_add,sub_add_cancel]
  have split (i):Complex.exp (q i)=Phase15.scale target i*Complex.exp ((q i).re:ℂ):=by
    rw [show Phase15.scale target=expo (q-realTranslation q) from scale_angle q]
    change _=Complex.exp (q i-((q i).re:ℂ))*Complex.exp ((q i).re:ℂ)
    rw [←Complex.exp_add,sub_add_cancel]
  have hJ:extendReal C.J (baseHit (C:=C) q)=liftWeight (realVector q):=by
    unfold baseHit;rw [extend_on_real,(T.norm_zero _).mp r]
  funext i;cases i using Fin.cases with
  | zero=>simp [diagV]
  | succ i=>
    change Phase15.scale (θ-target) i*Complex.exp (q i+extendReal C.J z i)=_
    rw [map_add,hJ,Fin.cons_succ,Pi.add_apply,Complex.exp_add,Complex.exp_add,split]
    change Phase15.scale (θ-target) i*(Phase15.scale target i*Complex.exp ((q i).re:ℂ)*_)=Phase15.scale θ i*(Complex.exp ((q i).re:ℂ)*_)
    rw [←law i];ring
variable {a:ℕ}{base:Set (Vec a)}{τ:Vec 3→CoordRing base→ₐ[ℂ]ℂ}
theorem wave_test (generic:∀q:Row n,wt q (L.leading b)=0↔L.identical q)(an:AnalyticAt ℂ L.S (center b))
    (D:LiveBank base (n-B.h) τ (center C.v))(q:Vec (n-B.h))(r:T.normMap (realVector q)=0)(θ:Tor (n-B.h))
    (fix:∀y,diagV (Fin.cons 1 (Phase15.scale (θ-angle (imagVec q)))) y∈HSupport D.data.w (T.freeze D).s ↔y∈HSupport D.data.w (T.freeze D).s)
    (z:Vec 2):
    Fin.cons 1 (wave (C:=C) θ (baseHit (C:=C) q+z))∈HSupport D.data.w (T.freeze D).s ↔
      (0,expo (q+extendReal C.J z))∈toricSupport D.data.w (T.freeze D).s:=by
  rw [show Fin.cons 1 (wave (C:=C) θ (baseHit (C:=C) q+z))∈HSupport D.data.w (T.freeze D).s ↔_ from
    T.graph_gauge generic an D θ (baseHit (C:=C) q+z)]
  rw [←T.phase_translate q r z θ,fix]
  exact ⟨fun h=>⟨rfl,fun i=>Complex.exp_ne_zero _,h⟩,fun h=>h.2.2⟩
end OrdinaryPath
end EAC.ResultI.StrictCone.OrdLift16
end

