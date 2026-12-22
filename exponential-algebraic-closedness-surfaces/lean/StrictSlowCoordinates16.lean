module
public import StrictJointSheetInverse16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Freeze15 Freeze15.Rows Phase15
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
variable {L:OrdinaryLift V W X} {B:FullBlock L.physical (center L.v)}
def ResidualFrame.pick (F:ResidualFrame L B)(e:Fin 2↪F.I):Vec n→L[ℂ]Vec 2:=
  ContinuousLinearMap.pi (fun i=>(ContinuousLinearMap.proj (R:=ℂ) (e i).val).comp (integralRows F.S).toContinuousLinearMap)
theorem ResidualFrame.pick_real (F:ResidualFrame L B) (e:Fin 2↪F.I)(z:Vec n)(i:Fin 2):
    realVector (F.pick e z) i=realRows F.S (realVector z) (e i).val:=by
  rw [Ordinary16.rows_re];rfl
structure CoordinatesAt (F:ResidualFrame L B)(b:WeightCone 2) where
  e:Fin 2 ↪ F.I
  v:WeightCone 2
  G:Vec 3→Vec 3
  h:WeightCone 2→WeightCone 2
  eq:replacement (F.pick e ∘ L.S) (center b)=center v
  analyticG:AnalyticAt ℂ G (center v)
  atv:G (center v)=center b
  right:∀ᶠz in 𝓝 (center v),replacement (F.pick e ∘ L.S) (G z)=z ∧ G z 0=z 0
  left:∀ᶠz in 𝓝 (center b),G (replacement (F.pick e ∘ L.S) z)=z
  analyticH:AnalyticAt ℝ h v
  centerH:h v=b
  imag:∀ᶠw in 𝓝 v,G (center w)=center (h w)
  physical:∀ᶠz in 𝓝 (center v),z 0≠0→L.physical (G z)∈addClosure V ∧
    F.pick e (L.physical (G z))=(z 0^L.m)⁻¹ • Fin.tail z
  slow:∀ᶠw in 𝓝 v,∀j:F.I,realRows F.S (realVector (L.S (G (center w)))) j.val=0
  contact:∀ᶠw in 𝓝 v,realVector (L.S (G (center w)))∈closure (RegularFlat W L.A)

theorem ResidualFrame.coordinates (F:ResidualFrame L B):
    ∀ᶠb in 𝓝 L.v,Nonempty (CoordinatesAt F b):=by
  have map:Tendsto center (𝓝 L.v) (𝓝 (center L.v)):=centers_cont.continuousAt
  filter_upwards [F.slow_minor,F.slow_imaginary.eventually_nhds,L.contact.eventually_nhds,map.eventually L.hol.eventually_analyticAt,
    map.eventually L.actual.eventually_nhds] with b minor slow contact ls actual
  obtain ⟨e,bij⟩:=minor
  let g:=F.pick e ∘ L.S
  let s:=L.S ∘ boundaryInclusion 2
  have ga:AnalyticAt ℂ g (center b):=((F.pick e).analyticAt _).comp ls
  have sa:AnalyticAt ℂ s (imagCenter b):=(show AnalyticAt ℂ L.S (boundaryInclusion 2 (imagCenter b)) from ls).comp ((boundaryInclusion 2).analyticAt _)
  have pure:∀ᶠy in 𝓝 b,realVector (g (center y))=0:=by
    filter_upwards [slow] with y core;funext i;exact (F.pick_real e _ i).trans (core (e i))
  have D:fderiv ℂ (g∘boundaryInclusion 2) (imagCenter b)=(F.pick e).comp (fderiv ℂ s (imagCenter b)):=
    ((F.pick e).hasFDerivAt.comp _ sa.differentiableAt.hasFDerivAt).fderiv
  have eq:(fun u=>realInput (fderiv ℂ (g∘boundaryInclusion 2) (imagCenter b)) u)=
      (fun u:WeightCone 2=>fun i:Fin 2=>realRows F.S (L.DAt b u) (e i).val):=by
    rw [D];funext u i;exact F.pick_real _ _ _
  have inj:Function.Injective (realInput (fderiv ℂ (g∘boundaryInclusion 2) (imagCenter b))):=by
    intro a b hab;apply bij.1;exact (congrFun eq a).symm.trans (hab.trans (congrFun eq b))
  obtain ⟨v,ev,G,Gan,Gv,right,left,h,ha,hv,imu⟩:=physical_inverse ga pure inj
  have Gt:Tendsto G (𝓝 (center v)) (𝓝 (center b)):=by simpa only [Gv] using Gan.continuousAt.tendsto
  have ht:Tendsto h (𝓝 v) (𝓝 b):=by simpa only [hv] using ha.continuousAt.tendsto
  refine ⟨⟨e,v,G,h,ev,Gan,Gv,right,left,ha,hv,imu,?_,?_,?_⟩⟩
  · filter_upwards [Gt.eventually actual,right] with z on eq nz
    refine ⟨on (eq.2 ▸ nz),?_⟩
    change F.pick e (((G z) 0^L.m)⁻¹ • L.S (G z))=_
    rw [map_smul,eq.2];exact congrArg (fun u:Vec 2=>(z 0^L.m)⁻¹ • u) (congrArg Fin.tail eq.1)
  · filter_upwards [ht.eventually slow,imu] with x ok et;rw [et];exact ok
  filter_upwards [ht.eventually contact,imu] with x ok et;rw [et];exact ok
end EAC.ResultI.StrictCone.OrdLift16
end
