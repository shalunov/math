module
public import Frontier13
public import RelativeActualCurve14
public import RelativeLocalModel14
public import ResiduePrepared14

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra MvPolynomial
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab

set_option maxHeartbeats 1600000 in
/-- The original Pass 13 relative-component inference, now with no
    specialization, chart, or relative-geometry hypothesis. -/
theorem relativeComponents : RelativeComponents := by
  classical
  apply relativeComponents_iff.mpr
  intro n k V A R f hV low mx req prin base fold add lo hi
  obtain ⟨P,hP⟩ := as_polynomial prin.1
  obtain ⟨p,hp,hn⟩ := prin.2.1
  have hne : ∃ p ∈ V, eval (coords p) P ≠ 0 := ⟨p,hp,hP _ ▸ hn⟩
  apply with_generic hV.1.2.1
  intro K _ _ _ q hq
  obtain ⟨m,dims,B,C,D,split,blocks,F,E,hF,hE,hPE,ker,eqs,_⟩ :=
    generic_open_model hq hV.1.1 hV.2.1 A mx.1.2.2.2.1 lo hi P hne
  have span := original_full_support hq hV A mx B C D dims split lo hi F hF ((ker F).mpr (dvd_refl F))
  obtain ⟨M,hM,d,hd,f₀,_,comm,F',E',eF,eE,slab⟩ := uniform_slab_test (R := slowRing q A) F E hF hE span
  obtain ⟨Z,doneZ⟩ := prepare_raw_comparison hV.1.1 q A B C D blocks.1 split P F E
    (fun Q hQ => (eqs Q).mpr hQ) hPE
  obtain ⟨Y,hZ,units,ψ,hψ⟩ := prepare_place_ring A hq hV.1.1 Z d hd f₀ comm
  let T := (placeRing q A Y).restrictScalars ℂ
  let ψ' : Localization.Away d →+* T := ψ
  have hψ' : T.val.toRingHom.comp ψ' = f₀ := hψ
  let lift (w : AddMonoidAlgebra (Localization.Away d) (RowZ m)) : LaurentOver T m := mapRingHom _ ψ' w
  have matchLift (w : AddMonoidAlgebra (Localization.Away d) (RowZ m)) :
      mapAlgHom _ T.val (lift w) = mapRingHom _ f₀ w := by
    exact ((DFunLike.congr_fun (mapRingHom_comp (M := RowZ m) T.val.toRingHom ψ') w).symm).trans (congrArg (fun j : Localization.Away d →+* slowField q A => mapRingHom _ j w) hψ')
  have ready := doneZ T hZ (lift F') (lift E') ((matchLift F').trans eF) ((matchLift E').trans eE)
    (placeSlow q A Y) (fun _ => rfl) units
  obtain ⟨g,hg,hg',good⟩ := actual_residue_open hq hV A mx B C D dims split lo hi M Y
  refine ⟨g,hg,hg',fun p hp hn u he => ?_⟩
  obtain ⟨L,_,_,Θ,dim,az,short,tor⟩ := good p hp hn u he
  rw [funext hP]
  have hm : 0<m := by have := mx.1.2.1; omega
  apply ready L Θ u M hm hM tor az short dim.le
  let η := Θ.toRingHom.comp ψ'
  have e (w : AddMonoidAlgebra (Localization.Away d) (RowZ m)) :
      mapAlgHom _ Θ (lift w) = mapRingHom _ η w := (DFunLike.congr_fun (mapRingHom_comp (M := RowZ m) Θ.toRingHom ψ') w).symm
  rw [e,e]
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  exact slab L η

/-- Existing Pass 13 target with the relative input fully discharged. -/
theorem conditional_without_relative (charts : HigherInput) (strict : StrictGeometry) : Target :=
  conditional13 charts relativeComponents strict

end EAC.ResultI.Count.HP.Path.Relative
end
