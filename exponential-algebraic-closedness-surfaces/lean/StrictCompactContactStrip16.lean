module
public import StrictOrdinaryNullBase16
public import WeightedStripBox15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Ordinary16
variable {d n:ℕ}
def splitMeasure (d:ℕ):Vec d≃ᵐ(WeightCone d×WeightCone d):=
  (MeasurableEquiv.piCongrRight (fun _:Fin d=>Complex.measurableEquivRealProd)).trans (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d))
theorem split_preserving (d:ℕ):MeasurePreserving (splitMeasure d):=
  (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)).comp (volume_preserving_pi (fun i:Fin d=>Complex.volume_preserving_equiv_real_prod))
def tubeBase (d:ℕ)(r:ℝ):Set (WeightCone d):=Set.pi univ (fun _=>Icc (-r) r)
def baseStrip (d:ℕ)(r:ℝ)(O:Set (WeightCone d)):Set (Vec d):=(splitMeasure d) ⁻¹' (tubeBase d r ×ˢ O)
theorem strip_meas (r:ℝ){O:Set (WeightCone d)}(om:MeasurableSet O):MeasurableSet (baseStrip d r O):=
  (splitMeasure d).measurable ((MeasurableSet.pi (to_countable _) (fun _ _=>measurableSet_Icc)).prod om)
theorem strip_volume (r:ℝ)(O:Set (WeightCone d)):volume (baseStrip d r O)=(ENNReal.ofReal (2*r))^d*volume O:=by
  rw [baseStrip,(split_preserving d).measure_preimage_equiv]
  change (volume.prod volume) (tubeBase d r ×ˢ O)=_
  rw [Measure.prod_prod,tubeBase,volume_pi_pi];simp [Real.volume_Icc,two_mul]
theorem strip_read (z:Vec d)(r:ℝ)(O:Set (WeightCone d)):
    z∈baseStrip d r O ↔ (∀i,|(z i).re|≤r) ∧ (fun i=>(z i).im)∈O:=by
  change ((fun i=>(z i).re)∈tubeBase d r ∧ _)↔_
  apply and_congr _ Iff.rfl
  change (∀i∈univ,(z i).re∈Icc (-r) r) ↔ _
  simp only [mem_univ,true_implies,mem_Icc,abs_le]
/-- Compactness localizes every genuine ε-near cone incidence to *any*
open neighborhood of the closed undisplaced imaginary-base contacts. -/
theorem compact_incidence_near {X:Set (Vec n)} (A:Rows 2 n){S:Set (WeightCone n)}
    (sc:IsClosed S)(plane:S⊆(realRows A).ker)(K:Set (Vec n))(kc:IsCompact K)(sub:K⊆X)
    (O:Set (WeightCone 2))(op:IsOpen O)
    (cover:{v|∃x∈X,addMap A x=imaginaryBase v ∧ realVector x∈S}⊆O):
    ∃η:ℝ,0<η ∧ ∀x∈K,∀w∈S,dist (realVector x) w<η→(fun i=>(addMap A x i).im)∈O:=by
  let p:=fun x:Vec n=>fun i:Fin 2=>(addMap A x i).im
  have pc:Continuous p:=continuous_pi (fun i=>by
    have h:=Complex.continuous_im.comp ((continuous_apply i).comp (integralRows A).continuous_of_finiteDimensional)
    simpa only [Function.comp_def,integralRows_apply] using h)
  have rc:Continuous (realVector (n:=n)):=continuous_pi (fun i=>Complex.continuous_re.comp (continuous_apply i))
  let bad:=K∩p ⁻¹' Oᶜ
  have bc:IsCompact bad:=kc.inter_right (op.isClosed_compl.preimage pc)
  have dis:Disjoint (realVector '' bad) S:=by
    rw [Set.disjoint_left];rintro _ ⟨x,xb,rfl⟩ hw
    have z:=plane hw;change realRows A (realVector x)=0 at z;rw [row_re_add] at z
    exact xb.2 (cover ⟨x,sub xb.1,isImag z,hw⟩)
  obtain ⟨η,pos,margin⟩:=Metric.exists_pos_forall_lt_edist (bc.image rc) sc dis
  refine ⟨η,by exact_mod_cast pos,fun x xk w ws near=>?_⟩
  by_contra not
  have edge:=margin _ (mem_image_of_mem _ (show x∈bad from ⟨xk,not⟩)) _ ws
  rw [edist_dist] at edge
  exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal near.le).trans (by simp))) edge
end EAC.ResultI.StrictCone.Ordinary16
end
