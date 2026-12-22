module
public import WeightedMinor15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n:ℕ}

def rowForm (M:Fin n→Fin n→ℂ) (u v:Vec n):ℂ:=∑i,∑j,u i*conj (v j)*M i j
def rowOfReIm (u v:Fin n→ℝ):Vec n:=fun i=>(u i:ℂ)+(v i:ℂ)*Complex.I
def ratComplexRow (u v:Fin n→ℚ):Vec n:=fun i=>(u i:ℂ)+(v i:ℂ)*Complex.I

theorem realRatDense:DenseRange (fun u:Fin n→ℚ=>fun i=>(u i:ℝ)):=DenseRange.piMap (fun _=>Rat.denseRange_cast)
theorem rowForm_cont (M:Fin n→Fin n→ℂ):Continuous (fun z:Vec n=>rowForm M z z):=by unfold rowForm;fun_prop
theorem rowOfReIm_cont : Continuous (fun q:(Fin n→ℝ)×(Fin n→ℝ)=>rowOfReIm q.1 q.2):=by unfold rowOfReIm;fun_prop

def PositiveValue (z:ℂ):Prop:=z.im=0 ∧ 0≤z.re
theorem positiveValue_closed:IsClosed {z:ℂ|PositiveValue z}:=
  (isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const Complex.continuous_re)

theorem all_row_positivity (M:Fin n→Fin n→ℂ)
    (h:∀u v:Fin n→ℚ,PositiveValue (rowForm M (ratComplexRow u v) (ratComplexRow u v))):
    ∀z:Vec n,PositiveValue (rowForm M z z):=by
  have H:∀u v:Fin n→ℝ,PositiveValue (rowForm M (rowOfReIm u v) (rowOfReIm u v)):=by
    intro u v
    refine realRatDense.induction_on (p:=fun u=>PositiveValue (rowForm M (rowOfReIm u v) (rowOfReIm u v))) u ?_ ?_
    · exact positiveValue_closed.preimage ((rowForm_cont M).comp (rowOfReIm_cont.comp (continuous_id.prodMk continuous_const)))
    intro a;refine realRatDense.induction_on (p:=fun v=>PositiveValue (rowForm M (rowOfReIm (fun i=>(a i:ℝ)) v) (rowOfReIm (fun i=>(a i:ℝ)) v))) v ?_ ?_
    · exact positiveValue_closed.preimage ((rowForm_cont M).comp (rowOfReIm_cont.comp (continuous_const.prodMk continuous_id)))
    intro b
    have eq:rowOfReIm (fun i=>(a i:ℝ)) (fun i=>(b i:ℝ))=ratComplexRow a b:=by funext i;simp only [rowOfReIm,ratComplexRow,Complex.ofReal_ratCast]
    change PositiveValue (rowForm M (rowOfReIm (fun i=>(a i:ℝ)) (fun i=>(b i:ℝ))) _);rw [eq];exact h a b
  intro z
  have eq:rowOfReIm (fun i=>(z i).re) (fun i=>(z i).im)=z:=funext (fun i=>Complex.re_add_im (z i))
  simpa only [eq] using H (fun i=>(z i).re) (fun i=>(z i).im)

/-- One conull set works for every complex row, including a posteriori
pointwise covectors of a nonlinear smooth logarithmic radius. -/
theorem full_row_positivity {X:Type*} [MeasurableSpace X] (μ:Measure X) (M:Fin n→Fin n→X→ℂ)
    (test:∀a b:Fin n→ℚ,∀ᵐx ∂μ,PositiveValue (rowForm (fun i j=>M i j x) (ratComplexRow a b) (ratComplexRow a b))):
    ∀ᵐx ∂μ,∀z:Vec n,PositiveValue (rowForm (fun i j=>M i j x) z z):=by
  filter_upwards [ae_all_iff.mpr (fun a=>ae_all_iff.mpr (test a))] with x h
  exact all_row_positivity _ h
end EAC.ResultI.Weighted15
end
