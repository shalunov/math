module
public import WeightedLeafSource16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Return14 Normal14 StrictCone StrictCone.Freeze15
variable {n:ℕ}{V:Set (Point n)}
def axisPower (w:WeightedContact V):Fin 2→ℕ:=![w.a,w.b]
theorem weight_on_read (w:WeightedContact V)(i:Fin 2)(j:Fin n)(nz:rowRead w i j≠0):
    scaleWeights w j=axisPower w i:=by
  fin_cases i
  · have mem:j∈w.slow:=by
      by_contra h;apply nz;change w.P.row w.i j-w.P.row w.j j=0;rw [w.P.supp _ _ h,w.P.supp _ _ h,sub_self]
    simp [scaleWeights,axisPower,mem]
  · have mem:j∉w.slow:=by
      intro h;apply nz;change w.Q.row w.l j-w.Q.row w.r j=0
      rw [w.Q.supp _ _ (by simpa using h),w.Q.supp _ _ (by simpa using h),sub_self]
    simp [scaleWeights,axisPower,mem]
def planeLinear (w:WeightedContact V)(S:Set (Vec n))(i:Fin 2):CoordRing S:=
   ∑j,algebraMap ℂ _ (rowRead w i j:ℂ)*(Ideal.Quotient.mkₐ ℂ (coordIdeal S)) (rowPolynomial (w.U j))
theorem param_separated (w:WeightedContact V)(S:Set (Vec n))(i:Fin 2):
    paramPoly w S i.succ=Polynomial.X^(axisPower w i)*Polynomial.C (planeLinear w S i):=by
  classical
  simp only [paramPoly,Fin.cons_succ,planeLinear,map_sum,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  by_cases z:rowRead w i j=0
  · simp [z]
  · have eq:=weight_on_read w i j z
    simp only [chartPoly,eq]
    change Polynomial.C (algebraMap ℂ _ (rowRead w i j:ℂ)) * (_ * _) = _ * (_ * _)
    ring
theorem free_scaled_places {R:Type}[CommRing R][Algebra ℂ R](x:Fin 2→R)(e:Fin 2→ℕ)(p:Vec 2)
    (places:∀ᶠ z:Vec 3 in 𝓝 (Fin.cons 0 p),z 0≠0 → ∃φ:R→ₐ[ℂ]ℂ,∀i,z 0^(e i)*φ (x i)=z i.succ):
    AlgebraicIndependent ℂ x:=by
  apply algebraicIndependent_iff.mpr;intro P eq
  have ct:Continuous (fun t:ℂ=>(Fin.cons t p:Vec 3)):=by
    apply continuous_pi;intro i;cases i using Fin.cases with
    | zero=>exact continuous_id
    | succ j=>exact (continuous_const:Continuous (fun _:ℂ=>p j))
  have ev:=ct.continuousAt.tendsto.eventually places.eventually_nhds
  have ev':∀ᶠ t:ℂ in 𝓝[≠] 0,(∀ᶠ z:Vec 3 in 𝓝 (Fin.cons t p),z 0≠0 → ∃φ:R→ₐ[ℂ]ℂ,∀i,z 0^(e i)*φ (x i)=z i.succ):=ev.filter_mono nhdsWithin_le_nhds
  have nonzero:∀ᶠ t:ℂ in 𝓝[≠] 0,t≠0:=self_mem_nhdsWithin
  obtain ⟨t,tn,h⟩:=(nonzero.and ev').exists
  have nn:t≠0:=tn
  let c:Vec 2:=fun i=>p i/t^(e i)
  let f (v:Vec 2):Vec 3:=Fin.cons t (fun i=>t^(e i)*v i)
  have cf:Continuous f:=by
    apply continuous_pi;intro i;cases i using Fin.cases with
    | zero=>exact (continuous_const:Continuous (fun _:Vec 2=>t))
    | succ j=>exact (continuous_const:Continuous (fun _:Vec 2=>t^e j)).mul (continuous_apply j)
  have fc:f c=Fin.cons t p:=by
    ext i;cases i using Fin.cases with
    | zero=>rfl
    | succ j=>change t^e j*(p j/t^e j)=p j;field_simp
  apply constant_germ (x:=c)
  have ht:Tendsto f (𝓝 c) (𝓝 (Fin.cons t p)):=fc ▸ cf.continuousAt.tendsto
  filter_upwards [ht.eventually h] with v hv
  obtain ⟨φ,rd⟩:=hv nn
  have read:(fun i=>φ (x i))=v:=by funext i;exact mul_left_cancel₀ (pow_ne_zero _ nn) (rd i)
  have r:=congrArg φ eq
  rw [MvPolynomial.comp_aeval_apply,read,MvPolynomial.aeval_eq_eval,map_zero] at r
  exact r
theorem true_unscaled_parameters (sf:Surface V)(w:WeightedContact V)(onB:w.onBase):
    AlgebraicIndependent ℂ (planeLinear w (addClosure V)):=by
  obtain ⟨b,bO⟩:=w.realInput
  apply free_scaled_places _ (axisPower w) (imagCenter b)
  have e:Fin.cons (0:ℂ) (imagCenter b)=Freeze15.center b:=by ext i;cases i using Fin.cases <;> simp [Freeze15.center]
  rw [e];filter_upwards [Leaf16.chart_polys_realized w b (w.inside b bO) (Pivot15.additive_prime sf.1.2.1) onB] with z hz nt
  obtain ⟨τ,eq⟩:=hz nt
  have clock:τ Polynomial.X=z 0:=congrFun eq 0
  refine ⟨τ.comp Polynomial.CAlgHom,fun i=>?_⟩
  have v:=congrFun eq i.succ
  change τ (paramPoly w _ i.succ)=_ at v
  simpa only [param_separated,map_mul,map_pow,clock,AlgHom.comp_apply,Polynomial.CAlgHom_apply] using v
end EAC.ResultI.Weighted15.Block16
end
