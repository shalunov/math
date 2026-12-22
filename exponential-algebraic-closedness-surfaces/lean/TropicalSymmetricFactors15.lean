module
public import TropicalRootBounds15
@[expose] public section
noncomputable section
open Set Metric Filter Topology Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Curve15

theorem coeff_analytic {ι:Type} (I:Finset ι) (g:ι→ℂ→ℂ) (x:ℂ) (h:∀i,AnalyticAt ℂ (g i) x) (j:ℕ):
    AnalyticAt ℂ (fun z=>(∏i∈I,(X-C (g i z))).coeff j) x:=by
  classical
  induction I using Finset.induction_on generalizing j with
  | empty => simpa using (analyticAt_const (v:=(1:Polynomial ℂ).coeff j) (𝕜:=ℂ) (x:=x))
  | @insert i I ni ih =>
    simp only [Finset.prod_insert ni]
    cases j with
    | zero =>
      simp only [sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul,zero_sub]
      exact ((h i).mul (ih 0)).neg
    | succ j =>
      simp only [coeff_X_sub_C_mul]
      exact (ih j).sub ((h i).mul (ih (j+1)))

theorem chosen_degree (P:PlaneEq) (mon:P.Monic) (L:(ℂ × ℂ)→Prop) (x:ℂ):
    (chosenFactor P L x).natDegree≤P.natDegree:=by
  rw [chosenFactor,natDegree_finsetProd_X_sub_C_eq_card]
  apply (Finset.card_filter_le ..).trans
  apply (Multiset.toFinset_card_le (m:=(slice P x).roots)).trans
  rw [IsAlgClosed.card_roots_eq_natDegree];exact (mon.natDegree_map _).le

theorem factor_growth (P:PlaneEq) (mon:P.Monic) (L:(ℂ × ℂ)→Prop) (j:ℕ):
    Growth (fun z=>(chosenFactor P L z).coeff j):=by
  obtain ⟨D,C,nn,cap⟩:=root_growth P mon
  refine ⟨D*P.natDegree,(1+C)^P.natDegree,by positivity,?_⟩
  intro z
  let I:=(slice P z).roots.toFinset.filter fun y=>L (z,y)
  let M:=C*radius z^D
  have rpow:1≤radius z^D:=one_le_pow₀ (radius_one _) 
  have mn:0≤M:=mul_nonneg (by linarith) (by linarith)
  have h:∀i∈I,‖i‖≤M:=fun i hi=>cap z i ((mem_roots (show slice P z≠0 from (mon.map _).ne_zero)).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hi).1))
  have ci:I.card≤P.natDegree:=by simpa only [chosenFactor,natDegree_finsetProd_X_sub_C_eq_card,I] using chosen_degree P mon L z
  apply (product_coeff_bound I id mn h j).trans
  calc (1+M)^I.card≤(1+M)^P.natDegree:=pow_le_pow_right₀ (by linarith) ci
       _≤((1+C)*radius z^D)^P.natDegree:=by 
         apply pow_le_pow_left₀ (by positivity)
         dsimp only [M];rw [add_mul,one_mul];linarith
       _=_:=by rw [mul_pow,pow_mul]

theorem coeff_extend {P:PlaneEq} (mon:P.Monic) (S:Finset ℂ) (L:(ℂ × ℂ)→Prop)
    (reg:∀x∉S,∀y,(slice P x).eval y=0→(slice P x).derivative.eval y≠0)
    (loc:∀x∉S,∀y,(slice P x).eval y=0 → ∀ᶠ w in 𝓝 (x,y),(slice P w.1).eval w.2=0→(L w↔L (x,y)))
    (j:ℕ):∃p:Polynomial ℂ,∀z∉S,p.eval z=(chosenFactor P L z).coeff j:=by
  let f:=fun z=>(chosenFactor P L z).coeff j
  obtain ⟨D,C,cn,cap⟩:=factor_growth P mon L j
  have continuity:Continuous (fun z:ℂ=> C*radius z^D):=by unfold radius;fun_prop
  apply finite_puncture_polynomial S f
  · intro x nz
    obtain ⟨g,I,ga,rep⟩:=factor_germ P mon L x (reg x nz) (loc x nz)
    exact (coeff_analytic I g x ga j).differentiableAt.congr_of_eventuallyEq (rep.mono (fun z h=>congrArg (fun p:Polynomial ℂ=>p.coeff j) h))
  · intro z _
    refine ⟨C*radius z^D+1,?_⟩
    have upp:=continuity.continuousAt (x:=z) |>.eventually_le_const (show C*radius z^D<C*radius z^D+1 by linarith)
    filter_upwards [upp] with u hu _;exact (cap u).trans hu
  · exact ⟨D,1,C,fun z _ nz=>by simpa [f,radius,max_eq_right nz] using cap z⟩

theorem factor_polynomial {P:PlaneEq} (mon:P.Monic) (S:Finset ℂ) (L:(ℂ × ℂ)→Prop)
    (reg:∀x∉S,∀y,(slice P x).eval y=0→(slice P x).derivative.eval y≠0)
    (loc:∀x∉S,∀y,(slice P x).eval y=0 → ∀ᶠ w in 𝓝 (x,y),(slice P w.1).eval w.2=0→(L w↔L (x,y))):
    ∃Q:PlaneEq,∀x∉S,slice Q x=chosenFactor P L x:=by
  choose q hq using coeff_extend mon S L reg loc
  refine ⟨∑j∈Finset.range (P.natDegree+1),monomial j (q j),?_⟩
  intro x nz
  rw [(chosenFactor P L x).as_sum_range' (P.natDegree+1) (Nat.lt_succ_of_le (chosen_degree P mon L x))]
  simp [slice,Polynomial.map_sum,hq _ x nz]

end EAC.ResultI.StrictCone.Curve15
end
