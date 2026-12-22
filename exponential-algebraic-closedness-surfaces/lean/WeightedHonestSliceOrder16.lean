module
public import WeightedFourHermitian16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
def lineJet (v:Plane)(f:Plane→ℂ):ℕ→Plane→ℂ
 | 0=>f
 | k+1=>fun p=>fderiv ℂ (lineJet v f k) p v
theorem holJet {v:Plane}{f:Plane→ℂ}{p:Plane}(hf:AnalyticAt ℂ f p)(k:ℕ):
    AnalyticAt ℂ (lineJet v f k) p:=by
  induction k with
  | zero=>exact hf
  | succ k ih=>exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp ih.fderiv
theorem read_jet (e:Frame)(z:ℂ)(G:Plane→ℂ){a:ℂ}(ag:AnalyticAt ℂ G (graph e z a))(k:ℕ):
    iteratedDeriv k (G∘graph e z) a=lineJet (e (0,1)) G k (graph e z a):=by
  induction k generalizing a with
  | zero=>rfl
  | succ k ih=>
    have eq:iteratedDeriv k (G∘graph e z)=ᶠ[𝓝 a] (lineJet (e (0,1)) G k)∘graph e z:=
      ((ana_graph e z a).continuousAt.eventually ag.eventually_analyticAt).mono fun _ h=>ih h
    rw [iteratedDeriv_succ,eq.deriv_eq,((holJet (v:=e (0,1)) ag k).differentiableAt.hasFDerivAt.comp_hasDerivAt a (ana_graph e z a).differentiableAt.hasDerivAt).deriv,deriv_graph];rfl
def regularOrder (e:Frame)(U:Set Plane)(G:Plane→ℂ)(p:Plane):ENat:=
    if p∈U then analyticOrderAt (G∘graph e ((e.symm p).1)) ((e.symm p).2) else ⊤
theorem measurable_order (e:Frame){U:Set Plane}(op:IsOpen U){G:Plane→ℂ}(ag:AnalyticOnNhd ℂ G U):
    Measurable (regularOrder e U G):=by
  let j(k:ℕ):=U.indicator (lineJet (e (0,1)) G k)
  have jm(k:ℕ):Measurable (j k):=((show AnalyticOnNhd ℂ (lineJet (e (0,1)) G k) U from fun p pm=>holJet (ag p pm) k).continuousOn).measurable_piecewise continuousOn_const op.measurableSet
  apply ENat.measurable_iff.mpr;intro n
  let E:=U∩(j n ⁻¹' {0})ᶜ∩⋂k:Fin n,j k ⁻¹' {0}
  have me:MeasurableSet E:=(op.measurableSet.inter (jm n (measurableSet_singleton 0)).compl).inter (.iInter fun k=>jm k (measurableSet_singleton 0))
  have eq:regularOrder e U G ⁻¹' {↑n}=E:=by
    ext p;by_cases h:p∈U
    · have atp:graph e ((e.symm p).1) ((e.symm p).2)=p:=e.apply_symm_apply p
      have ap:AnalyticAt ℂ G (graph e ((e.symm p).1) ((e.symm p).2)):=by rw [atp];exact ag p h
      have an:=ap.comp (ana_graph e ((e.symm p).1) ((e.symm p).2))
      have jd(k:ℕ):iteratedDeriv k (G∘graph e ((e.symm p).1)) ((e.symm p).2)=j k p:=by rw [read_jet e _ G ap k,atp];simp [j,h]
      change regularOrder e U G p=↑n ↔ (p∈U∧j n p≠0)∧_
      rw [regularOrder,if_pos h,analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero an]
      simp only [jd,mem_iInter,mem_preimage,mem_singleton_iff]
      constructor
      · rintro ⟨all,ne⟩;exact ⟨⟨h,ne⟩,fun k=>all k k.isLt⟩
      · rintro ⟨⟨_,ne⟩,all⟩;exact ⟨fun k hk=>all ⟨k,hk⟩,ne⟩
    · simp [regularOrder,E,h]
  rw [eq];exact me
theorem full_test_meas (e:Frame){U:Set Plane}(op:IsOpen U){G:Plane→ℂ}(ag:AnalyticOnNhd ℂ G U)
    (act:∀p∈U,G p=0→¬G=ᶠ[𝓝 p]0){χ:Plane→ℝ≥0∞}(cm:Measurable χ)(ss:support χ⊆U):
    AEMeasurable (fun z=>fullTestedMass (equation e z) G χ) volume:=by
  obtain ⟨B⟩:=regular_bank op ag
  let m(p):=χ p*((regularOrder e U G p).toNat:ℝ≥0∞)
  have mm:Measurable m:=cm.mul ((measurable_of_countable (fun n:ℕ=>(n:ℝ≥0∞))).comp ((measurable_of_countable ENat.toNat).comp (measurable_order e op ag)))
  have h:=(full_reduced_coarea ag act B (readProjection e) mm).1
  refine h.congr (ae_of_all _ fun z=>?_);change _=fullTestedMass (equation e z) G χ;rw [tested_count e z op ag ss];unfold sliceAction
  apply setLIntegral_congr_fun _;swap
  · have eq:{p∈U|G p=0}=U∩(U.indicator G) ⁻¹' {0}:=by ext p;apply and_congr_right;intro pu;simp [pu]
    rw [eq];exact (op.measurableSet.inter ((ag.continuousOn.measurable_piecewise continuousOn_const op.measurableSet) (measurableSet_singleton 0))).inter ((readProjection e).measurable (measurableSet_singleton _))
  intro p pm;simp [m,regularOrder,pm.1.1,cutOrder,graph,comp_def]
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
