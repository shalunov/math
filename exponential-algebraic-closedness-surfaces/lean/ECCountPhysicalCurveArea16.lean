module
public import ECCountTameCurveArea16
public import WeightedPhysicalOrders16
public import WeightedStripBox15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric MvPolynomial
open scoped Function ENNReal
namespace EAC.ResultI.Weighted15
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16 Wronskian16
variable {p n b k:ℕ}{V:Set (Point n)}
def cutRoot (f:Vec 3→Vec n)(H:Rows b n)(c a:Fin b→Fin p)(q:Vec p)(F:Fin k→MvPolynomial (Vars p 3 n b) ℂ)(z:Vec 3):Prop:=
  ∀j,value f H c a q z (F j)=0
def observeAt (f:Vec 3→Vec n)(H:Rows b n)(c a:Fin b→Fin p)(q:Vec p)(G:MvPolynomial (Vars p 3 n b) ℂ)(ψ:Vec 3→ℂ→ℂ)(z:Vec 3):ℂ:=
  ψ z (value f H c a q z G)

/-- Uniform projected area on the original two-scale surface at its actual
fast or slow pitch. The output constant precedes the nonzero clock, centers,
radii, real/complex coefficients encoded by q, and the entire atlas. -/
theorem physical_curve_area (sf:Surface V)(w:WeightedContact V)(onB:w.onBase)(v:Fin 2→ℝ)(inside:imagCenter v∈w.O)
    (H:Rows b n)(L:ℕ)(ord:∀i j,(H*w.H) i j≠0→scaleWeights w j≤L)(c a:Fin b→Fin p)
    (F:Fin k→MvPolynomial (Vars p 3 n b) ℂ)(G:MvPolynomial (Vars p 3 n b) ℂ)
    (ψ:Vec 3→ℂ→ℂ)(rd:Readable ψ):
    ∃ε:ℝ,0<ε ∧ ∃U∈𝓝 ((0:ℂ),imagCenter v),IsOpen U ∧
    ∀ᶠu in 𝓝 v,∃ᶠs in 𝓝 u,∃O∈𝓝 (Freeze15.center s), IsOpen O ∧ ∃B:ℕ,
    ∀(t:ℂ),t≠0→‖t‖≤1→∀(y:Vec 2),(t,y)∈U→∀q:Vec p,(∀i,q (c i)=addMap H (restored w t y) i)→
    ∀{I:Type}[Countable I](χ:I→ℂ→Vec 3)(Ω parts:I→Set ℂ),
      CurveParts (cutRoot (jointPhysical w) H c a q F) χ Ω parts→
      (∀i,∀z∈parts i,χ i z∈O ∧ (χ i z) 0=t ∧ (t,Fin.tail (χ i z))∈U ∧ dist (Fin.tail (χ i z)) y≤ε*‖t‖^L)→
      let obs:=observeAt (jointPhysical w) H c a q G ψ
      (∀i,ContDiffOn ℝ 1 (obs∘χ i) (Ω i))→∀T:Set ℂ,MeasurableSet T→(∀i,MapsTo (obs∘χ i) (parts i) T)→
      (∑'i,∫⁻z in parts i,ENNReal.ofReal |(fderiv ℝ (obs∘χ i) z).det|)≤B*volume T:=by
  classical
  obtain ⟨ε,ep,U,un,uo,bd⟩:=guarded_pitch w _ inside H L ord c
  refine ⟨ε,ep,U,un,uo,?_⟩
  filter_upwards [weighted_raw_code sf w onB v inside (by decide:0<1) H (Fin.succ∘c) (Fin.succ∘a) (cutBundle F G)] with u hu
  apply hu.mono;intro s hs
  obtain ⟨R,fmt,trueR⟩:=hs
  obtain ⟨O,hO,oo,os⟩:=_root_.mem_nhds_iff.mp trueR
  obtain ⟨B,bnd⟩:=readout_area (observed_coded fmt rd)
  refine ⟨O,oo.mem_nhds os,oo,B,?_⟩
  intro t tn ts y yu q cq I ctr χ Ω parts C guards obs sm T mt hit
  apply bnd _ χ Ω parts C obs (fun z=>encode (Fin.cons z q)) _ sm T mt hit
  intro i z hz
  obtain ⟨zo,eq,zu,zy⟩:=guards i z hz
  have qs:Fin.cons t (Fin.tail (χ i z))=χ i z:=eq ▸ Fin.cons_self_tail _
  have cp:=qs ▸ (bd t _ y zu yu tn ts zy q cq)
  have nz:(χ i z) 0≠0:=eq ▸ tn
  filter_upwards [oo.mem_nhds zo, ((continuous_apply (0:Fin 3)).continuousAt (x:=χ i z)).eventually_ne nz,cp] with x xo xn xc z'
  apply observed_value
  intro v'
  have hcap:∀j,-Real.pi<(Raw16.shift H (Fin.succ∘c) (Fin.cons v' q) (jointPhysical w x) j/(1:ℕ)).im ∧
    (Raw16.shift H (Fin.succ∘c) (Fin.cons v' q) (jointPhysical w x) j/(1:ℕ)).im≤Real.pi:=by simpa only [Raw16.cap,Raw16.shift,Function.comp_apply,Fin.cons_succ] using xc
  exact (hO xo xn (Fin.cons v' q) hcap).trans (perturbed ..)
end EAC.ResultI.Weighted15
end

