module
public import WeightedSmoothGermOrderRead16
public import WeightedIntegratedCharge16
@[expose] public section
noncomputable section
open Filter Metric Real Set Topology MeasureTheory
open scoped Classical ENNReal
namespace EACJensen16.Raw16
open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15
variable {p n b:ℕ}{V:Set (Point n)}
/-- A target-independent bound for incoming original G multiplicity. The targets
may lie on different normalizations and have different principal-log anchors. -/
theorem physical_overlap (sf:Surface V)(w:WeightedContact V)(base:w.onBase)
    (v:Fin 2→ℝ)(inside:imagCenter v∈w.O)(H:Rows b n)(L:ℕ)
    (ord:∀i j,(H*w.H) i j≠0→scaleWeights w j≤L)(c a:Fin b→Fin p)
    (F:Fin 2→MvPolynomial (Vars p 3 n b) ℂ)(G:MvPolynomial (Vars p 3 n b) ℂ):
    ∃ε:ℝ,0<ε ∧ ∃U∈𝓝 ((0:ℂ),imagCenter v),IsOpen U ∧
      ∀ᶠu in 𝓝 v,∃ᶠs in 𝓝 u,∃O∈𝓝 (Freeze15.center s),IsOpen O ∧ ∃B:ℕ,
        ∀(t:ℂ)(tn:t≠0)(ts:‖t‖≤1){g:ℕ}(x:Fin g→Vec 2),Function.Injective x→
        (∀i,Fin.cons t (x i)∈O)→(∀i,(t,x i)∈U)→∀(m:Fin g→ℕ),(∀i,0<m i)→
        ∀(y:Vec 2),(t,y)∈U→∀(q:Vec p),(∀i,q (c i)=addMap H (restored w t y) i)→∀(inc:Fin g→Bool),
          (∀i,inc i=true→dist (x i) y≤ε*‖t‖^L)→
          (∀i,inc i=true→∃T:SmoothSlice (jointPhysical w) H c a q F G (Fin.cons t (x i)),rawOrder T (m i))→
          (∑i,if inc i then m i else 0)≤B:=by
  classical
  obtain ⟨ε,ep,U,un,op,ev⟩:=physical_slice_orders sf w base v inside H L ord c a F G
  refine ⟨ε,ep,U,un,op,?_⟩;apply ev.mono;intro u hu;apply hu.mono;intro s hs
  obtain ⟨O,hood,oo,B,small⟩:=hs
  refine ⟨O,hood,oo,B,?_⟩;intro t tn ts g x xi xo xu m mp y yu q cq inc near germ
  let F₀:=Finset.univ.filter fun i=>inc i=true
  have yes(i:↥F₀):inc i.val=true:=(Finset.mem_filter.mp i.property).2
  choose T ord using fun i:↥F₀=>germ i.val (yes i)
  obtain ⟨h,hh,bound⟩:=small t tn ts y yu q cq ↥F₀ (fun i=>x i.val) (xi.comp Subtype.val_injective)
    (fun i=>xo i.val) (fun i=>xu i.val) (fun i=>near i.val (yes i)) T
  have upper:=bound (fun i=>m i.val) (fun i=>mp i.val) (fun i=>order_on_every_chart (T i) (m i.val) (ord i) (hh i))
  rw [Finset.sum_coe_sort F₀ m] at upper
  simpa only [F₀,Finset.sum_filter] using upper
end EACJensen16.Raw16
end
