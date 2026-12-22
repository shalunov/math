module
public import WeightedGuardedPitch16
@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Real Set Topology
open scoped Classical
namespace EACJensen16.Raw16
open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15
variable {p n b:ℕ}{V:Set (Point n)}
/-- Uniform total multiplicity of arbitrarily many distinct old-good physical centres in
one true clock slice and one fast (or genuinely supported slow) pitch neighborhood.
Neither a tame formula nor a bound on the restored frequencies is an input. -/
theorem physical_slice_orders (sf:Surface V)(w:WeightedContact V)(base:w.onBase)
    (v:Fin 2→ℝ)(inside:imagCenter v∈w.O)(H:Rows b n)(L:ℕ)
    (ord:∀i j,(H*w.H) i j≠0→scaleWeights w j≤L)(c a:Fin b→Fin p)
    (F:Fin 2→MvPolynomial (Vars p 3 n b) ℂ)(G:MvPolynomial (Vars p 3 n b) ℂ):
    ∃ε:ℝ,0<ε ∧ ∃U∈𝓝 ((0:ℂ),imagCenter v),IsOpen U ∧
      ∀ᶠu in 𝓝 v,∃ᶠs in 𝓝 u,∃O∈𝓝 (Freeze15.center s),IsOpen O ∧ ∃B:ℕ,
        ∀(t:ℂ)(tn:t≠0)(ts:‖t‖≤1)(y:Vec 2),(t,y)∈U→∀(q:Vec p),
        (∀i,q (c i)=addMap H (restored w t y) i)→∀(I:Type)[Fintype I](x:I→Vec 2),
        Function.Injective x→(∀i,Fin.cons t (x i)∈O)→(∀i,(t,x i)∈U)→(∀i,dist (x i) y≤ε*‖t‖^L)→
        ∀T:∀i,SmoothSlice (jointPhysical w) H c a q F G (Fin.cons t (x i)),
        ∃h:I→ℂ→Vec 3,(∀i,let z:=Fin.cons t (x i);AnalyticAt ℂ (h i) (z (T i).ix) ∧
          h i (z (T i).ix)=z ∧ ∀ᶠs in 𝓝 (z (T i).ix),h i s (T i).ix=s ∧
            ∀j,value (jointPhysical w) H c a q (h i s) (F j)=0) ∧
          ∀m:I→ℕ,(∀i,0<m i)→(∀i,analyticOrderAt (fun s=>value (jointPhysical w) H c a q (h i s) G)
            ((Fin.cons t (x i):Vec 3) (T i).ix)=(m i:ℕ∞))→∑i,m i≤B:=by
  obtain ⟨ε,ep,U,un,op,cap'⟩:=guarded_pitch w _ inside H L ord c
  refine ⟨ε,ep,U,un,op,?_⟩
  filter_upwards [weighted_original_orders sf w base v inside (by decide:0<1) H c a F G] with u hu
  apply hu.mono;intro s hs
  obtain ⟨O,oh,oo,B,est⟩:=hs
  refine ⟨O,oh,oo,B,?_⟩
  intro t tn ts y yu q cq I inst x inj xo xu xy T
  apply est q I (fun i=>Fin.cons t (x i)) _ _ (fun i=>cap' t (x i) y (xu i) yu tn ts (xy i) q cq) T
  · intro i j eq;apply inj;funext k;simpa using congrFun eq k.succ
  · intro i;apply inter_mem (oo.mem_nhds (xo i));exact ((continuous_apply (0:Fin 3)).isOpen_preimage _ isOpen_ne).mem_nhds (by simpa using tn)

theorem fast_rows (w:WeightedContact V)(H:Rows b n):∀i j,(H*w.H) i j≠0→scaleWeights w j≤w.b:=by
  intro i j _;unfold scaleWeights;split <;> first | exact w.gap.le | rfl

theorem slow_rows (w:WeightedContact V)(H:Rows b n)(sup:∀i j,(H*w.H) i j≠0→j∈w.slow):
    ∀i j,(H*w.H) i j≠0→scaleWeights w j≤w.a:=by
  intro i j h;simp [scaleWeights,sup i j h]

end EACJensen16.Raw16
end
