module
public import ECCountOriginalThickening16
public import ECCountPhysicalBoxReadout16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.OrdLift16 StrictCone.Freeze15 StrictCone.Freeze15.Rows Return14
variable {n:ℕ}{V W:Set (Point n)}{X:Set (Vec n)}{L:OrdinaryLift V W X}{B:FullBlock L.physical (center L.v)}
theorem window_of_exact_slices (F:ResidualFrame L B){f:(Coord n→ℂ)→ℂ}{R:Point n→Prop}
    (prin:Principal V R f)(cv:ClosedG V)(δ:ℝ)(dp:0<δ)
    (pick:∀ε:ℝ,0<ε→∃c:Vec (n-B.h),Torus c ∧∃K:Set (Point n),IsCompact K∧K⊆fixedSlice (B:=B) ∧
      (∀p∈K,f (coords p)≠0) ∧ (∀p∈K,‖rowR F c p‖≤δ→K∈𝓝[fixedSlice (B:=B)] p)∧
      ∃p∈K,‖rowR F c p‖<ε):Nonempty (Window V R):=by
  classical
  let ε (k:ℕ):=1/((k:ℝ)+1)
  have ep (k):0<ε k:=by dsimp [ε];positivity
  choose c ct K kc ks kg ke p pK low using fun k=>pick (ε k) (ep k)
  choose A ac sub cover ag w wp bound using fun k=>lift_slice F prin.1 cv (c k) (K k) (kc k) (ks k) (kg k) δ dp (ke k)
  let D (k:ℕ):Point n→Vec n:=rowD F (c k) (w k)
  have zim (k:ℕ):‖D k (p k)‖=‖rowR F (c k) (p k)‖:=by
    have h:rowH (B:=B) (p k)=0:=sub_eq_zero.mpr (ks k (pK k)).2
    dsimp only [D];rw [rowD_norm _ _ _ (wp k).le,h,norm_zero,mul_zero,max_eq_right (norm_nonneg _)]
  refine ⟨⟨A,p,D,D,δ,dp,ac,sub,fun k=>cover k (pK k),fun k q qa=>prin.2.2 _ (sub k qa) (ag k q qa),
    fun k q qa=>rowD_graph F _ (ct k) _ (wp k) q (cv.1 _ (sub k qa)),?_,?_,bound,?_,?_⟩⟩
  · intro k q qa;exact (rows_analytic F _ _ _ (cv.1 _ (sub k qa))).2.2.continuousAt.continuousWithinAt
  · intro k q qa;exact (rows_analytic F _ _ _ (cv.1 _ (sub k qa))).2.2.eventually_analyticAt.mono (fun z h=>h.differentiableAt)
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun k=>norm_nonneg _) (fun k=>(zim k).le.trans (low k).le)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · intro e he;exact .of_forall (fun k p _=>by simpa using he)
end EAC.ResultI.Phase15
end

