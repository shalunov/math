module
public import PosteriorTangent


/-! Geom -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

open Real
theorem gapEval (f : ℝ → ℝ) :
    (∫ t, f t ∂gaps) = ∫ t in Ioi (0:ℝ), exp (-t) * f t := by
  have a : Measurable (fun t : ℝ => exp (-1*t)) := by fun_prop
  rw [gaps,integral_withDensity_eq_integral_toReal_smul a.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,neg_one_mul]

theorem gapTail {h : ℝ} (l : 0 < h) (f : ℝ → ℝ) :
    (∫ t, (Ici h).indicator f t ∂gaps) = decayX h * ∫ t, f (t+h) ∂gaps := by
  rw [gapEval,gapEval]
  have k (t : ℝ) : exp (-t) * (Ici h).indicator f t =
      (Ici h).indicator (fun t => exp (-t) * f t) t := by
    by_cases b : t ∈ Ici h <;> simp [b]
  simp_rw [k]
  rw [setIntegral_indicator measurableSet_Ici,inter_eq_right.mpr (Ici_subset_Ioi.mpr l),
    integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self _ h,← integral_const_mul,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases p : 0 < t
  · rw [indicator_of_mem (show t+h ∈ Ioi h by exact lt_add_of_pos_left h p),
      indicator_of_mem (show t ∈ Ioi (0:ℝ) from p),neg_add,exp_add,decayX,max_eq_left l.le]
    ring
  · rw [indicator_of_notMem (show t+h ∉ Ioi h by simpa using p),
      indicator_of_notMem (show t ∉ Ioi (0:ℝ) from p)]

theorem geomGap {h : ℝ} (a : 0 < h) (f : ℕ → ℝ) {C : ℝ} (b : ∀ k, |f k| ≤ C) :
    (∫ t, f (tickX h t) ∂gaps) = dropX h * f 0 +
      decayX h * ∫ t, f (tickX h t+1) ∂gaps := by
  have := gap_probability
  have m : Measurable (tickX h) := (Nat.floor_mono (R:=ℝ)).measurable.comp (measurable_id.div_const h)
  let g := fun t => f (tickX h t)
  let F := fun t => f (tickX h t+1)
  have ig : Integrable g gaps := boundInt ((measurable_of_countable f).comp m) (fun _ => b _)
  have iF : Integrable F gaps := boundInt
    ((measurable_of_countable (fun k => f (k+1))).comp m) (fun _ => b _)
  have l : (fun t => g t - f 0) = (Ici h).indicator (fun t => g t - f 0) := by
    funext t
    by_cases d : h ≤ t
    · exact (indicator_of_mem (show t ∈ Ici h from d) (fun s => g s - f 0)).symm
    rw [indicator_of_notMem (show t ∉ Ici h from d)]
    have p : tickX h t = 0 := Nat.floor_eq_zero.mpr ((div_lt_one a).mpr (not_le.mp d))
    unfold g
    rw [p,sub_self]
  have e : (∫ t, g t - f 0 ∂gaps) = decayX h * ∫ t, F t - f 0 ∂gaps := by
    rw [l,gapTail a]
    congr 1
    apply integral_congr_ae
    filter_upwards [gap_positive] with t q
    simp only [g,F,tickX,add_div,div_self a.ne',Nat.floor_add_one (div_pos q a).le]
  rw [integral_sub ig (integrable_const _),integral_sub iF (integrable_const _),
    integral_const,probReal_univ,one_smul] at e
  change (∫ t, g t ∂gaps) = dropX h*f 0 + decayX h * ∫ t, F t ∂gaps
  unfold dropX
  linarith

end Marked
end
end

/-! DiscreteR -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
theorem jointSlot (h : ℝ) (v : TestX n) :
    Measurable (fun p : Field n × ℝ => slotX D h v p.1 p.2) := by
  have m : Measurable (tickX h) := (Nat.floor_mono (R:=ℝ)).measurable.comp (measurable_id.div_const h)
  have k : Measurable (fun p : ℕ × Field n => ((evolveX D h ^ p.1) v).val p.2) :=
    measurable_from_prod_countable_right fun j => ((evolveX D h ^ j) v).property.1
  exact k.comp ((m.comp measurable_snd).prodMk measurable_fst)

theorem integrableSlot (h : ℝ) (v : TestX n) (x : Field n) :
    Integrable (slotX D h v x) gaps := by
  have := gap_probability
  obtain ⟨C,_,b⟩ := testCapX v
  exact boundInt (slotMeas D h v x) (C:=C) fun t => powerBound D h (tickX h t) b x

def clockX (h : ℝ) : MoveOp n where
  toFun v := ⟨fun x => ∫ t, slotX D h v x t ∂gaps, by
    have := gap_probability
    obtain ⟨C,_,b⟩ := testCapX v
    refine ⟨(StronglyMeasurable.integral_prod_right (ν:=gaps)
      (f:=slotX D h v) (jointSlot D h v).stronglyMeasurable).measurable,C,fun x => ?_⟩
    exact boundAvg (fun t => powerBound D h (tickX h t) b x)⟩
  map_add' v w := by
    apply Subtype.ext
    funext x
    refine Eq.trans ?_ (integral_add (integrableSlot D h v x) (integrableSlot D h w x))
    exact integral_congr_ae (ae_of_all _ fun t => by simp only [slotX,map_add]; rfl)
  map_smul' c v := by
    apply Subtype.ext
    funext x
    refine Eq.trans ?_ (integral_const_mul c (slotX D h v x))
    exact integral_congr_ae (ae_of_all _ fun t => by simp only [slotX,map_smul]; rfl)

theorem clockKeeps (h : ℝ) : KeepsX (clockX D h) := by
  have := gap_probability
  intro v C b x
  exact boundAvg (μ:=gaps) (f:=slotX D h v x) fun t => powerBound D h (tickX h t) b x

theorem clockResolvent {h : ℝ} (a : 0 < h) (v : TestX n) :
    clockX D h v = dropX h • v + decayX h • clockX D h (evolveX D h v) := by
  apply Subtype.ext
  funext x
  obtain ⟨C,_,b⟩ := testCapX v
  have e := geomGap a (fun k => ((evolveX D h ^ k) v).val x)
    (fun k => powerBound D h k b x)
  simp only [pow_succ,Module.End.mul_apply] at e
  exact e

theorem clockSolve {h : ℝ} (a : 0 < h) {w v : TestX n}
    (e : w = dropX h • v + decayX h • evolveX D h w) :
    w = clockX D h v := by
  have z := congrArg (clockX D h) e
  rw [map_add,map_smul,map_smul] at z
  have r := (clockResolvent D a w).symm.trans z
  exact smul_right_injective _ (dropPos a).ne' (add_right_cancel r)

end Marked
end
end

/-! DiscreteGrad -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def gradSum (H : FineX D) (h : ℝ) (j : SiteX n) (N : ℕ) : ColX n :=
  dropX h • ∑ k ∈ range N, evolvedCol D H h j k

def potentialX (h : ℝ) (j : SiteX n) (N : ℕ) : TestX n :=
  dropX h • ∑ k ∈ range N, (evolveX D h ^ k) (observableX D j)

theorem gradNext (H : FineX D) (h : ℝ) (j : SiteX n) (N : ℕ) :
    gradSum D H h j (N+1) = gradSum D H h j N + dropX h • evolvedCol D H h j N := by
  rw [gradSum,gradSum,sum_range_succ,smul_add]

theorem pushLinear (H : FineX D) (t : ℝ) (v w : ColX n) (c : ℝ) :
    pushCol D H t (v+c • w) = pushCol D H t v + c • pushCol D H t w := by
  have l : liftX (evolveX D t) (v+c • w) =
      liftX (evolveX D t) v + c • liftX (evolveX D t) w := by
    funext i
    simp [liftX]
  have k (u p : ColX n) : actX (BX D) (u+c • p) = actX (BX D) u + c • actX (BX D) p := by
    funext i
    simp only [actX,Pi.add_apply,Pi.smul_apply,smul_add,sum_add_distrib,Finset.smul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun j _ => smul_comm _ _ _)
  have g (u p : ColX n) : multX D H (u+c • p) = multX D H u + c • multX D H p := by
    funext i
    simp only [multX,Pi.add_apply,Pi.smul_apply,map_add,map_smul,sum_add_distrib,Finset.smul_sum]
  simp only [pushCol,linkX,l,k,g,smul_add,smul_comm c (decayX t),smul_comm c (1-decayX t)]
  abel

theorem gradRec (H : FineX D) (h : ℝ) (j : SiteX n) (N : ℕ) :
    gradSum D H h j (N+1) = dropX h • colStart D H j + pushCol D H h (gradSum D H h j N) := by
  induction N with
  | zero =>
    have e : gradSum D H h j 0 = 0 := by simp [gradSum]
    have t : pushCol D H h 0 = 0 := by
      funext i
      simp [pushCol,linkX,multX,actX,liftX]
    rw [gradNext,e,t,add_zero,zero_add]
    rfl
  | succ N ih =>
    conv_lhs => rw [gradNext,ih]
    rw [gradNext D H h j N,pushLinear,evolvedNext,add_assoc]

theorem gradientResolvent (H : FineX D) {h : ℝ} (a : 0 < h) (j : SiteX n) (N : ℕ) :
    gradSum D H h j N = liftX (clockX D h) (colStart D H j +
      linkX D H (evolveX D h) (gradSum D H h j N) - evolvedCol D H h j N) := by
  have r := (gradNext D H h j N).symm.trans (gradRec D H h j N)
  rw [pushCol] at r
  have z : gradSum D H h j N =
      dropX h • (colStart D H j + linkX D H (evolveX D h) (gradSum D H h j N) -
        evolvedCol D H h j N) + decayX h • liftX (evolveX D h) (gradSum D H h j N) := by
    rw [smul_sub,smul_add]
    refine (eq_sub_iff_add_eq.mpr r).trans ?_
    unfold dropX
    abel
  funext i
  exact clockSolve D a (congrFun z i)

theorem potentialResidual (h : ℝ) (j : SiteX n) (N : ℕ) :
    potentialX D h j N - evolveX D h (potentialX D h j N) =
      dropX h • (observableX D j - (evolveX D h ^ N) (observableX D j)) := by
  unfold potentialX
  rw [map_smul,map_sum]
  have e := congrArg (fun x : TestX n => dropX h • x)
    (sum_range_sub' (fun i => (evolveX D h ^ i) (observableX D j)) N)
  simpa only [smul_sub,sum_sub_distrib,pow_succ',Module.End.mul_apply,pow_zero,Module.End.one_apply] using e

end Marked
end
end

/-! Potential -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)

def opBoundX := eX D / (1-thetaX D)

theorem opBoundNN (H : FineX D) : 0 ≤ opBoundX D :=
  div_nonneg (marginX D H).e0 (sub_nonneg.mpr H.fine.le)

theorem gradCap (H : FineX D) (h : ℝ) (j : SiteX n) (N : ℕ) :
    ColCap (gradSum D H h j N) (opBoundX D) := by
  have r : (1-thetaX D)*opBoundX D = eX D :=
    mul_div_cancel₀ _ (sub_pos.mpr H.fine).ne'
  induction N with
  | zero =>
    intro x i
    simp [gradSum,atX,opBoundNN D H]
  | succ N ih =>
    intro x i
    rw [gradRec,atAdd,atSM,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (dropNN h)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (initialCap D H j x i) (dropNN h))
      (pushCap D H h (opBoundNN D H) ih x i)).trans ?_
    unfold dampX dropX
    linarith only [r,congrArg (fun y => decayX h * y) r]

theorem tangentLinear {f g : TestX n} {v w : ColX n} (c : ℝ)
    (l : TangentX f (actX (WX D)ᵀ v)) (r : TangentX g (actX (WX D)ᵀ w)) :
    TangentX (f + c • g) (actX (WX D)ᵀ (v + c • w)) := by
  have d : Differentiable ℝ (f+c • g : TestX n).val := l.diff.add (r.diff.const_smul c)
  refine ⟨d, fun x i => ?_⟩
  have p := partial_deriv d x i
  have q := (partial_deriv l.diff x i).add ((partial_deriv r.diff x i).const_mul c)
  rw [p.unique q,l.grad,r.grad,actAt,actAt,actAt,atAdd,atSM,mulVec_add,mulVec_smul]
  rfl

theorem potentialTangent (H : FineX D) (h : ℝ) (j : SiteX n) (N : ℕ) :
    TangentX (potentialX D h j N) (actX (WX D)ᵀ (gradSum D H h j N)) := by
  induction N with
  | zero =>
    simp only [potentialX,gradSum,range_zero,sum_empty,smul_zero]
    refine ⟨differentiable_const _,fun x i => ?_⟩
    rw [actAt]
    have z : atX (0 : ColX n) x = 0 := rfl
    rw [z,mulVec_zero]
    change partials (fun _ => (0:ℝ)) x i = 0
    simp [partials]
  | succ N ih =>
    rw [gradNext,potentialX,sum_range_succ,smul_add]
    exact tangentLinear D _ ih (powerTangent D H _ _ _)

end Marked
end
end


#check Marked.gapEval
#print axioms Marked.gapEval
#check Marked.gapTail
#print axioms Marked.gapTail
#check Marked.geomGap
#print axioms Marked.geomGap
#check Marked.jointSlot
#print axioms Marked.jointSlot
#check Marked.integrableSlot
#print axioms Marked.integrableSlot
#check Marked.clockKeeps
#print axioms Marked.clockKeeps
#check Marked.clockResolvent
#print axioms Marked.clockResolvent
#check Marked.clockSolve
#print axioms Marked.clockSolve
#check Marked.gradNext
#print axioms Marked.gradNext
#check Marked.pushLinear
#print axioms Marked.pushLinear
#check Marked.gradRec
#print axioms Marked.gradRec
#check Marked.gradientResolvent
#print axioms Marked.gradientResolvent
#check Marked.potentialResidual
#print axioms Marked.potentialResidual
#check Marked.opBoundNN
#print axioms Marked.opBoundNN
#check Marked.gradCap
#print axioms Marked.gradCap
#check Marked.tangentLinear
#print axioms Marked.tangentLinear
#check Marked.potentialTangent
#print axioms Marked.potentialTangent
