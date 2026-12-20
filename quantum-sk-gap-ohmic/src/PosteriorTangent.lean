module
public import PosteriorClock


/-! Columns -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

abbrev SiteX (n : ℕ) := Fin (n+1)
abbrev TestX (n : ℕ) := ↥(tests (Field n))
abbrev ColX (n : ℕ) := SiteX n → TestX n

def atX (w : ColX n) (x : Field n) : Field n := fun i => (w i).val x
def liftX (A : MoveOp n) (w : ColX n) : ColX n := fun i => A (w i)
def actX (W : Sq n) (w : ColX n) : ColX n := fun i => ∑ j, W i j • w j

theorem testSum {I : Type} (s : Finset I) (f : I → TestX n) (x : Field n) :
    (∑ i ∈ s, f i).val x = ∑ i ∈ s, (f i).val x := by
  rw [Submodule.coe_sum,Finset.sum_apply]

theorem actAt (W : Sq n) (w : ColX n) (x : Field n) :
    atX (actX W w) x = W.mulVec (atX w x) := by
  ext i
  rw [atX,actX,testSum]
  rfl

theorem actLift (W : Sq n) (w : ColX n) (A : MoveOp n) :
    actX W (liftX A w) = liftX A (actX W w) := by
  funext i
  simp only [actX,liftX,map_sum,map_smul]

theorem testSumCap (w : ColX n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x i, |atX w x i| ≤ C := by
  choose c a b using fun i => testCapX (w i)
  exact ⟨∑ i, c i,sum_nonneg (fun i _ => (a i).le),fun x i =>
    (b i x).trans (single_le_sum (fun j _ => (a j).le) (mem_univ i))⟩

variable (D : MeshData n)
def WX := root D.x D.δ D.K
def BX := bathMatrix D.x D.δ D.K
def CX (x : Field n) := responseAt D.Γ D.δ D.h (fieldOf (WX D) x)
def eX := eu D.Γ D.δ
def bX := bu D.K D.δ
def appliedX (H : FineX D) := insertLinks (op (WX D) D.a D.d H.m D.h)
  (freeMatrix D.Γ D.δ D.x)
def multX (H : FineX D) (v : ColX n) : ColX n :=
  fun i => ∑ j, appliedX D H i j (v j)
def colStart (H : FineX D) (j : SiteX n) : ColX n :=
  fun i => appliedX D H i j (constTest _)
def linkX (H : FineX D) (A : MoveOp n) (w : ColX n) : ColX n :=
  multX D H (actX (BX D) (liftX A w))

theorem multAt (H : FineX D) (v : ColX n) (x : Field n) :
    atX (multX D H v) x = (CX D x).mulVec (atX v x) := by
  ext i
  rw [atX,multX,testSum]
  simp only [appliedX,applied]
  rfl

theorem startColAt (H : FineX D) (j : SiteX n) (x : Field n) (i : SiteX n) :
    atX (colStart D H j) x i = CX D x i j := by
  rw [atX,colStart,appliedX,applied]
  exact mul_one _

theorem linkAt (H : FineX D) (A : MoveOp n) (v : ColX n) (x : Field n) :
    atX (linkX D H A v) x = (CX D x).mulVec ((BX D).mulVec (atX (liftX A v) x)) := by
  rw [linkX,multAt,actAt]

theorem cxSymm (x : Field n) : (CX D x)ᵀ = CX D x := by
  ext i j
  exact congrArg (D.δ * ·) (cov_symm _ j i)
theorem factorX : WX D * (WX D)ᵀ = BX D := factor D.x D.d D.sk

theorem linkPull (H : FineX D) (A : MoveOp n) (v : ColX n) (x : Field n) :
    atX (actX (WX D)ᵀ (linkX D H A v)) x =
    (gainX D x).mulVec (atX (liftX A (actX (WX D)ᵀ v)) x) := by
  rw [actAt,linkAt,← actLift,actAt,← factorX]
  simp only [gainX,mulVec_mulVec,Matrix.mul_assoc]
  rfl

end Marked
end
end

/-! Smooth -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

structure TangentX (v : TestX n) (w : ColX n) : Prop where
  diff : Differentiable ℝ v.val
  grad : ∀ x i, partials v.val x i = atX w x i

theorem derivX {v : TestX n} {w : ColX n} (a : TangentX v w) (x y : Field n) :
    fderiv ℝ v.val x y = atX w x ⬝ᵥ y := by
  have e : y = ∑ i, y i • (Pi.single i 1 : Field n) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [e,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,← a.grad]
  exact mul_comm _ _

theorem tangentNorm {v : TestX n} {w : ColX n} (a : TangentX v w) :
    ∃ C : ℝ, ∀ x, ‖fderiv ℝ v.val x‖ ≤ C := by
  obtain ⟨B,l,h⟩ := testSumCap w
  refine ⟨∑ _i : SiteX n, B,fun x => ContinuousLinearMap.opNorm_le_bound _
    (sum_nonneg fun _ _ => l) (fun y => ?_)⟩
  rw [derivX a,Real.norm_eq_abs,Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_mul (h x i) ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm y i)) (abs_nonneg _) l

def smoothX (r : ℝ) (v : TestX n) (x : Field n) :=
  ∫ z, v.val (x + r • z) ∂gaussian n

theorem smoothDeriv (r : ℝ) {v : TestX n} {w : ColX n} (a : TangentX v w) (x : Field n) :
    DifferentiableAt ℝ (smoothX r v) x ∧
    ∀ i, partials (smoothX r v) x i = smoothX r (w i) x := by
  have := gaussian_prob n
  obtain ⟨C,h⟩ := tangentNorm a
  let F := fun x z => v.val (x + r • z)
  let G := fun x z => fderiv ℝ v.val (x + r • z)
  have m (y : Field n) : Measurable (fun z => y + r • z) := by fun_prop
  have p : AEStronglyMeasurable (G x) (gaussian n) :=
    ((measurable_fderiv ℝ v.val).comp (m x)).aestronglyMeasurable
  have b (y z : Field n) : ‖G y z‖ ≤ C := h _
  have j : Integrable (G x) (gaussian n) :=
    (integrable_const C).mono' p (ae_of_all _ (b x))
  obtain ⟨M,_,g⟩ := testCapX v
  have e (y z : Field n) : HasFDerivAt (fun x => F x z) (G y z) y := by
    have i := (a.diff (y+r • z)).hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (r • z))
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using i
  have d : HasFDerivAt (smoothX r v) (∫ z, G x z ∂gaussian n) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=gaussian n)
      (F:=F) (F':=G) (s:=Set.univ) (bound:=fun _ => C) univ_mem
      (Eventually.of_forall fun y => (v.property.1.comp (m y)).aestronglyMeasurable)
      (boundInt (v.property.1.comp (m x)) (C:=M) (fun z => g _)) p
      (ae_of_all _ fun z y _ => b y z) (integrable_const _) (ae_of_all _ fun z y _ => e y z)
  refine ⟨d.differentiableAt,fun i => ?_⟩
  rw [partials,d.fderiv,ContinuousLinearMap.integral_apply j]
  exact integral_congr_ae (ae_of_all _ fun z => a.grad (x + r • z) i)

end Marked
end
end

/-! Propagate -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)

theorem centerDiff : Differentiable ℝ (centerX D) := by
  have f : Differentiable ℝ (force (n:=n) D.Γ D.δ D.h) :=
    differentiable_pi.mpr (force_diff D.a D.d D.h)
  have g : Differentiable ℝ (fieldOf (root D.x D.δ D.K)) := by
    unfold fieldOf mulVec dotProduct
    fun_prop
  unfold centerX mulVec dotProduct
  fun_prop

def meanMove (t : ℝ) (x : Field n) := decayX t • x + (1-decayX t) • centerX D x
def meanJac (t : ℝ) (x : Field n) : Sq n := decayX t • (1 : Sq n) + (1-decayX t) • gainX D x

theorem meanAlong (t : ℝ) {v : ℝ → Field n} {w : Field n} {s : ℝ} (e : HasDerivAt v w s) :
    HasDerivAt (fun y => meanMove D t (v y)) ((meanJac D t (v s)).mulVec w) s := by
  rw [meanJac,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec]
  exact (e.const_smul (decayX t)).add ((centerAlong D e).const_smul (1-decayX t))

def pushCol (H : FineX D) (t : ℝ) (w : ColX n) : ColX n :=
  decayX t • liftX (evolveX D t) w + (1-decayX t) • linkX D H (evolveX D t) w

theorem atAdd (w v : ColX n) (x : Field n) : atX (w+v) x = atX w x + atX v x := rfl
theorem atSM (c : ℝ) (w : ColX n) (x : Field n) : atX (c • w) x = c • atX w x := rfl

theorem pullStep (H : FineX D) (t : ℝ) (w : ColX n) (x : Field n) :
    atX (actX (WX D)ᵀ (pushCol D H t w)) x =
      (meanJac D t x).mulVec (atX (liftX (evolveX D t) (actX (WX D)ᵀ w)) x) := by
  have q := linkPull D H (evolveX D t) w x
  rw [actAt] at q
  rw [actAt,pushCol,atAdd,atSM,atSM,mulVec_add,mulVec_smul,mulVec_smul,q,
    meanJac,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,← actLift,actAt]

theorem evolveTangent (H : FineX D) (t : ℝ) {v : TestX n} {w : ColX n}
    (a : TangentX v (actX (WX D)ᵀ w)) :
    TangentX (evolveX D t v) (actX (WX D)ᵀ (pushCol D H t w)) := by
  have e (f : TestX n) :
      (evolveX D t f).val = (smoothX (kickX t) f) ∘ (meanMove D t) := by
    funext x
    simp only [evolveVal,Function.comp_apply,nextX,moveExpand,meanMove,smoothX]
  have d : Differentiable ℝ (smoothX (kickX t) v) := fun x => (smoothDeriv _ a x).1
  have m : Differentiable ℝ (meanMove D t) := by
    have := centerDiff D
    unfold meanMove
    fun_prop
  have l := d.comp m
  rw [← e] at l
  refine ⟨l,fun x i => ?_⟩
  have b := along d (meanAlong D t (shifted x i))
  have f : shift x i 0 = x := by ext; simp [shift]
  rw [f] at b
  have r := partial_deriv l x i
  rw [e] at r
  rw [e,r.unique b,pullStep]
  let y := atX (liftX (evolveX D t) (actX (WX D)ᵀ w)) x
  have j (k : SiteX n) : partials (smoothX (kickX t) v) (meanMove D t x) k = y k := by
    rw [(smoothDeriv _ a _).2]
    unfold y atX liftX
    rw [e]
    rfl
  have sym : (meanJac D t x)ᵀ = meanJac D t x := by
    rw [meanJac,transpose_add,transpose_smul,transpose_one,transpose_smul,gainSymm]
  simp_rw [j,mulVec_single_one]
  change (meanJac D t x).vecMul y i = (meanJac D t x).mulVec y i
  rw [← mulVec_transpose,sym]

end Marked
end
end

/-! Seed -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)

theorem centeredFormula (j : SiteX n) :
    centeredForce D.Γ D.δ D.h D.K D.x j = fun x =>
      force D.Γ D.δ D.h (fieldOf (WX D) x) j - Real.sqrt D.δ * mean (spinX D) j := by
  funext x
  rw [centeredForce,mul_sub]
  rfl

theorem fieldDiffX : Differentiable ℝ (fieldOf (WX D)) := by
  unfold fieldOf mulVec dotProduct
  fun_prop

theorem centeredDiff (j : SiteX n) :
    Differentiable ℝ (centeredForce D.Γ D.δ D.h D.K D.x j) := by
  rw [centeredFormula]
  exact ((force_diff D.a D.d D.h j).comp (fieldDiffX D)).sub_const _

def observableX (j : SiteX n) : TestX n :=
  ⟨centeredForce D.Γ D.δ D.h D.K D.x j,(centeredDiff D j).continuous.measurable,
   Real.sqrt D.δ * (1 + |mean (spinX D) j|),by
    intro x
    rw [centeredForce,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact (abs_sub _ _).trans (add_le_add (mean_le (draw_pos D x) (draw_sum D x) j) le_rfl)⟩

theorem observableMean (j : SiteX n) : (∫ x, (observableX D j).val x ∂lawX D) = 0 :=
  force_zero D.a D.d D.h D.sk D.x j

theorem seedTangent (H : FineX D) (j : SiteX n) :
    TangentX (observableX D j) (actX (WX D)ᵀ (colStart D H j)) := by
  refine ⟨centeredDiff D j,fun x i => ?_⟩
  have a := matrixAlongX (WX D) (shifted x i)
  have u := (along_force D.a D.d D.h a j).sub_const (Real.sqrt D.δ * mean (spinX D) j)
  have h : shift x i 0 = x := by ext; simp [shift]
  rw [h,mulVec_single_one] at u
  have e := partial_deriv (centeredDiff D j) x i
  rw [centeredFormula] at e
  change partials (centeredForce D.Γ D.δ D.h D.K D.x j) x i = _
  rw [centeredFormula,e.unique u,actAt]
  change ((CX D x).mulVec ((WX D).col i)) j = _
  simp only [mulVec,dotProduct,col_apply,transpose_apply,startColAt]
  apply sum_congr rfl
  intro k _
  have r : CX D x j k = CX D x k j := congrArg (fun B : Sq n => B k j) (cxSymm D x)
  rw [r,mul_comm]

def evolvedCol (H : FineX D) (t : ℝ) (j : SiteX n) (k : ℕ) : ColX n :=
  (pushCol D H t)^[k] (colStart D H j)

theorem evolvedNext (H : FineX D) (t : ℝ) (j : SiteX n) (k : ℕ) :
    evolvedCol D H t j (k+1) = pushCol D H t (evolvedCol D H t j k) :=
  Function.iterate_succ_apply' _ _ _

theorem powerTangent (H : FineX D) (t : ℝ) (j : SiteX n) (k : ℕ) :
    TangentX ((evolveX D t ^ k) (observableX D j)) (actX (WX D)ᵀ (evolvedCol D H t j k)) := by
  induction k with
  | zero => exact seedTangent D H j
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,evolvedNext]
    exact evolveTangent D H t ih

end Marked
end
end

/-! ColumnBound -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

def ColCap (v : ColX n) (M : ℝ) := ∀ x i, |atX v x i| ≤ M
def KeepsX (A : MoveOp n) := ∀ (v : TestX n) (C : ℝ), (∀ x, |v.val x| ≤ C) →
  ∀ x, |(A v).val x| ≤ C

variable (D : MeshData n)

theorem capTransfer {A : MoveOp n} (a : KeepsX A) {v : ColX n} {M : ℝ} (b : ColCap v M) :
    ColCap (liftX A v) M := fun x i => a _ M (fun z => b z i) x

theorem rowCap {A : Sq n} (a : nn A) {K : ℝ} (b : ∀ i, ∑ j, A i j ≤ K)
    {v : Field n} {M : ℝ} (m : 0 ≤ M) (h : ∀ i, |v i| ≤ M) (i : SiteX n) :
    |A.mulVec v i| ≤ K * M := by
  change |∑ j, A i j * v j| ≤ _
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (b i) m)
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_of_nonneg (a _ _)]
  exact mul_le_mul_of_nonneg_left (h _) (a _ _)

theorem marginX (H : FineX D) : Margin (freeMatrix D.Γ D.δ D.x) (BX D) (eX D) (bX D) :=
  margin D.a D.d (bath_profile D.sk H.hi) H.m H.fine
theorem thetaNN (H : FineX D) : 0 ≤ thetaX D :=
  mul_nonneg (marginX D H).e0 (marginX D H).b0

theorem cxRow (H : FineX D) (x : Field n) :
    nn (CX D x) ∧ ∀ i, ∑ j, CX D x i j ≤ eX D := by
  have h := response_bounds D.a D.d H.m D.h (fieldOf (WX D) x)
  exact ⟨h.1,fun i => (sum_le_sum fun j _ => h.2 i j).trans ((marginX D H).er _)⟩

theorem initialCap (H : FineX D) (j : SiteX n) : ColCap (colStart D H j) (eX D) := by
  intro x i
  have h := cxRow D H x
  rw [startColAt,abs_of_nonneg (h.1 i j)]
  exact (single_le_sum (fun k _ => h.1 i k) (mem_univ j)).trans (h.2 i)

theorem afterLinkCap (H : FineX D) {A : MoveOp n} (a : KeepsX A)
    {v : ColX n} {M : ℝ} (l : 0 ≤ M) (b : ColCap v M) :
    ColCap (linkX D H A v) (thetaX D*M) := by
  intro x i
  have k : nn (BX D) := fun _ _ => mul_nonneg D.d.le ((spectral_basic D.sk).2 _)
  have p := marginX D H
  have r := cxRow D H x
  rw [linkAt,show thetaX D = eX D * bX D by rfl,mul_assoc]
  exact rowCap r.1 r.2 (mul_nonneg p.b0 l)
    (rowCap k p.br l (capTransfer a b x)) i

theorem keepsEvolve (t : ℝ) : KeepsX (evolveX D t) :=
  fun _ _ b => evolveBound D t b

def dropX (t : ℝ) := 1-decayX t
def dampX (t : ℝ) := decayX t + dropX t * thetaX D
theorem dropNN (t : ℝ) : 0 ≤ dropX t := sub_nonneg.mpr (decayRange t).2
theorem dropPos {t : ℝ} (l : 0 < t) : 0 < dropX t := by
  rw [dropX,sub_pos,decayX,max_eq_left l.le,Real.exp_lt_one_iff]
  exact neg_neg_of_pos l
theorem dampRange (H : FineX D) {t : ℝ} (a : 0 < t) : dampX D t ∈ Set.Ico (0:ℝ) 1 := by
  have h : thetaX D < 1 := H.fine
  have p := dropPos a
  refine ⟨add_nonneg (decayRange t).1.le (mul_nonneg p.le (thetaNN D H)),?_⟩
  unfold dampX
  have g := mul_lt_of_lt_one_right p h
  unfold dropX at *
  linarith

theorem pushCap (H : FineX D) (t : ℝ) {v : ColX n} {M : ℝ} (l : 0 ≤ M) (b : ColCap v M) :
    ColCap (pushCol D H t v) (dampX D t*M) := by
  intro x i
  have a := capTransfer (keepsEvolve D t) b x i
  have r := afterLinkCap D H (keepsEvolve D t) l b x i
  rw [pushCol,atAdd,atSM,atSM,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (decayRange t).1,abs_of_nonneg (sub_nonneg.mpr (decayRange t).2),dampX,add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left a (decayRange t).1.le)
    (mul_le_mul_of_nonneg_left r (dropNN t))

theorem evolvedCap (H : FineX D) {t : ℝ} (a : 0 < t) (j : SiteX n) (k : ℕ) :
    ColCap (evolvedCol D H t j k) (dampX D t ^ k * eX D) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    exact initialCap D H j
  | succ k ih =>
    rw [evolvedNext,pow_succ',mul_assoc]
    exact pushCap D H t (mul_nonneg (pow_nonneg (dampRange D H a).1 k) (marginX D H).e0) ih

end Marked
end
end

#print Marked.TangentX
#check Marked.testSum
#print axioms Marked.testSum
#check Marked.actAt
#print axioms Marked.actAt
#check Marked.actLift
#print axioms Marked.actLift
#check Marked.testSumCap
#print axioms Marked.testSumCap
#check Marked.multAt
#print axioms Marked.multAt
#check Marked.startColAt
#print axioms Marked.startColAt
#check Marked.linkAt
#print axioms Marked.linkAt
#check Marked.cxSymm
#print axioms Marked.cxSymm
#check Marked.factorX
#print axioms Marked.factorX
#check Marked.linkPull
#print axioms Marked.linkPull
#check Marked.derivX
#print axioms Marked.derivX
#check Marked.tangentNorm
#print axioms Marked.tangentNorm
#check Marked.smoothDeriv
#print axioms Marked.smoothDeriv
#check Marked.centerDiff
#print axioms Marked.centerDiff
#check Marked.meanAlong
#print axioms Marked.meanAlong
#check Marked.atAdd
#print axioms Marked.atAdd
#check Marked.atSM
#print axioms Marked.atSM
#check Marked.pullStep
#print axioms Marked.pullStep
#check Marked.evolveTangent
#print axioms Marked.evolveTangent
#check Marked.centeredFormula
#print axioms Marked.centeredFormula
#check Marked.fieldDiffX
#print axioms Marked.fieldDiffX
#check Marked.centeredDiff
#print axioms Marked.centeredDiff
#check Marked.observableMean
#print axioms Marked.observableMean
#check Marked.seedTangent
#print axioms Marked.seedTangent
#check Marked.evolvedNext
#print axioms Marked.evolvedNext
#check Marked.powerTangent
#print axioms Marked.powerTangent
#check Marked.capTransfer
#print axioms Marked.capTransfer
#check Marked.rowCap
#print axioms Marked.rowCap
#check Marked.marginX
#print axioms Marked.marginX
#check Marked.thetaNN
#print axioms Marked.thetaNN
#check Marked.cxRow
#print axioms Marked.cxRow
#check Marked.initialCap
#print axioms Marked.initialCap
#check Marked.afterLinkCap
#print axioms Marked.afterLinkCap
#check Marked.keepsEvolve
#print axioms Marked.keepsEvolve
#check Marked.dropNN
#print axioms Marked.dropNN
#check Marked.dropPos
#print axioms Marked.dropPos
#check Marked.dampRange
#print axioms Marked.dampRange
#check Marked.pushCap
#print axioms Marked.pushCap
#check Marked.evolvedCap
#print axioms Marked.evolvedCap
