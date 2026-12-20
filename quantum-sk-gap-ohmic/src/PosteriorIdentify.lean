module
public import PosteriorGreen


/-! Expansion -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def wordX (H : FineX D) (j : SiteX n) (r : ℕ) : ColX n :=
  fun i => term (op (WX D) D.a D.d H.m D.h) (freeMatrix D.Γ D.δ D.x) (BX D)
    (TX D H) r i j (constTest _)

theorem wordZero (H : FineX D) (j : SiteX n) : wordX D H j 0 = colStart D H j := by
  funext i
  rw [wordX,term,pow_zero,one_mul]
  rfl

theorem wordStep (H : FineX D) (j : SiteX n) (r : ℕ) :
    wordX D H j (r+1) = linkX D H (TX D H) (wordX D H j r) := by
  funext i
  rw [wordX,term_step,LinearMap.sum_apply]
  unfold linkX multX
  apply sum_congr rfl
  intro k _
  rw [LinearMap.sum_apply,actX,map_sum]
  apply sum_congr rfl
  intro l _
  rw [map_smul,LinearMap.smul_apply,Module.End.mul_apply,Module.End.mul_apply,
    appliedX,insertLinks,of_apply,LinearMap.smul_apply,smul_smul]
  rw [mul_comm (BX D k l)]
  rfl

theorem linkSum (H : FineX D) (A : MoveOp n) (v : ℕ → ColX n) (r : ℕ) :
    linkX D H A (∑ k ∈ range r, v k) = ∑ k ∈ range r, linkX D H A (v k) := by
  funext i
  simp only [linkX,multX,actX,liftX,Finset.sum_apply,map_sum,Finset.smul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]

theorem approxTerms (H : FineX D) (j : SiteX n) (r : ℕ) :
    approxX D H (TX D H) j r = ∑ k ∈ range r, wordX D H j k := by
  induction r with
  | zero => rw [range_zero,sum_empty]; rfl
  | succ r ih =>
    rw [approxNext,ih,linkSum,sum_range_succ',wordZero,add_comm]
    simp_rw [wordStep]

def readX (H : FineX D) (j : SiteX n) (r : ℕ) :=
  linkX D H (TX D H) (approxX D H (TX D H) j r)

theorem readTerms (H : FineX D) (j : SiteX n) (r : ℕ) :
    readX D H j r = ∑ k ∈ range r, wordX D H j (k+1) := by
  rw [readX,approxTerms,linkSum]
  simp_rw [wordStep]

theorem readAt (H : FineX D) (i j : SiteX n) (r : ℕ) (x : Field n) :
    atX (readX D H j r) x i =
    (seedX D H i).grad x ⬝ᵥ ((WX D)ᵀ.mulVec (atX (idealGrad D H j r) x)) := by
  change _ = atX (actX (WX D)ᵀ (colStart D H i)) x ⬝ᵥ _
  rw [actAt,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,transpose_transpose,
    mulVec_mulVec,factorX,dotProduct_comm,readX,linkAt]
  change (CX D x).mulVec ((BX D).mulVec (atX (idealGrad D H j r) x)) i = _
  simp only [mulVec,dotProduct,startColAt]
  apply sum_congr rfl
  intro k _
  rw [show CX D x i k = CX D x k i from congrArg (fun A : Sq n => A k i) (cxSymm D x)]

end Marked
end
end

/-! Compress -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
theorem approxCap (H : FineX D) (j : SiteX n) (r : ℕ) :
    ColCap (approxX D H (TX D H) j r) (opBoundX D) := by
  induction r with
  | zero =>
    intro x i
    change |(0:ℝ)| ≤ _
    rw [abs_zero]
    exact opBoundNN D H
  | succ r ih =>
    intro x i
    rw [approxNext,atAdd,Pi.add_apply]
    have p := afterLinkCap D H (txKeeps D H) (opBoundNN D H) ih x i
    have e : (1-thetaX D)*opBoundX D = eX D :=
      mul_div_cancel₀ _ (sub_pos.mpr H.fine).ne'
    exact ((abs_add_le _ _).trans (add_le_add (initialCap D H _ _ _) p)).trans (by linarith)

theorem readLimit (H : FineX D) (i j : SiteX n) (x : Field n) :
    Tendsto (fun r => atX (readX D H j r) x i) atTop
      (𝓝 (energyPair (seedX D H i) (fullGrad D H j) x)) := by
  obtain ⟨R⟩ := getRun D H
  simp only [readAt,energyPair,fullGrad,mulVec,dotProduct]
  apply tendsto_finsetSum
  intro k _
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro u _
  exact (columnLimits D H R j u (tendsto_const_nhds (x:=x))).2.const_mul _

theorem wordLimit (H : FineX D) (i j : SiteX n) :
    Tendsto (fun r => ∑ k ∈ range r, ∫ x, atX (wordX D H j (k+1)) x i ∂lawX D) atTop
      (𝓝 (innerTest (lawX D) (observableX D i) (observableX D j))) := by
  have := lawX_prob D
  rw [covarianceGreen D H]
  have m (r : ℕ) : Measurable (fun x => atX (readX D H j r) x i) :=
    (readX D H j r i).property.1
  have l := tendsto_integral_of_dominated_convergence (μ:=lawX D)
    (F:=fun r x => atX (readX D H j r) x i)
    (f:=energyPair (seedX D H i) (fullGrad D H j)) (fun _ => thetaX D * opBoundX D)
    (fun r => (m r).aestronglyMeasurable) (integrable_const _)
    (fun r => ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans
      (afterLinkCap D H (txKeeps D H) (opBoundNN D H) (approxCap D H j r) x i))
    (ae_of_all _ (readLimit D H i j))
  apply l.congr'
  filter_upwards with r
  simp only [readTerms,atX,Finset.sum_apply,testSum]
  exact integral_finsetSum _ fun k _ => Marked.test_int _ (wordX D H j (k+1) i)

theorem energyExpansion (H : FineX D) (i j : SiteX n) :
    letI := lawX_prob D
    let c := posterior (sampledStation (stationaryX D H))
    let A := op (WX D) D.a D.d H.m D.h
    innerTest (lawX D) (observableX D i) (observableX D j) =
      ∑' r, coeff c A (freeMatrix D.Γ D.δ D.x) (BX D) c.T (r+1) i j := by
  have := lawX_prob D
  intro c A
  have o : ∀ i j, c.ok (A i j) := op_ok (WX D) D.a D.d H.m D.h _
  have q := coeff_sum (normalized_grid D.d (bath_profile D.sk H.hi) _ o)
    (marginX D H) (L:=c.T) (Or.inl rfl) i j
  have a := q.comp_injective (i:=fun k => k+1) (fun _ _ h => Nat.succ.inj h)
  exact tendsto_nhds_unique (wordLimit D H i j) a.hasSum.tendsto_sum_nat

end Marked
end
end

/-! Identification -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

theorem zeroResidual (D : MeshData n) (H : FineX D) :
    letI := posterior_probability D.a D.d D.h D.sk D.x
    Marked.remainder D.a D.d H.m D.h (K:=D.K) (stationaryX D H) = 0 := by
  ext i j
  exact sub_eq_zero.mpr (energyExpansion D H i j)

theorem posteriorIdentification {n : ℕ} {Γ δ : ℝ} {K : ℝ → ℝ} {x : Marked.Field n}
    (a : 0 < Γ) (d : 0 < δ) (m : regular δ x) (h : ℝ) (sk : Spectral K) :
    Integrable K → eu Γ δ * bu K δ < 1 →
    letI := posterior_probability a d h sk x
    ∃ F : Family (noiseLaw Γ δ h K x), Marked.remainder a d m h F = 0 := by
  intro hi fine
  let D : MeshData n := ⟨Γ,δ,h,K,x,a,d,sk⟩
  let H : FineX D := ⟨m,hi,fine⟩
  exact ⟨stationaryX D H,zeroResidual D H⟩

theorem exactRows {Γ : ℝ} {K : ℝ → ℝ} (g : Grid) (a : 0 < Γ) (sk : Spectral K)
    (hi : Integrable K) (h : ℝ) (l : ℕ) (fine : eu Γ (g.step l) * bu K (g.step l) < 1) :
    letI := posterior_probability a (g.pos l) h sk (site g l)
    ∃ F : Family (noiseLaw Γ (g.step l) h K (site g l)),
      let c := posterior (sampledStation F)
      let A := op (root (site g l) (g.step l) K) a (g.pos l) (sites g l) h
      let E := freeMatrix Γ (g.step l) (site g l)
      let B := finiteBath g K l
      finiteProper g a sk h l = response c A E B (c.T-c.D) ∧
      ∀ i, variation (site g l) (finiteProper g a sk h l) i ≤ coarseSeries Γ K (g.step l) := by
  have := posterior_probability a (g.pos l) h sk (site g l)
  obtain ⟨F,k⟩ := posteriorIdentification a (g.pos l) (sites g l) h sk hi fine
  obtain ⟨u,w⟩ := exact_discrepancy g a sk hi h l fine F
  rw [k,mul_zero,zero_mul] at w
  refine ⟨F,sub_eq_zero.mp w,?_⟩
  rw [sub_eq_zero.mp w]
  exact u

end Marked
end
end


#check Marked.wordZero
#print axioms Marked.wordZero
#check Marked.wordStep
#print axioms Marked.wordStep
#check Marked.linkSum
#print axioms Marked.linkSum
#check Marked.approxTerms
#print axioms Marked.approxTerms
#check Marked.readTerms
#print axioms Marked.readTerms
#check Marked.readAt
#print axioms Marked.readAt
#check Marked.approxCap
#print axioms Marked.approxCap
#check Marked.readLimit
#print axioms Marked.readLimit
#check Marked.wordLimit
#print axioms Marked.wordLimit
#check Marked.energyExpansion
#print axioms Marked.energyExpansion
#check Marked.zeroResidual
#print axioms Marked.zeroResidual
#check Marked.posteriorIdentification
#print axioms Marked.posteriorIdentification
#check Marked.exactRows
#print axioms Marked.exactRows
