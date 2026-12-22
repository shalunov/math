module
public import WeightedPhysicalCollar16
public import WeightedIntrinsicBank16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory MeromorphicOn MeromorphicAt
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
variable {F G:PhysPlane→ℂ}{p:PhysPlane}{A:FullPointNormalization F p}
def TestCollar.raw (C:TestCollar A G)(χ:PhysPlane→ℝ)(i:Fin A.atlas.size):ℝ:=
  ∑t∈bank (G∘A.branch i) 0 (C.r i),(orderAt (G∘A.branch i) 0 (C.r i) t:ℝ)*χ (A.branch i t)
theorem TestCollar.counts (C:TestCollar A G){χ:PhysPlane→ℝ}(ss:support χ⊆C.O)(nn:∀q,0≤χ q):
    fullTestedMass F G (fun q=>ENNReal.ofReal (χ q))=ENNReal.ofReal (∑i,C.raw χ i):=by
  let ω(q:PhysPlane):ℝ≥0∞:=ENNReal.ofReal (χ q)
  have supp:support ω⊆C.O:=by intro q m;apply ss;intro zero;exact m (by simp [ω,zero])
  have r(i):0≤C.raw χ i:=Finset.sum_nonneg (fun t _=>mul_nonneg (by exact_mod_cast (show 0≤orderAt (G∘A.branch i) 0 (C.r i) t from (C.an i).divisor_nonneg t)) (nn _))
  rw [C.exactMass ω supp,ENNReal.ofReal_sum_of_nonneg (fun i _=>r i)]
  have center:ω p*(A.mass G:ℝ≥0∞)=∑i,ω p*((analyticOrderAt (G∘A.branch i) 0).toNat:ℝ≥0∞):=by
    change ω p*((∑i,_:ℕ):ℝ≥0∞)=_;push_cast;rw [Finset.mul_sum]
  rw [center,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  let g:=G∘A.branch i;let γ:=A.branch i
  have s:support (ω∘γ)⊆closedBall (0:ℂ) (C.r i):=by
    intro t m;rw [mem_closedBall,dist_zero_right];exact ((C.lift i t (supp m)).trans (half_lt_self (C.pos i))).le
  have eq:=bank_split_center (C.pos i).le (C.an i) s (C.sub i)
  have ec:ω (γ 0)=ω p:=congrArg ω (A.br0 i)
  change ω p*((analyticOrderAt g 0).toNat:ℝ≥0∞)+_ = _
  rw [←ec];apply eq.trans
  rw [TestCollar.raw,ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl;intro t tm
    have nz:0≤orderAt g 0 (C.r i) t:=(C.an i).divisor_nonneg t
    rw [ENNReal.ofReal_mul (by exact_mod_cast nz),mul_comm]
    congr 1
    have eg:(orderAt g 0 (C.r i) t).toNat=(orderAt g 0 (C.r i) t):=Int.toNat_of_nonneg nz
    have realEq:((orderAt g 0 (C.r i) t:ℤ):ℝ)=((orderAt g 0 (C.r i) t).toNat:ℝ):=by exact_mod_cast eg.symm
    change ((orderAt g 0 (C.r i) t).toNat:ℝ≥0∞)=ENNReal.ofReal ((orderAt g 0 (C.r i) t:ℤ):ℝ)
    rw [realEq];simp
  · intro t _;exact mul_nonneg (by exact_mod_cast (show 0≤orderAt g 0 (C.r i) t from (C.an i).divisor_nonneg t)) (nn _)
theorem local_canonical_truncation:
    ∃K:ℝ,1≤K ∧ ∀{F G:PhysPlane→ℂ}{p:PhysPlane}(A:FullPointNormalization F p),AnalyticAt ℂ G p→
    ∃C:TestCollar A G,∀χ:PhysPlane→ℝ,support χ⊆C.O→(∀q,0≤χ q)→ContDiff ℝ 2 χ→∀a:ℝ,
    |(2*Real.pi)*(fullTestedMass F G (fun q=>ENNReal.ofReal (χ q))).toReal-
       ∑i,∫z,testLap (χ∘A.branch i) z*cutPotential a (G∘A.branch i) z|≤
       K*∑i,∫z in {t|t∈tsupport (χ∘A.branch i) ∧ ‖G (A.branch i t)‖≤Real.exp (a+1)},|testFlux (χ∘A.branch i) (G∘A.branch i) z|:=by
  obtain ⟨K,kp,est⟩:=truncation_all_branches
  refine ⟨K,kp,?_⟩;intro F G p A ag
  let C:TestCollar A G:=(test_collar A ag).some
  refine ⟨C,?_⟩;intro χ s n sc a
  have r(i):0≤C.raw χ i:=Finset.sum_nonneg (fun t _=>mul_nonneg (by exact_mod_cast (show 0≤orderAt (G∘A.branch i) 0 (C.r i) t from (C.an i).divisor_nonneg t)) (n _))
  rw [C.counts s n,ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _=>r i)),Finset.mul_sum,←Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  rw [Finset.mul_sum];apply Finset.sum_le_sum;intro i _
  have tests:=C.pull sc s i;exact est (C.an i) tests.1 tests.2.1 tests.2.2 a
end EAC.ResultI.Weighted15.Divisor16
end
