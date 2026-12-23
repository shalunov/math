module
public import PrintedFinitePermutationPrices
public import QuotaCoupling
public import QuotaFeas
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Piecewise
public import PrintedLocallyFiniteModels
import all SharpRepairFrontierMaps
@[expose] public section
open Set Filter Function MeasureTheory Matrix Topology ProbabilityTheory
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.LocalRank
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Capacity
open InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.FinitePermutation
noncomputable section

noncomputable local instance : MetricSpace Cantor := TopologicalSpace.metrizableSpaceMetric _

theorem continuous_wordPair (n : ℕ) : Continuous (wordPair n) := by
  have h : Continuous (tapePrefix n) :=
    continuous_pi fun i =>by simpa only [tapePrefix] using (continuous_apply (A:=fun _ : ℕ=>Bool) i.val)
  exact (h.comp continuous_fst).prodMk (h.comp continuous_snd)

theorem prefix_oscillation {w : (Cantor×Cantor)→ℝ} (cw : Continuous w) {ε : ℝ} (ep : 0<ε) :
    ∃ n : ℕ,∀ x y,wordPair n x=wordPair n y → |w x-w y|<ε := by
  let A : Set ((Cantor×Cantor)×(Cantor×Cantor)) := {z | ε≤|w z.1-w z.2|}
  let B (n : ℕ) : Set ((Cantor×Cantor)×(Cantor×Cantor)) := {z | wordPair n z.1=wordPair n z.2}
  have hA : IsCompact A :=
    (isClosed_le continuous_const (((cw.comp continuous_fst).sub (cw.comp continuous_snd)).abs)).isCompact
  have hB (n : ℕ) : IsClosed (B n) :=
    isClosed_eq ((continuous_wordPair n).comp continuous_fst) ((continuous_wordPair n).comp continuous_snd)
  have hb : Antitone B := by
    intro m n h z hz
    have hi := congrArg Prod.fst hz
    have hj := congrArg Prod.snd hz
    refine Prod.ext ?_ ?_
    · funext k
      have eq := congrFun hi (Fin.castLE h k)
      simpa only [wordPair,tapePrefix,Fin.val_castLE] using eq
    · funext k
      have eq := congrFun hj (Fin.castLE h k)
      simpa only [wordPair,tapePrefix,Fin.val_castLE] using eq
  have hd : Disjoint A (⋂ n,B n) := Set.disjoint_left.2 fun z hz hu=>by
    have h : z.1=z.2 := by
      refine Prod.ext ?_ ?_
      · funext i
        exact congrFun (congrArg Prod.fst (mem_iInter.1 hu (i+1))) ⟨i,Nat.lt_succ_self _⟩
      · funext i
        exact congrFun (congrArg Prod.snd (mem_iInter.1 hu (i+1))) ⟨i,Nat.lt_succ_self _⟩
    have ha : ε≤|w z.1-w z.2| := hz
    rw [h,sub_self,abs_zero] at ha
    exact (not_le_of_gt ep) ha
  obtain ⟨n,hn⟩ := hA.elim_directed_family_closed B hB hd
    (fun i j=>⟨max i j,hb (le_max_left _ _),hb (le_max_right _ _)⟩)
  refine ⟨n,fun x y he=>lt_of_not_ge ?_⟩
  exact fun e=>Set.disjoint_left.1 hn (show (x,y)∈A from e) (show (x,y)∈B n from he)

def wordRepresentative {n : ℕ} (a : Word n) : Cantor := shiftFillingPrefix (fun _=>false) a

@[simp] theorem wordRepresentative_prefix {n : ℕ} (a : Word n) :
    tapePrefix n (wordRepresentative a)=a := by
  have h := shiftFillingPrefix_fits (fun _=>false) a
  funext j
  have e := congrFun h j
  simp only [shift] at e
  simpa [wordRepresentative] using e

theorem osc_on_representative {w : (Cantor×Cantor)→ℝ} {n : ℕ} {ε : ℝ}
    (osc : ∀ x y,wordPair n x=wordPair n y → |w x-w y|<ε) (z : Cantor×Cantor) :
    |w z-w (wordRepresentative (tapePrefix n z.1),wordRepresentative (tapePrefix n z.2))|<ε := by
  apply osc
  simp [wordPair]

def closedDiffScore (F : Set Cantor) (w : (Cantor×Cantor)→ℝ) : Cantor×Cantor→ℝ :=
  (xorDifference ⁻¹' F).indicator w

theorem continuously_weighted_closedShift_Borel (F : Set Cantor) (hF : IsClosed F)
    (w : (Cantor×Cantor)→ℝ) (mw : Measurable w) :
    Measurable (closedDiffScore F w) :=
  mw.indicator (measurable_xorDifference hF.measurableSet)

theorem closedDiffScore_bounds (F : Set Cantor) (w : (Cantor×Cantor)→ℝ)
    (bw : ∀ z,0≤w z ∧ w z≤1) (z : Cantor×Cantor) :
    0≤closedDiffScore F w z ∧ closedDiffScore F w z≤1 := by
  unfold closedDiffScore
  by_cases h : xorDifference z∈F
  · exact indicator_of_mem (show z∈xorDifference ⁻¹' F from h) w ▸ bw z
  · exact (indicator_of_notMem (show z∉xorDifference ⁻¹' F from h) w).symm ▸ ⟨le_rfl,zero_le_one⟩

/-- Build a finite receiver from arbitrary closed support, not a prescribed
finite bank. The cost is sampled on words and paid only when a real
support shift matches the target prefix. -/
def selectOnPrefix (F : Set Cantor) {n : ℕ} (a b : Word n) : Cantor := by
  classical
  exact if h : ∃ s∈F, shift (tapePrefix n s) a=b then h.choose else shiftFillingPrefix a b

theorem selectOnPrefix_fits (F : Set Cantor) {n : ℕ} (a b : Word n) :
    shift (tapePrefix n (selectOnPrefix F a b)) a=b := by
  unfold selectOnPrefix
  split
  · exact ‹∃ s∈F,shift (tapePrefix n s) a=b›.choose_spec.2
  · exact shiftFillingPrefix_fits a b

theorem selectOnPrefix_mem_iff (F : Set Cantor) {n : ℕ} (a b : Word n) :
    selectOnPrefix F a b∈F ↔ ∃ s∈F,shift (tapePrefix n s) a=b := by
  refine ⟨fun h=>⟨_,h,selectOnPrefix_fits F a b⟩,fun h=>?_⟩
  rw [selectOnPrefix,dite_eq_left h]
  exact h.choose_spec.1

def supportWordPrice (F : Set Cantor) (w : (Cantor×Cantor)→ℝ) {n : ℕ} (a b : Word n) : ℝ := by
  classical
  exact if selectOnPrefix F a b∈F then w (wordRepresentative a,wordRepresentative b) else 0

theorem supportWordPrice_bounds (F : Set Cantor) (w : (Cantor×Cantor)→ℝ)
    (bw : ∀ z,0≤w z ∧ w z≤1) {n : ℕ} (a b : Word n) :
    0≤supportWordPrice F w a b ∧ supportWordPrice F w a b≤1 := by
  unfold supportWordPrice
  split
  · exact bw _
  · exact ⟨le_rfl,zero_le_one⟩

theorem supportWordPrice_upper (F : Set Cantor) {w : (Cantor×Cantor)→ℝ} {ε : ℝ} {n : ℕ}
    (ep : 0<ε) (bw : ∀ z,0≤w z ∧ w z≤1)
    (osc : ∀ x y,wordPair n x=wordPair n y → |w x-w y|<ε) (z : Cantor×Cantor) :
    closedDiffScore F w z≤supportWordPrice F w (tapePrefix n z.1) (tapePrefix n z.2)+ε := by
  classical
  by_cases h : xorDifference z∈F
  · have i := (selectOnPrefix_mem_iff F (tapePrefix n z.1) (tapePrefix n z.2)).2
      ⟨xorDifference z,h,(xorDifference_on_prefix n z).symm⟩
    unfold closedDiffScore supportWordPrice
    rw [indicator_of_mem (show z∈xorDifference ⁻¹' F from h),ite_eq_left i]
    linarith [(abs_lt.1 (osc_on_representative osc z)).2]
  · have e := (supportWordPrice_bounds F w bw (tapePrefix n z.1) (tapePrefix n z.2)).1
    rw [closedDiffScore,indicator_of_notMem (show z∉xorDifference ⁻¹' F from h)]
    linarith

theorem supportWordPrice_lower (F : Set Cantor) {w : (Cantor×Cantor)→ℝ} {ε : ℝ} {n : ℕ}
    (ep : 0<ε) (osc : ∀ x y,wordPair n x=wordPair n y → |w x-w y|<ε)
    (σ : Equiv.Perm (Word n)) (φ : FiniteClopenTranslation)
    (hφ : ∀ x,φ x=shift (selectOnPrefix F (tapePrefix n x) (σ (tapePrefix n x))) x)
    (x : Cantor) :
    supportWordPrice F w (tapePrefix n x) (σ (tapePrefix n x))≤closedDiffScore F w (x,φ x)+ε := by
  let s := selectOnPrefix F (tapePrefix n x) (σ (tapePrefix n x))
  have he : xorDifference (x,φ x)=s := (hφ x) ▸ xorDifference_replayShift (s,x)
  have epair : tapePrefix n (φ x)=σ (tapePrefix n x) := by
    rw [hφ,tapePrefix_shift]
    exact selectOnPrefix_fits F _ _
  by_cases h : s∈F
  · have j : (x,φ x)∈xorDifference ⁻¹' F := by change xorDifference (x,φ x)∈F; simpa only [he] using h
    rw [closedDiffScore,indicator_of_mem j, supportWordPrice,ite_eq_left h]
    have hh := (abs_lt.1 (osc_on_representative osc (x,φ x))).1
    simp only [epair] at hh
    linarith
  · have j : (x,φ x)∉xorDifference ⁻¹' F := by change xorDifference (x,φ x)∉F; simpa only [he] using h
    rw [closedDiffScore,indicator_of_notMem j,supportWordPrice,ite_eq_right h]
    linarith

#print axioms prefix_oscillation
#print axioms supportWordPrice_upper
#print axioms supportWordPrice_lower
end
end InvariantsUniversality.Transport.LocalRank

@[expose] public section
open Set Filter Function MeasureTheory Matrix Topology ProbabilityTheory
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.LocalRank
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Capacity
open InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.FinitePermutation
noncomputable section
noncomputable local instance : MetricSpace Cantor := TopologicalSpace.metrizableSpaceMetric _

theorem integral_wordPair_matrix (n : ℕ) (p : CompactQuotaLaw cantorProb cantorProb)
    (d : Word n×Word n→ℝ) (bd : ∀ z,0≤d z ∧ d z≤1) :
    (∫ z,d (wordPair n z) ∂p.measure)=
      wordCellMass n*(∑ a,∑ b,wordMatrix n p a b*d (a,b)) := by
  have dI : Integrable d (p.measure.map (wordPair n)) :=
    integrable_unitBound _ (measurable_of_countable d).aemeasurable bd
  rw [← integral_map (measurable_wordPair n).aemeasurable dI.aestronglyMeasurable,
    integral_fintype dI,Fintype.sum_prod_type]
  simp only [smul_eq_mul,Finset.mul_sum,wordMatrix,Measure.real,
    Measure.map_apply (measurable_wordPair n) (measurableSet_singleton _)]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  field_simp [(wordCellMass_pos n).ne']

theorem integral_wordPermutation (n : ℕ) (σ : Equiv.Perm (Word n)) (d : Word n×Word n→ℝ)
    (bd : ∀ z,0≤d z ∧ d z≤1) :
    (∫ x,d (tapePrefix n x,σ (tapePrefix n x)) ∂cantorHaar)=
        wordCellMass n*∑ a,d (a,σ a) := by
  have mi : Measurable (fun a=>d (a,σ a)) := measurable_of_countable _
  have ii := integrable_unitBound (cantorHaar.map (tapePrefix n)) mi.aemeasurable (fun a=>bd (a,σ a))
  rw [← integral_map (measurable_tapePrefix_perm n).aemeasurable ii.aestronglyMeasurable,
    integral_fintype ii,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have ea : (cantorHaar.map (tapePrefix n)).real {a}=wordCellMass n := by
    rw [Measure.real,Measure.map_apply (measurable_tapePrefix_perm n) (measurableSet_singleton a)]
    exact equal_wordCell_mass a _
  rw [ea,smul_eq_mul]

theorem weighted_closedSupport_near_physical
    (F : Set Cantor) (hF : IsClosed F) (w : (Cantor×Cantor)→ℝ) (cw : Continuous w)
    (bw : ∀ z,0≤w z ∧ w z≤1) (p : CompactQuotaLaw cantorProb cantorProb)
    (ε : ℝ) (ep : 0<ε) :
    ∃ φ : FiniteClopenTranslation,
      (∫ z,closedDiffScore F w z ∂p.measure)≤
        (∫ x,closedDiffScore F w (x,φ x) ∂cantorHaar)+ε := by
  let e := ε/2
  have he : 0<e := by dsimp [e]; positivity
  obtain ⟨n,osc⟩ := prefix_oscillation cw he
  let d (u : Word n×Word n) := supportWordPrice F w u.1 u.2
  have bd (u : Word n×Word n) : 0≤d u ∧ d u≤1 := supportWordPrice_bounds F w bw _ _
  obtain ⟨σ,hσ⟩ := stock_finite_assignment (Word n) (wordMatrix n p) (fun a b=>d (a,b))
    (wordMatrix_nonneg n p) (wordMatrix_row n p) (wordMatrix_col n p)
  obtain ⟨φ,hφ⟩ := physical_prefix_permutation n σ (fun a=>selectOnPrefix F a (σ a))
    (fun a=>selectOnPrefix_fits F a (σ a))
  let S := closedDiffScore F w
  have mS : Measurable S := continuously_weighted_closedShift_Borel F hF w cw.measurable
  have bS : ∀ z,0≤S z ∧ S z≤1 := closedDiffScore_bounds F w bw
  let B (z : Cantor×Cantor) := d (wordPair n z)
  have bB : Integrable B p.measure := integrable_unitBound p.measure
    ((measurable_of_countable d).comp (measurable_wordPair n)).aemeasurable (fun z=>bd _)
  have h1 : (∫ z,S z ∂p.measure)≤(∫ z,B z ∂p.measure)+e := by
    have i := integral_mono (integrable_unitBound p.measure mS.aemeasurable bS)
      (bB.add (integrable_const e)) (supportWordPrice_upper F he bw osc)
    rwa [integral_add' bB (integrable_const e),integral_const,probReal_univ,one_smul] at i
  have h2 : (∫ z,B z ∂p.measure)≤∫ x,d (tapePrefix n x,σ (tapePrefix n x)) ∂cantorHaar := by
    rw [show (∫ z,B z ∂p.measure)=_ from integral_wordPair_matrix n p d bd,integral_wordPermutation n σ d bd]
    exact mul_le_mul_of_nonneg_left hσ (wordCellMass_pos n).le
  have ig : Integrable (fun x=>S (x,φ x)) cantorHaar :=
    integrable_unitBound cantorHaar (mS.comp (measurable_id.prodMk φ.map.continuous_toFun.measurable)).aemeasurable
      (fun x=>bS (x,φ x))
  have h3 : (∫ x,d (tapePrefix n x,σ (tapePrefix n x)) ∂cantorHaar)≤
      (∫ x,S (x,φ x) ∂cantorHaar)+e := by
    have hD : Integrable (fun x=>d (tapePrefix n x,σ (tapePrefix n x))) cantorHaar :=
      integrable_unitBound cantorHaar ((measurable_of_countable (fun a=>d (a,σ a))).comp
        (measurable_tapePrefix_perm n)).aemeasurable (fun x=>bd _)
    have i := integral_mono hD (ig.add (integrable_const e)) (supportWordPrice_lower F he osc σ φ hφ)
    rwa [integral_add' ig (integrable_const e),integral_const,probReal_univ,one_smul] at i
  exact ⟨φ,by change (∫ z,S z ∂p.measure)≤(∫ x,S (x,φ x) ∂cantorHaar)+ε
              dsimp [e] at h1 h3
              linarith⟩

def physicalPermutationCoupling (φ : FiniteClopenTranslation) :
    CompactQuotaLaw cantorProb cantorProb := by
  let h (x : Cantor) := (x,φ x)
  have mh : Measurable h := measurable_id.prodMk φ.map.continuous_toFun.measurable
  let p := cantorProb.map h
  have pf : p.map Prod.fst=cantorProb := by
    apply Subtype.ext
    change (cantorHaar.map h).map Prod.fst=cantorHaar
    rw [Measure.map_map measurable_fst mh]
    exact Measure.map_id
  have ps : p.map Prod.snd=cantorProb := by
    apply Subtype.ext
    change (cantorHaar.map h).map Prod.snd=cantorHaar
    rw [Measure.map_map measurable_snd mh]
    exact (preserves_fair_of_finiteClopenTranslation φ).map_eq
  exact ⟨p,pf,ps⟩

theorem physicalPermutationCoupling_integral (φ : FiniteClopenTranslation)
    (g : (Cantor×Cantor)→ℝ) (mg : Measurable g) :
    (∫ z,g z ∂(physicalPermutationCoupling φ).measure)=
        ∫ x,g (x,φ x) ∂cantorHaar := by
  change (∫ z,g z ∂cantorHaar.map (fun x=>(x,φ x)))=_
  exact integral_map (measurable_id.prodMk φ.map.continuous_toFun.measurable).aemeasurable mg.aestronglyMeasurable

#print axioms weighted_closedSupport_near_physical
#print axioms physicalPermutationCoupling_integral
end
end InvariantsUniversality.Transport.LocalRank

@[expose] public section
open Set Filter Function MeasureTheory Matrix Topology ProbabilityTheory
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.LocalRank
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Capacity
open InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.FinitePermutation
noncomputable section
noncomputable local instance : MetricSpace Cantor := TopologicalSpace.metrizableSpaceMetric _

def wordSample (n : ℕ) (w : (Cantor×Cantor)→ℝ) (z : Cantor×Cantor) : ℝ :=
  w (wordRepresentative (tapePrefix n z.1),wordRepresentative (tapePrefix n z.2))

theorem measurable_wordSample (n : ℕ) (w : (Cantor×Cantor)→ℝ) : Measurable (wordSample n w) :=
  (measurable_of_countable (fun u : Word n×Word n =>w (wordRepresentative u.1,wordRepresentative u.2))).comp
    (measurable_wordPair n)

theorem upperSemicontinuous_nonneg_mul {S : Type*} [TopologicalSpace S]
    (u : S→ℝ) (hu : UpperSemicontinuous u) (a : ℝ) (ha : 0≤a) :
    UpperSemicontinuous (fun p=>a*u p) := by
  rcases ha.eq_or_lt with e|e
  · subst a
    simpa using (upperSemicontinuous_const : UpperSemicontinuous (fun _ : S=>(0:ℝ)))
  · rw [upperSemicontinuous_iff_IsClosed_hypograph]
    have H := hu.IsClosed_hypograph.preimage (continuous_fst.prodMk (continuous_snd.div_const a))
    convert H using 1
    ext x
    change x.2≤a*u x.1 ↔ x.2/a≤u x.1
    rw [div_le_iff₀ e,mul_comm]

theorem approx_closedScore_usc (F : Set Cantor) (hF : IsClosed F)
    (w : (Cantor×Cantor)→ℝ) (bw : ∀ z,0≤w z ∧ w z≤1) (n : ℕ) :
    UpperSemicontinuous (fun p : CompactQuotaLaw cantorProb cantorProb=>
      ∫ z,closedDiffScore F (wordSample n w) z ∂p.measure) := by
  classical
  let J := Word n×Word n
  let D (v : J) := (xorDifference ⁻¹' F) ∩ (wordPair n ⁻¹' {v})
  let r (v : J) := w (wordRepresentative v.1,wordRepresentative v.2)
  have dC (v : J) : IsClosed (D v) :=
    (hF.preimage continuous_shift_pair).inter (isClosed_singleton.preimage (continuous_wordPair n))
  let V (v : J) (p : CompactQuotaLaw cantorProb cantorProb) := (p.measure.real (D v))
  have hs (v : J) : UpperSemicontinuous (V v) := by
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro t
    exact ((upperSemicontinuous_iff_isClosed_preimage.1
      (probability_measureReal_closed_usc (D v) (dC v)) t)).preimage continuous_subtype_val
  have e (z : Cantor×Cantor) : closedDiffScore F (wordSample n w) z =
      ∑ v : J,(D v).indicator (fun _=>r v) z := by
    by_cases h : xorDifference z∈F
    · have hx : z∈D (wordPair n z) := ⟨h,rfl⟩
      rw [closedDiffScore,indicator_of_mem (show z∈xorDifference ⁻¹' F from h),
        Finset.sum_eq_single_of_mem (wordPair n z) (Finset.mem_univ _),
        indicator_of_mem hx]
      · rfl
      · intro v _ ne
        exact indicator_of_notMem (show z∉D v from fun q=>ne q.2.symm) _
    · rw [closedDiffScore,indicator_of_notMem (show z∉xorDifference ⁻¹' F from h),Finset.sum_eq_zero]
      intro v _
      exact indicator_of_notMem (show z∉D v from fun q=>h q.1) _
  have eq (p : CompactQuotaLaw cantorProb cantorProb) :
      (∫ z,closedDiffScore F (wordSample n w) z ∂p.measure)=∑ v : J,r v*V v p := by
    rw [integral_congr_ae (Eventually.of_forall e),integral_finsetSum _ (fun v _=>
      (integrable_const (r v)).indicator (dC v).measurableSet)]
    apply Finset.sum_congr rfl
    intro u _
    rw [integral_indicator (dC u).measurableSet,integral_const,smul_eq_mul,
      measureReal_restrict_apply MeasurableSet.univ,univ_inter,mul_comm]
  simp_rw [eq]
  exact upperSemicontinuous_sum fun u _=>upperSemicontinuous_nonneg_mul _ (hs u) _ (bw _).1

theorem compactCoupling_weighted_closedDiffScore_usc
    (F : Set Cantor) (hF : IsClosed F) (w : (Cantor×Cantor)→ℝ) (cw : Continuous w)
    (bw : ∀ z,0≤w z ∧ w z≤1) :
    UpperSemicontinuous (fun p : CompactQuotaLaw cantorProb cantorProb=>
      ∫ z,closedDiffScore F w z ∂p.measure) := by
  let u (p : CompactQuotaLaw cantorProb cantorProb) :=
    ∫ z,closedDiffScore F w z ∂p.measure
  change UpperSemicontinuous u
  intro p t h
  let ε := (t-u p)/3
  have ep : 0<ε := by dsimp [ε]; linarith
  obtain ⟨n,osc⟩ := prefix_oscillation cw ep
  let v (q : CompactQuotaLaw cantorProb cantorProb) :=
    ∫ z,closedDiffScore F (wordSample n w) z ∂q.measure
  have bound (q : CompactQuotaLaw cantorProb cantorProb) : |u q-v q|≤ε := by
    let a := closedDiffScore F w
    let b := closedDiffScore F (wordSample n w)
    have ai : Integrable a q.measure :=
      integrable_unitBound q.measure
        (continuously_weighted_closedShift_Borel F hF w cw.measurable).aemeasurable
        (closedDiffScore_bounds F w bw)
    have bi : Integrable b q.measure :=
      integrable_unitBound q.measure
        (continuously_weighted_closedShift_Borel F hF _ (measurable_wordSample n w)).aemeasurable
        (closedDiffScore_bounds F _ (fun z=>bw _))
    have e (z : Cantor×Cantor) : |a z-b z|≤ε := by
      classical
      by_cases h : xorDifference z∈F
      · simpa only [a,b,closedDiffScore,indicator_of_mem (show z∈xorDifference ⁻¹' F from h),wordSample]
          using (osc_on_representative osc z).le
      · simpa only [a,b,closedDiffScore,indicator_of_notMem (show z∉xorDifference ⁻¹' F from h),sub_self,abs_zero]
          using ep.le
    have ei := integral_mono ((ai.sub bi).abs) (integrable_const ε) e
    change |(∫ z,a z ∂q.measure)-(∫ z,b z ∂q.measure)|≤ε
    rw [← integral_sub ai bi]
    exact abs_integral_le_integral_abs.trans (by
      simpa only [integral_const,probReal_univ,one_smul,Pi.sub_apply] using ei)
  have nn : v p<t-ε := by
    have a := (abs_le.1 (bound p)).1
    dsimp [ε] at a ⊢
    linarith
  have ev := (approx_closedScore_usc F hF w bw n) p (t-ε) nn
  filter_upwards [ev] with q hq
  change v q<t-ε at hq
  have a := (abs_le.1 (bound q)).2
  linarith

/-- The exact closed-support transport value in the last part of 7.5.2:
one actual Haar coupling attains the value, and the same real is the
supremum over physical finite-clopen-piece translated homeomorphisms. -/
theorem weighted_closedSupport_exact
    (F : Set Cantor) (hF : IsClosed F) (w : (Cantor×Cantor)→ℝ) (cw : Continuous w)
    (bw : ∀ z,0≤w z ∧ w z≤1) :
    ∃ p : CompactQuotaLaw cantorProb cantorProb,
      (∀ q : CompactQuotaLaw cantorProb cantorProb,
        (∫ z,closedDiffScore F w z ∂q.measure)≤∫ z,closedDiffScore F w z ∂p.measure) ∧
      IsLUB (range fun φ : FiniteClopenTranslation=>∫ x,closedDiffScore F w (x,φ x) ∂cantorHaar)
        (∫ z,closedDiffScore F w z ∂p.measure) := by
  let c := closedDiffScore F w
  have hc : UpperSemicontinuous (fun q : CompactQuotaLaw cantorProb cantorProb=>∫ z,c z ∂q.measure) :=
    compactCoupling_weighted_closedDiffScore_usc F hF w cw bw
  obtain ⟨p,hp⟩ := quotaSupport_attained (fun q : CompactQuotaLaw cantorProb cantorProb=>∫ z,c z ∂q.measure) hc
  have hp' (q : CompactQuotaLaw cantorProb cantorProb) :
      (∫ z,c z ∂q.measure)≤∫ z,c z ∂p.measure := hp.1 ▸ hp.2 q
  refine ⟨p,hp',⟨?_,?_⟩⟩
  · rintro _ ⟨φ,rfl⟩
    have e := physicalPermutationCoupling_integral φ c
      (continuously_weighted_closedShift_Borel F hF w cw.measurable)
    change (∫ x,c (x,φ x) ∂cantorHaar)≤∫ z,c z ∂p.measure
    rw [← e]
    exact hp' (physicalPermutationCoupling φ)
  · intro u hu
    apply le_of_forall_pos_le_add
    intro ε ep
    obtain ⟨φ,h⟩ := weighted_closedSupport_near_physical F hF w cw bw p ε ep
    exact h.trans (add_le_add_left (hu (mem_range_self φ)) ε)

#print axioms weighted_closedSupport_exact
end
end InvariantsUniversality.Transport.LocalRank
@[expose] public section
open Set Filter Function MeasureTheory Matrix Topology ProbabilityTheory Metric
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.LocalRank
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.FinitePermutation
open InvariantsUniversality.Transport.OrbitalComposition.LusinRead
noncomputable section
noncomputable local instance : MetricSpace Cantor := TopologicalSpace.metrizableSpaceMetric _

theorem relative_prefix_oscillation {V : Type*} [MetricSpace V]
    (K : Set Cantor) (ck : IsCompact K) (f : Cantor→V) (cf : ContinuousOn f K)
    {δ : ℝ} (hp : 0<δ) :
    ∃ n,∀ x∈K,∀ y∈K,tapePrefix n x=tapePrefix n y → dist (f x) (f y)<δ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let A : Set (K×K) := {z | δ≤dist (f z.1.val) (f z.2.val)}
  let B (n : ℕ) : Set (K×K) := {z | tapePrefix n z.1.val=tapePrefix n z.2.val}
  have cF : Continuous (fun x : K=>f x.val) := continuousOn_iff_continuous_domRestrict.1 cf
  have hA : IsCompact A := (isClosed_le continuous_const
    ((cF.comp continuous_fst).dist (cF.comp continuous_snd))).isCompact
  have cp (n : ℕ) : Continuous (tapePrefix n) := by
    have h := continuous_wordPair n
    exact continuous_fst.comp (h.comp (continuous_id.prodMk (continuous_const (y:=fun _=>false))))
  have bc (n : ℕ) : IsClosed (B n) :=
    isClosed_eq ((cp n).comp (continuous_subtype_val.comp continuous_fst))
      ((cp n).comp (continuous_subtype_val.comp continuous_snd))
  have ba : Antitone B := by
    intro m n hn z hz
    funext k
    have hk := congrFun hz (Fin.castLE hn k)
    simpa only [tapePrefix,Fin.val_castLE] using hk
  have d : Disjoint A (⋂ n,B n) := disjoint_left.2 fun z za zb=>by
    have e : z.1=z.2 := Subtype.ext (funext fun i=>congrFun (mem_iInter.1 zb (i+1)) ⟨i,Nat.lt_succ_self _⟩)
    have a : δ≤dist (f z.1.val) (f z.2.val) := za
    rw [e,dist_self] at a
    exact (not_le_of_gt hp) a
  obtain ⟨n,hn⟩ := hA.elim_directed_family_closed B bc d
    (fun i j=>⟨max i j,ba (le_max_left _ _),ba (le_max_right _ _)⟩)
  exact ⟨n,fun x hx y hy he=>lt_of_not_ge fun a=>disjoint_left.1 hn
    (show (⟨x,hx⟩,⟨y,hy⟩)∈A from a) (show (⟨x,hx⟩,⟨y,hy⟩)∈B n from he)⟩

/-- A Lusin window and actual clopen tables give a continuous mark
approximant; no extension of an arbitrary compact target is used. -/
theorem continuous_mark_near_on_large_compact {V : Type*} [MetricSpace V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V] [Nonempty V]
    (f : Cantor→V) (mf : Measurable f) (ε δ : ℝ) (hε : 0<ε) (hδ : 0<δ) :
    ∃ (K : Set Cantor) (g : Cantor→V), IsCompact K ∧ cantorHaar.real Kᶜ<ε ∧ Continuous g ∧
      ∀ x∈K,dist (f x) (g x)<δ := by
  classical
  obtain ⟨K,ck,cF,eK⟩ := exists_compact_continuousOn_measure_compl_lt cantorHaar f mf
    ((ENNReal.ofReal_pos.2 hε).ne')
  obtain ⟨n,os⟩ := relative_prefix_oscillation K ck f cF hδ
  let g (a : Word n) := if h : ∃ x∈K,tapePrefix n x=a then f h.choose else Classical.arbitrary V
  refine ⟨K,g∘tapePrefix n,ck,?_ ,?_ ,?_⟩
  · have H := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 eK
    simpa only [Measure.real,ENNReal.toReal_ofReal hε.le] using H
  · have h : Continuous (tapePrefix n) :=
      continuous_fst.comp ((continuous_wordPair n).comp (continuous_id.prodMk (continuous_const (y:=fun _=>false))))
    exact (continuous_of_discreteTopology (f:=g)).comp h
  · intro x hx
    have hw : ∃ y∈K,tapePrefix n y=tapePrefix n x := ⟨x,hx,rfl⟩
    simp only [Function.comp_def,g,dite_eq_left hw]
    exact os x hx hw.choose hw.choose_spec.1 hw.choose_spec.2.symm

#print axioms continuous_mark_near_on_large_compact
end
end InvariantsUniversality.Transport.LocalRank

@[expose] public section
open Set Filter Function MeasureTheory Topology ProbabilityTheory Metric
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.LocalRank
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.FinitePermutation
noncomputable section
noncomputable local instance : MetricSpace Cantor := TopologicalSpace.metrizableSpaceMetric _

theorem compact_mark_uniform {A B : Type*} [MetricSpace A] [MetricSpace B]
    [CompactSpace A] [CompactSpace B] {u : (Cantor×Cantor)×(A×B)→ℝ} (cu : Continuous u)
    {e : ℝ} (he : 0<e) :
    ∃ δ : ℝ,0<δ∧∀ z a a' b b',dist a a'<δ→dist b b'<δ→
      |u (z,(a,b))-u (z,(a',b'))|<e := by
  let Z := (Cantor×Cantor) × ((A×B)×(A×B))
  let C : Set Z := {z | e≤|u (z.1,z.2.1)-u (z.1,z.2.2)|}
  let d₁ (z : Z) := dist z.2.1.1 z.2.2.1
  let d₂ (z : Z) := dist z.2.1.2 z.2.2.2
  let r (n : ℕ) : ℝ := 1/(n+1)
  let D (n : ℕ) : Set Z := {z | d₁ z≤r n ∧ d₂ z≤r n}
  have c1 : Continuous (fun z : Z=>u (z.1,z.2.1)) :=
    cu.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have c2 : Continuous (fun z : Z=>u (z.1,z.2.2)) :=
    cu.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have ck : IsCompact C := (isClosed_le continuous_const (c1.sub c2).abs).isCompact
  have ca : Continuous d₁ := by unfold d₁; fun_prop
  have cb : Continuous d₂ := by unfold d₂; fun_prop
  have dc (n : ℕ) : IsClosed (D n) :=
    (isClosed_le ca continuous_const).inter (isClosed_le cb continuous_const)
  have dm : Antitone D := fun i j hij z hz=>
    ⟨hz.1.trans (Nat.one_div_le_one_div hij),hz.2.trans (Nat.one_div_le_one_div hij)⟩
  have dis : Disjoint C (⋂ n,D n) := disjoint_left.2 fun z hc hd=>by
    have pr (n : ℕ) : z∈D n := mem_iInter.1 hd n
    have a : d₁ z≤0 := ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n=>(pr n).1)
    have b : d₂ z≤0 := ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n=>(pr n).2)
    have ea : z.2.1.1=z.2.2.1 := dist_le_zero.1 a
    have eb : z.2.1.2=z.2.2.2 := dist_le_zero.1 b
    have eq : z.2.1=z.2.2 := Prod.ext ea eb
    have hh : e≤|u (z.1,z.2.1)-u (z.1,z.2.2)| := hc
    rw [eq,sub_self,abs_zero] at hh
    exact he.not_ge hh
  obtain ⟨n,hn⟩ := ck.elim_directed_family_closed D dc dis
    (fun m n=>⟨max m n,dm (le_max_left _ _),dm (le_max_right _ _)⟩)
  refine ⟨r n,by dsimp [r]; positivity,fun z a a' b b' ha hb=>lt_of_not_ge ?_⟩
  exact fun h=>disjoint_left.1 hn (show (z,((a,b),(a',b')))∈C from h)
    (show (z,((a,b),(a',b')))∈D n from ⟨ha.le,hb.le⟩)

/-- The fixed Haar marginals make separately Borel marks continuously
readable by arbitrary continuous tests on their combined compact record. -/
theorem continuous_separate_mark_integral {A B : Type*} [MetricSpace A] [MetricSpace B]
    [CompactSpace A] [CompactSpace B] [Nonempty A] [Nonempty B]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    (f : Cantor→A) (g : Cantor→B) (mf : Measurable f) (mg : Measurable g)
    (u : (Cantor×Cantor)×(A×B)→ℝ) (cu : Continuous u) (bu : ∀ z,0≤u z ∧ u z≤1) :
    Continuous (fun s : Cantor=>∫ x,u ((x,shift s x),(f x,g (shift s x))) ∂cantorHaar) := by
  let I (s : Cantor) := ∫ x,u ((x,shift s x),(f x,g (shift s x))) ∂cantorHaar
  change Continuous I
  have approx (ε : ℝ) (hp : 0<ε) : ∃ J : Cantor→ℝ,Continuous J ∧ ∀ s,|I s-J s|<ε := by
    let e := ε/4
    have he : 0<e := by dsimp [e]; positivity
    obtain ⟨δ,hδ,uu⟩ := compact_mark_uniform cu he
    obtain ⟨K,F,kc,kμ,cF,ak⟩ := continuous_mark_near_on_large_compact f mf e δ he hδ
    obtain ⟨L,G,lc,lμ,cG,al⟩ := continuous_mark_near_on_large_compact g mg e δ he hδ
    let J (s : Cantor) := ∫ x,u ((x,shift s x),(F x,G (shift s x))) ∂cantorHaar
    have cX : Continuous (fun z : Cantor×Cantor=>u ((z.2,shift z.1 z.2),(F z.2,G (shift z.1 z.2)))) :=
      cu.comp ((continuous_snd.prodMk continuous_shift_pair).prodMk
        ((cF.comp continuous_snd).prodMk (cG.comp continuous_shift_pair)))
    refine ⟨J,?_,?_⟩
    · simpa only [Measure.restrict_univ] using
        (continuous_parametric_integral_of_continuous (μ:=cantorHaar)
          (s:=univ) cX isCompact_univ)
    · intro s
      let a (x : Cantor) := u ((x,shift s x),(f x,g (shift s x)))
      let b (x : Cantor) := u ((x,shift s x),(F x,G (shift s x)))
      let bad := Kᶜ ∪ (shift s ⁻¹' Lᶜ)
      have km : MeasurableSet Kᶜ := kc.isClosed.measurableSet.compl
      have lm : MeasurableSet Lᶜ := lc.isClosed.measurableSet.compl
      have bm : MeasurableSet bad := km.union (measurable_shift s lm)
      have mb : cantorHaar.real bad≤cantorHaar.real Kᶜ+cantorHaar.real Lᶜ := by
        have e : cantorHaar.real (shift s ⁻¹' Lᶜ)=cantorHaar.real Lᶜ :=
          congrArg ENNReal.toReal ((shift_preserves_fair s).measure_preimage lm.nullMeasurableSet)
        simpa only [bad,e] using (measureReal_union_le (μ:=cantorHaar) Kᶜ (shift s ⁻¹' Lᶜ))
      have ha : Integrable a cantorHaar := integrable_unitBound _
        (cu.measurable.comp ((measurable_id.prodMk (measurable_shift s)).prodMk
          (mf.prodMk (mg.comp (measurable_shift s))))).aemeasurable (fun x=>bu _)
      have hb : Integrable b cantorHaar := integrable_unitBound _
        (cu.measurable.comp ((measurable_id.prodMk (measurable_shift s)).prodMk
          (cF.measurable.prodMk (cG.measurable.comp (measurable_shift s))))).aemeasurable (fun x=>bu _)
      have point (x : Cantor) : |a x-b x|≤e+bad.indicator (fun _=>(1:ℝ)) x := by
        by_cases h : x∈bad
        · rw [indicator_of_mem h]
          have H : |a x-b x|≤1 :=
            abs_le.2 ⟨by linarith [(bu ((x,shift s x),(f x,g (shift s x)))).1,
                (bu ((x,shift s x),(F x,G (shift s x)))).2],
              by linarith [(bu ((x,shift s x),(f x,g (shift s x)))).2,
                (bu ((x,shift s x),(F x,G (shift s x)))).1]⟩
          linarith
        · rw [indicator_of_notMem h,add_zero]
          have hx : x∈K := by by_contra nk; exact h (Or.inl nk)
          have hy : shift s x∈L := by by_contra nk; exact h (Or.inr nk)
          exact (uu (x,shift s x) (f x) (F x) (g (shift s x)) (G (shift s x))
            (ak x hx) (al _ hy)).le
      have H := integral_mono ((ha.sub hb).abs)
        ((integrable_const e).add ((integrable_const 1).indicator bm)) point
      rw [integral_add' (integrable_const e) ((integrable_const (1:ℝ)).indicator bm),
        integral_const,probReal_univ,one_smul,
        show (fun _ : Cantor=>(1:ℝ))=1 from rfl,integral_indicator_one bm] at H
      have ea : |I s-J s|≤e+cantorHaar.real bad := by
        change |(∫ x,a x ∂cantorHaar)-(∫ x,b x ∂cantorHaar)|≤_
        rw [← integral_sub ha hb]
        exact abs_integral_le_integral_abs.trans (by simpa only [Pi.sub_apply] using H)
      dsimp [e] at ea kμ lμ
      linarith
  apply continuous_iff_continuousAt.2
  intro x
  apply Metric.tendsto_nhds.2
  intro ε hp
  obtain ⟨J,cJ,hJ⟩ := approx (ε/3) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.1 cJ.continuousAt) (ε/3) (by positivity)] with y hy
  have e := dist_triangle (I y) (J y) (I x)
  have d := dist_triangle (J y) (J x) (I x)
  have a := hJ y
  have b := hJ x
  simp only [Real.dist_eq] at e d hy ⊢
  rw [abs_sub_comm (J x) (I x)] at d
  linarith

#print axioms continuous_separate_mark_integral
end
end InvariantsUniversality.Transport.LocalRank

@[expose] public section
open Set Filter Function MeasureTheory Topology ProbabilityTheory
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.LocalRank
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.FinitePermutation
noncomputable section
noncomputable local instance : MetricSpace Cantor := TopologicalSpace.metrizableSpaceMetric _

variable {A B Z : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Z]

def readMarkPair (f : Cantor→A) (g : Cantor→B) (s x : Cantor) : (Cantor×Cantor)×(A×B) :=
  ((x,shift s x),(f x,g (shift s x)))

theorem readMarkPair_measurable {f : Cantor→A} {g : Cantor→B}
    (mf : Measurable f) (mg : Measurable g) (s : Cantor) :
    Measurable (readMarkPair f g s) :=
  (measurable_id.prodMk (measurable_shift s)).prodMk (mf.prodMk (mg.comp (measurable_shift s)))

def weightedMarkLaw (f : Cantor→A) (g : Cantor→B) (l : A×B→Z)
    (u : (Cantor×Cantor)×(A×B)→ℝ) (bu : ∀ z,0≤u z ∧ u z≤1) (s : Cantor) : FiniteMeasure Z := by
  let w := (cantorHaar.withDensity (fun x=>ENNReal.ofReal (u (readMarkPair f g s x))))
  have wb : w≤cantorHaar :=
    (withDensity_mono (μ:=cantorHaar) (show (fun x=>ENNReal.ofReal (u (readMarkPair f g s x))) ≤ᵐ[cantorHaar]
      (1 : Cantor→ℝ≥0∞) from Eventually.of_forall fun x=>by
        simpa using ENNReal.ofReal_le_ofReal (bu _).2)).trans_eq withDensity_one
  let _ := isFiniteMeasure_of_le _ wb
  exact ⟨w.map (fun x=>l (f x,g (shift s x))),inferInstance⟩

theorem integral_weightedMarkLaw {f : Cantor→A} {g : Cantor→B} {l : A×B→Z}
    (mf : Measurable f) (mg : Measurable g) (ml : Measurable l)
    (u : (Cantor×Cantor)×(A×B)→ℝ) (mu : Measurable u) (bu : ∀ z,0≤u z ∧ u z≤1)
    (s : Cantor) (a : Z→ℝ) (ma : Measurable a) :
    (∫ y,a y ∂(weightedMarkLaw f g l u bu s : Measure Z))=
      ∫ x,u (readMarkPair f g s x)*a (l (f x,g (shift s x))) ∂cantorHaar := by
  have h : Measurable (fun x=>l (f x,g (shift s x))) := ml.comp (mf.prodMk (mg.comp (measurable_shift s)))
  have p : Measurable (fun x=>ENNReal.ofReal (u (readMarkPair f g s x))) :=
    mu.comp (readMarkPair_measurable mf mg s) |>.ennreal_ofReal
  change (∫ y,a y ∂((cantorHaar.withDensity fun x=>ENNReal.ofReal (u (readMarkPair f g s x))).map
    (fun x=>l (f x,g (shift s x)))))=_
  rw [integral_map h.aemeasurable ma.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul p
      (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (bu _).1,smul_eq_mul]

variable [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B] [Nonempty A] [Nonempty B]
  [BorelSpace A] [BorelSpace B] [MetricSpace Z] [BorelSpace Z]

theorem continuous_marked_finite_law (f : Cantor→A) (g : Cantor→B)
    (mf : Measurable f) (mg : Measurable g) (l : A×B→Z) (cl : Continuous l)
    (u : (Cantor×Cantor)×(A×B)→ℝ) (cu : Continuous u) (bu : ∀ z,0≤u z ∧ u z≤1) :
    Continuous (weightedMarkLaw f g l u bu) := by
  apply continuous_iff_continuousAt.2
  intro s
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.2
  intro a
  let M := ‖a‖
  have mp : 0<2*M+1 := by dsimp [M]; positivity
  let v (z : (Cantor×Cantor)×(A×B)) := u z*a (l z.2)
  let q (z : (Cantor×Cantor)×(A×B)) := (v z+M)/(2*M+1)
  have cv : Continuous v := cu.mul (a.continuous.comp (cl.comp continuous_snd))
  have cq : Continuous q := (cv.add continuous_const).div_const _
  have bv (z : (Cantor×Cantor)×(A×B)) : |v z|≤M := by
    rw [show v z=u z*a (l z.2) from rfl,abs_mul,abs_of_nonneg (bu z).1]
    exact (mul_le_mul_of_nonneg_right (bu z).2 (abs_nonneg _)).trans
      (by simpa only [one_mul,← Real.norm_eq_abs] using a.norm_coe_le_norm (l z.2))
  have bq (z : (Cantor×Cantor)×(A×B)) : 0≤q z ∧ q z≤1 := by
    have h := abs_le.1 (bv z)
    exact ⟨div_nonneg (by linarith) mp.le,(div_le_one mp).2 (by linarith [norm_nonneg a])⟩
  have cc := continuous_separate_mark_integral f g mf mg q cq bq
  have ex (t : Cantor) : (∫ x,a x ∂(weightedMarkLaw f g l u bu t : Measure Z))=
      (2*M+1)*(∫ x,q (readMarkPair f g t x) ∂cantorHaar)-M := by
    rw [integral_weightedMarkLaw mf mg cl.measurable u cu.measurable bu t a a.continuous.measurable]
    change (∫ x,v (readMarkPair f g t x) ∂cantorHaar)=_
    have vi : Integrable (fun x=>v (readMarkPair f g t x)) cantorHaar :=
      Integrable.of_bound (cv.measurable.comp (readMarkPair_measurable mf mg t)).aestronglyMeasurable
        M (Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using bv (readMarkPair f g t x))
    simp only [q,integral_div]
    rw [integral_add vi (integrable_const M),integral_const,probReal_univ,one_smul]
    field_simp [mp.ne']
    ring
  simp_rw [ex]
  exact ((cc.const_mul (2*M+1)).sub continuous_const).continuousAt

theorem continuousOn_normalized_marked_law [Nonempty Z] (f : Cantor→A) (g : Cantor→B)
    (mf : Measurable f) (mg : Measurable g) (l : A×B→Z) (cl : Continuous l)
    (u : (Cantor×Cantor)×(A×B)→ℝ) (cu : Continuous u) (bu : ∀ z,0≤u z ∧ u z≤1) :
    ContinuousOn (fun s=>(weightedMarkLaw f g l u bu s).normalize)
      {s | weightedMarkLaw f g l u bu s≠0} := by
  intro s hs
  exact FiniteMeasure.tendsto_normalize_of_tendsto
    ((continuous_marked_finite_law f g mf mg l cl u cu bu).continuousAt.continuousWithinAt) hs

#print axioms continuous_marked_finite_law
#print axioms continuousOn_normalized_marked_law
end
end InvariantsUniversality.Transport.LocalRank

@[expose] public section
open Set Filter Function MeasureTheory Topology ProbabilityTheory
open scoped ENNReal Topology symmDiff Classical
namespace InvariantsUniversality.Transport.LocalRank
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.FinitePermutation
noncomputable section
noncomputable local instance : MetricSpace Cantor := TopologicalSpace.metrizableSpaceMetric _
abbrev BoundedPrice := Set.Icc (0:ℝ) 1
abbrev PriceMarkedLabel := Cantor×BoundedPrice

def errorScore (T : Set Cantor) (R : Set (Cantor×Cantor)) (h k : Cantor→Cantor)
    (w : (Cantor×Cantor)→ℝ) : (Cantor×Cantor)→ℝ :=
  ((xorDifference ⁻¹' T) ∆ ((fun z : Cantor×Cantor=>(h z.1,k z.2)) ⁻¹' R)).indicator w

theorem errorScore_bounds (T : Set Cantor) (R : Set (Cantor×Cantor)) (h k : Cantor→Cantor)
    (w : (Cantor×Cantor)→ℝ) (bw : ∀ z,0≤w z ∧ w z≤1) (z : Cantor×Cantor) :
    0≤errorScore T R h k w z ∧ errorScore T R h k w z≤1 := by
  by_cases p : z∈(xorDifference ⁻¹' T) ∆ ((fun z : Cantor×Cantor=>(h z.1,k z.2)) ⁻¹' R)
  · simpa only [errorScore,indicator_of_mem p] using bw z
  · simp only [errorScore,indicator_of_notMem p,le_refl,zero_le_one,and_self]

theorem errorScore_on_shift (T : Set Cantor) (R : Set (Cantor×Cantor)) (h k : Cantor→Cantor)
    (w : (Cantor×Cantor)→ℝ) (s x : Cantor) :
    errorScore T R h k w (x,shift s x)=
      if s∈T then ((fun x=>(h x,k (shift s x))) ⁻¹' R)ᶜ.indicator
        (fun x=>w (x,shift s x)) x else ((fun x=>(h x,k (shift s x))) ⁻¹' R).indicator
        (fun x=>w (x,shift s x)) x := by
  classical
  have e : xorDifference (x,shift s x)=s := xorDifference_replayShift (s,x)
  by_cases t : s∈T <;> by_cases r : (h x,k (shift s x))∈R <;>
    simp [errorScore,Set.indicator,mem_symmDiff,e,t,r]

theorem measurable_errorScore_shift (T : Set Cantor) (R : Set (Cantor×Cantor))
    (mR : MeasurableSet R) {h k : Cantor→Cantor} (mh : Measurable h) (mk : Measurable k)
    (w : (Cantor×Cantor)→ℝ) (mw : Measurable w) (s : Cantor) :
    Measurable (fun x=>errorScore T R h k w (x,shift s x)) := by
  classical
  simp_rw [errorScore_on_shift]
  have a : Measurable (fun x=>w (x,shift s x)) := mw.comp (measurable_id.prodMk (measurable_shift s))
  have b : MeasurableSet ((fun x=>(h x,k (shift s x))) ⁻¹' R) :=
    (mh.prodMk (mk.comp (measurable_shift s))) mR
  by_cases he : s∈T
  · simpa only [he,ite_true] using a.indicator b.compl
  · simpa only [he,ite_false] using a.indicator b

def combineMarkPrice (h : Cantor→Cantor) (f : Cantor→ℝ) (bf : ∀ x,0≤f x ∧ f x≤1)
    (x : Cantor) : PriceMarkedLabel := (h x,⟨f x,bf x⟩)

theorem measurable_combineMarkPrice {h : Cantor→Cantor} {f : Cantor→ℝ}
    {bf : ∀ x,0≤f x ∧ f x≤1} (mh : Measurable h) (mf : Measurable f) :
    Measurable (combineMarkPrice h f bf) := mh.prodMk (mf.subtype_mk)

def paidWeight (w : (Cantor×Cantor)→ℝ) (z : (Cantor×Cantor)×(PriceMarkedLabel×PriceMarkedLabel)) :
    ℝ := max 0 (w z.1-z.2.1.2.val-z.2.2.2.val)

theorem continuous_paidWeight {w : (Cantor×Cantor)→ℝ} (cw : Continuous w) :
    Continuous (paidWeight w) := by
  unfold paidWeight
  fun_prop

theorem paidWeight_bounds (w : (Cantor×Cantor)→ℝ) (bw : ∀ z,0≤w z ∧ w z≤1)
    (z : (Cantor×Cantor)×(PriceMarkedLabel×PriceMarkedLabel)) :
    0≤paidWeight w z ∧ paidWeight w z≤1 := by
  refine ⟨le_max_left _ _,max_le zero_le_one ?_⟩
  have a := z.2.1.2.property.1
  have b := z.2.2.2.property.1
  linarith [(bw z.1).2]

def justLabels (z : PriceMarkedLabel×PriceMarkedLabel) : Cantor×Cantor := (z.1.1,z.2.1)

theorem continuous_justLabels : Continuous justLabels :=
  (continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)

def paidLaw (h k : Cantor→Cantor) (f g : Cantor→ℝ) (bf : ∀ x,0≤f x ∧ f x≤1)
    (bg : ∀ x,0≤g x ∧ g x≤1) (w : (Cantor×Cantor)→ℝ) (bw : ∀ z,0≤w z ∧ w z≤1)
    (s : Cantor) : FiniteMeasure (Cantor×Cantor) :=
  weightedMarkLaw (combineMarkPrice h f bf) (combineMarkPrice k g bg)
    justLabels (paidWeight w) (paidWeight_bounds w bw) s

variable {h k : Cantor→Cantor} {f g : Cantor→ℝ}
variable (mh : Measurable h) (mk : Measurable k) (mf : Measurable f) (mg : Measurable g)
variable (bf : ∀ x,0≤f x ∧ f x≤1) (bg : ∀ x,0≤g x ∧ g x≤1)
variable {w : (Cantor×Cantor)→ℝ} (cw : Continuous w) (bw : ∀ z,0≤w z ∧ w z≤1)

include mh mk mf mg cw in
theorem continuous_paidLaw : Continuous (paidLaw h k f g bf bg w bw) := by
  let : CompactSpace BoundedPrice := isCompact_iff_compactSpace.mp isCompact_Icc
  exact continuous_marked_finite_law _ _ (measurable_combineMarkPrice mh mf)
    (measurable_combineMarkPrice mk mg) justLabels continuous_justLabels
    (paidWeight w) (continuous_paidWeight cw) (paidWeight_bounds w bw)

include mh mk mf mg cw in
theorem continuousOn_paidLaw_normalized :
    ContinuousOn (fun s=>(paidLaw h k f g bf bg w bw s).normalize)
      {s | paidLaw h k f g bf bg w bw s≠0} := by
  intro s hs
  exact FiniteMeasure.tendsto_normalize_of_tendsto
    ((continuous_paidLaw mh mk mf mg bf bg cw bw).continuousAt.continuousWithinAt) hs

include mh mk mf mg cw in
theorem paidLaw_evalReal (s : Cantor) {U : Set (Cantor×Cantor)} (mU : MeasurableSet U) :
    (paidLaw h k f g bf bg w bw s : Measure (Cantor×Cantor)).real U =
      ∫ x in (fun x=>(h x,k (shift s x))) ⁻¹' U,max 0 (w (x,shift s x)-f x-g (shift s x)) ∂cantorHaar := by
  let a : (Cantor×Cantor)→ℝ := U.indicator 1
  have ma : Measurable a := measurable_const.indicator mU
  rw [← integral_indicator_one mU]
  change (∫ y,a y ∂(paidLaw h k f g bf bg w bw s : Measure (Cantor×Cantor)))=_
  rw [paidLaw,integral_weightedMarkLaw (measurable_combineMarkPrice mh mf)
    (measurable_combineMarkPrice mk mg) continuous_justLabels.measurable _
    (continuous_paidWeight cw).measurable _ s a ma]
  have mU' : MeasurableSet ((fun x=>(h x,k (shift s x))) ⁻¹' U) :=
    (mh.prodMk (mk.comp (measurable_shift s))) mU
  rw [← integral_indicator mU']
  apply integral_congr_ae
  refine Eventually.of_forall fun x=>?_
  by_cases H : (h x,k (shift s x))∈U
  · simp [paidWeight,readMarkPair,combineMarkPrice,justLabels,a,Set.indicator,H]
  · simp [paidWeight,readMarkPair,combineMarkPrice,justLabels,a,Set.indicator,H]

include mh mk mf mg cw in
theorem paidLaw_zero_implies_covered (s : Cantor) (h0 : paidLaw h k f g bf bg w bw s=0) :
    ∀ᵐ x ∂cantorHaar,w (x,shift s x)≤f x+g (shift s x) := by
  have hh := paidLaw_evalReal mh mk mf mg bf bg cw bw s (U:=univ) MeasurableSet.univ
  rw [h0] at hh
  have hi : (∫ x,max 0 (w (x,shift s x)-f x-g (shift s x)) ∂cantorHaar)=0 := by
    simpa [Measure.real] using hh.symm
  have hI := integrable_unitBound cantorHaar
    (measurable_const.max (((cw.measurable.comp (measurable_id.prodMk (measurable_shift s))).sub mf).sub
      (mg.comp (measurable_shift s)))).aemeasurable (fun x=>
        paidWeight_bounds w bw ((x,shift s x), (combineMarkPrice h f bf x,combineMarkPrice k g bg (shift s x))))
  have H := (integral_eq_zero_iff_of_nonneg (fun x=>le_max_left 0 _) hI).1 hi
  filter_upwards [H] with x hx
  have he : w (x,shift s x)-f x-g (shift s x)≤0 := (le_max_right _ _).trans_eq hx
  linarith

include mh mk mf mg cw in
/-- Covering the actual error makes the normalized paid law read the
truth on every shift with a nonzero paid defect. -/
theorem paidLaw_reads_truth (T : Set Cantor) {R : Set (Cantor×Cantor)} (mR : MeasurableSet R)
    (s : Cantor) (nz : paidLaw h k f g bf bg w bw s≠0)
    (cov : ∀ᵐ x ∂cantorHaar,errorScore T R h k w (x,shift s x)≤f x+g (shift s x)) :
    ((paidLaw h k f g bf bg w bw s).normalize : Measure (Cantor×Cantor)).real R=
      if s∈T then 1 else 0 := by
  classical
  let ν := paidLaw h k f g bf bg w bw s
  have zeroPart (U : Set (Cantor×Cantor)) (mU : MeasurableSet U)
      (bad : ∀ x,(h x,k (shift s x))∈U → errorScore T R h k w (x,shift s x)=w (x,shift s x)) :
      (ν.normalize : Measure (Cantor×Cantor)).real U=0 := by
    have hh := paidLaw_evalReal mh mk mf mg bf bg cw bw s mU
    have hv : ∀ᵐ x ∂cantorHaar.restrict ((fun x=>(h x,k (shift s x))) ⁻¹' U),
        max 0 (w (x,shift s x)-f x-g (shift s x))=0 := by
      have mU' : MeasurableSet ((fun x=>(h x,k (shift s x))) ⁻¹' U) :=
        (mh.prodMk (mk.comp (measurable_shift s))) mU
      have aa : ∀ᵐ x ∂cantorHaar,x∈((fun x=>(h x,k (shift s x))) ⁻¹' U) →
          max 0 (w (x,shift s x)-f x-g (shift s x))=0 := by
        filter_upwards [cov] with x hx hU
        rw [bad x hU] at hx
        exact max_eq_left (by linarith)
      exact (ae_restrict_iff' mU').2 aa
    rw [integral_congr_ae hv,integral_zero] at hh
    change (ν : Measure (Cantor×Cantor)).real U=0 at hh
    change (((ν.normalize : Measure (Cantor×Cantor)) U).toReal)=0
    rw [ν.toMeasure_normalize_eq_of_nonzero nz,Measure.coe_nnreal_smul_apply,ENNReal.toReal_mul]
    change _*(ν : Measure (Cantor×Cantor)).real U=0
    rw [hh,mul_zero]
  by_cases t : s∈T
  · have hz := zeroPart Rᶜ mR.compl (fun x hx=>by
      simp [errorScore_on_shift,t,Set.indicator,show (h x,k (shift s x))∉R from hx])
    have a := measureReal_add_measureReal_compl (μ:=(ν.normalize : Measure (Cantor×Cantor))) mR
    rw [probReal_univ,hz,add_zero] at a
    simpa only [t,ite_true] using a
  · have hz := zeroPart R mR (fun x hx=>by
      simp [errorScore_on_shift,t,Set.indicator,hx])
    simpa only [t,ite_false] using hz

#print axioms continuous_paidLaw
#print axioms paidLaw_zero_implies_covered
#print axioms paidLaw_reads_truth
end
end InvariantsUniversality.Transport.LocalRank
@[expose] public section
open Set Function MeasureTheory Topology TopologicalSpace
namespace InvariantsUniversality.Transport.LocalRank
noncomputable section
abbrev Rank := Ordinal.{0}

/-- The additive Borel hierarchy, with arbitrary lower ranks permitted
at limits and the standard open/closed first level. -/
inductive BorelAdditive {X : Type*} [TopologicalSpace X] : Rank→Set X→Prop
  | openSet {U : Set X} (h : IsOpen U) : BorelAdditive 1 U
  | lowerComplements (a : Rank) (ha : 1<a) (r : ℕ→Rank)
      (hr : ∀ n,1≤r n ∧ r n<a) (A : ℕ→Set X)
      (hA : ∀ n,BorelAdditive (r n) (A n)ᶜ) : BorelAdditive a (⋃ n,A n)

def BorelMultiplicative {X : Type*} [TopologicalSpace X] (a : Rank) (U : Set X) : Prop :=
  BorelAdditive a Uᶜ

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem BorelAdditive.rank_pos {a : Rank} {U : Set X} (h : BorelAdditive a U) : 1≤a := by
  cases h with
  | openSet _=>exact le_rfl
  | lowerComplements _ ha _ _ _ _=>exact ha.le

theorem BorelAdditive.open_of_one {U : Set X} (h : BorelAdditive 1 U) : IsOpen U := by
  cases h with
  | openSet ho=>exact ho
  | lowerComplements _ h _ _ _ _=>exact False.elim ((lt_irrefl _) h)

theorem BorelAdditive.iff_lower_union {a : Rank} (ha : 1<a) {U : Set X} :
    BorelAdditive a U ↔ ∃ (r : ℕ→Rank) (K : ℕ→Set X),
      (∀ n,1≤r n ∧ r n<a) ∧ (∀ n,BorelAdditive (r n) (K n)ᶜ) ∧ U=⋃ n,K n := by
  refine ⟨fun h=>?_,?_⟩
  · cases h with
    | openSet h=>exact False.elim ((lt_irrefl _) ha)
    | lowerComplements _ _ r hr A hA=>exact ⟨r,A,hr,hA,rfl⟩
  · rintro ⟨r,A,hr,hA,rfl⟩
    exact .lowerComplements a ha r hr A hA

theorem BorelAdditive.measurableSet [MeasurableSpace X] [OpensMeasurableSpace X]
    {a : Rank} {U : Set X} (h : BorelAdditive a U) : MeasurableSet U := by
  induction h with
  | openSet h=>exact h.measurableSet
  | lowerComplements a h r hr A hA ih=>exact MeasurableSet.iUnion fun i=> (ih i).of_compl

theorem BorelAdditive.preimage {f : X→Y} (cf : Continuous f) {a : Rank} {U : Set Y}
    (h : BorelAdditive a U) : BorelAdditive a (f ⁻¹' U) := by
  induction h with
  | openSet h=> exact .openSet (h.preimage cf)
  | lowerComplements a h r hr A hA ih=>
    rw [preimage_iUnion]
    exact .lowerComplements a h r hr (fun n=>f ⁻¹' A n) (fun n=>by simpa only [preimage_compl] using ih n)

theorem BorelMultiplicative.preimage {f : X→Y} (cf : Continuous f) {a : Rank} {U : Set Y}
    (h : BorelMultiplicative a U) : BorelMultiplicative a (f ⁻¹' U) :=
  BorelAdditive.preimage cf h

theorem BorelAdditive.mono [PseudoMetrizableSpace X] {a b : Rank} {U : Set X}
    (h : BorelAdditive a U) (ab : a≤b) : BorelAdditive b U := by
  induction h with
  | openSet ho =>
    rcases ab.eq_or_lt with eq|lt
    · subst b
      exact .openSet ho
    · let _ := pseudoMetrizableSpacePseudoMetric X
      obtain ⟨A,hA,_,eq,_⟩ := ho.exists_iUnion_isClosed
      rw [← eq]
      exact .lowerComplements b lt (fun _=>1) (fun _=>⟨le_rfl,lt⟩) A
        (fun n=>.openSet (hA n).isOpen_compl)
  | lowerComplements a ha r hr A hA ih =>
    exact .lowerComplements b (ha.trans_le ab) r (fun n=>⟨(hr n).1,(hr n).2.trans_le ab⟩) A hA

theorem BorelAdditive.iUnion {a : Rank} (ha : 1≤a) (S : ℕ→Set X)
    (hS : ∀ n,BorelAdditive a (S n)) : BorelAdditive a (⋃ n,S n) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    exact .openSet (isOpen_iUnion fun n=>(hS n).open_of_one)
  · choose r A hr hA eq using fun n=>(BorelAdditive.iff_lower_union h).1 (hS n)
    have e : (⋃ n,S n)=⋃ k : ℕ,A k.unpair.1 k.unpair.2 := by
      ext x
      simp only [mem_iUnion,eq]
      exact ⟨fun ⟨n,m,h⟩=>⟨Nat.pair n m,by simpa only [Nat.unpair_pair] using h⟩,
        fun ⟨k,h⟩=>⟨k.unpair.1,k.unpair.2,h⟩⟩
    rw [e]
    exact .lowerComplements a h (fun k=>r k.unpair.1 k.unpair.2)
      (fun k=>hr k.unpair.1 k.unpair.2) (fun k=>A k.unpair.1 k.unpair.2)
      (fun k=>hA k.unpair.1 k.unpair.2)

theorem BorelAdditive.union {a : Rank} {U V : Set X}
    (u : BorelAdditive a U) (v : BorelAdditive a V) : BorelAdditive a (U∪V) := by
  let F (n : ℕ) := if n=0 then U else V
  have hF (n : ℕ) : BorelAdditive a (F n) := by unfold F; split <;> assumption
  have e : (⋃ n,F n)=U∪V := by
    ext x
    simp only [mem_iUnion,mem_union]
    refine ⟨fun ⟨n,h⟩=>?_,fun h=>?_⟩
    · by_cases hn : n=0
      · left; simpa only [F,hn,ite_true] using h
      · right; simpa only [F,hn,ite_false] using h
    · rcases h with h|h
      · exact ⟨0,by simpa only [F,ite_true] using h⟩
      · exact ⟨1,by simpa only [F,Nat.one_ne_zero,ite_false] using h⟩
  rw [← e]
  exact BorelAdditive.iUnion u.rank_pos F hF

theorem BorelAdditive.inter [PseudoMetrizableSpace X] {a : Rank} {U V : Set X}
    (u : BorelAdditive a U) (v : BorelAdditive a V) : BorelAdditive a (U∩V) := by
  rcases u.rank_pos.eq_or_lt with h|h
  · subst a
    exact .openSet (u.open_of_one.inter v.open_of_one)
  · obtain ⟨r,A,hr,hA,eU⟩ := (BorelAdditive.iff_lower_union h).1 u
    obtain ⟨s,B,hs,hB,eV⟩ := (BorelAdditive.iff_lower_union h).1 v
    let K (k : ℕ) := A k.unpair.1 ∩ B k.unpair.2
    let t (k : ℕ) := max (r k.unpair.1) (s k.unpair.2)
    have e : U∩V=⋃ k,K k := by
      ext x
      simp only [eU,eV,K,mem_inter_iff,mem_iUnion]
      exact ⟨fun ⟨⟨i,hi⟩,⟨j,hj⟩⟩=>⟨Nat.pair i j,by simpa only [Nat.unpair_pair] using And.intro hi hj⟩,
        fun ⟨k,ha,hb⟩=>⟨⟨k.unpair.1,ha⟩,⟨k.unpair.2,hb⟩⟩⟩
    rw [e]
    refine .lowerComplements a h t (fun k=>⟨(hr k.unpair.1).1.trans (le_max_left _ _),
      max_lt (hr k.unpair.1).2 (hs k.unpair.2).2⟩) K fun k=>?_
    rw [show (K k)ᶜ=(A k.unpair.1)ᶜ∪(B k.unpair.2)ᶜ from compl_inter _ _]
    exact ((hA _).mono (le_max_left _ _)).union ((hB _).mono (le_max_right _ _))

theorem BorelMultiplicative.union [PseudoMetrizableSpace X] {a : Rank} {U V : Set X}
    (u : BorelMultiplicative a U) (v : BorelMultiplicative a V) : BorelMultiplicative a (U∪V) := by
  simp only [BorelMultiplicative,compl_union]
  exact BorelAdditive.inter u v

#print axioms BorelAdditive.inter
#print axioms BorelMultiplicative.union
end
end InvariantsUniversality.Transport.LocalRank

@[expose] public section
open Set Function MeasureTheory Topology TopologicalSpace Filter ProbabilityTheory
open scoped ENNReal Topology
namespace InvariantsUniversality.Transport.LocalRank
open InvariantsUniversality.Transport.FinitePermutation
open InvariantsUniversality.Transport.Quotas
noncomputable section
noncomputable local instance : MetricSpace Cantor := TopologicalSpace.metrizableSpaceMetric _

theorem finiteUnion_multiplicative {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    {a : Rank} (ha : 1≤a) (F : Finset ℕ) (K : ℕ→Set X)
    (hK : ∀ n∈F,BorelMultiplicative a (K n)) :
    BorelMultiplicative a (⋃ n∈F,K n) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have h : BorelAdditive 1 (univ : Set X) := .openSet isOpen_univ
    simpa only [Finset.notMem_empty,iUnion_of_empty,Set.iUnion_empty,BorelMultiplicative,compl_empty]
      using h.mono ha
  | insert i F hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (hK i (Finset.mem_insert_self _ _)).union
      (ih (fun j hj=>hK j (Finset.mem_insert_of_mem hj)))

theorem probability_eval_compl_real (p : ProbabilityMeasure (Cantor×Cantor)) {R : Set (Cantor×Cantor)}
    (hR : MeasurableSet R) :
    (p : Measure (Cantor×Cantor)).real Rᶜ=1-(p : Measure (Cantor×Cantor)).real R := by
  rw [measureReal_compl hR,probReal_univ]

theorem probability_eval_open_gt (R : Set (Cantor×Cantor)) (hR : IsOpen R) (c : ℝ) :
    IsOpen {p : ProbabilityMeasure (Cantor×Cantor) | c<(p : Measure (Cantor×Cantor)).real R} := by
  have a := probability_measureReal_closed_usc Rᶜ hR.isClosed_compl
  have e : {p : ProbabilityMeasure (Cantor×Cantor) | c<(p : Measure (Cantor×Cantor)).real R}
      = {p : ProbabilityMeasure (Cantor×Cantor) | (p : Measure (Cantor×Cantor)).real Rᶜ<1-c} := by
    ext p
    simp only [mem_ofPred_eq,probability_eval_compl_real p hR.measurableSet]
    constructor <;> intro h <;> linarith
  rw [e]
  exact upperSemicontinuous_iff_isOpen_preimage.1 a _

theorem eval_ge_of_eval_compl_gt {R : Set (Cantor×Cantor)} {a : Rank} (hs : MeasurableSet R)
    (h : ∀ c : ℝ,BorelAdditive a
      {p : ProbabilityMeasure (Cantor×Cantor) | c<(p : Measure (Cantor×Cantor)).real Rᶜ}) (c : ℝ) :
    BorelMultiplicative a {p : ProbabilityMeasure (Cantor×Cantor) |
      c≤(p : Measure (Cantor×Cantor)).real R} := by
  have e : {p : ProbabilityMeasure (Cantor×Cantor) | c≤(p : Measure (Cantor×Cantor)).real R}ᶜ
      = {p : ProbabilityMeasure (Cantor×Cantor) | 1-c<(p : Measure (Cantor×Cantor)).real Rᶜ} := by
    ext p
    simp only [mem_compl_iff,mem_ofPred_eq,not_le,probability_eval_compl_real p hs]
    constructor <;> intro h <;> linarith
  unfold BorelMultiplicative
  rw [e]
  exact h (1-c)

theorem monotone_probability_eval_gt (p : ProbabilityMeasure (Cantor×Cantor))
    (K : ℕ→Set (Cantor×Cantor)) (hm : Monotone K) (c : ℝ) :
    c<(p : Measure (Cantor×Cantor)).real (⋃ n,K n) ↔ ∃ n,c<(p : Measure (Cantor×Cantor)).real (K n) := by
  constructor
  · intro h
    have l := tendsto_measure_iUnion_atTop (μ:=(p : Measure (Cantor×Cantor))) hm
    have lt : Tendsto (fun n=>(p : Measure (Cantor×Cantor)).real (K n)) atTop
        (𝓝 ((p : Measure (Cantor×Cantor)).real (⋃ n,K n))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp l
    exact (lt.eventually (lt_mem_nhds h)).exists
  · rintro ⟨n,hn⟩
    exact hn.trans_le (measureReal_mono (subset_iUnion K n))

/-- Probability evaluation respects the actual transfinite additive
Borel hierarchy, with a strict threshold. -/
theorem probability_eval_preserves_additive (a : Rank) :
    ∀ R : Set (Cantor×Cantor),BorelAdditive a R →∀ c : ℝ,
      BorelAdditive a {p : ProbabilityMeasure (Cantor×Cantor) | c<(p : Measure (Cantor×Cantor)).real R} := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro R hR c
    rcases hR.rank_pos.eq_or_lt with e|e
    · subst a
      exact .openSet (probability_eval_open_gt R hR.open_of_one c)
    · obtain ⟨r,K,hr,hK,eq⟩ := (BorelAdditive.iff_lower_union e).1 hR
      let S (n : ℕ) := ⋃ j∈Finset.range (n+1),K j
      let d (n : ℕ) := max 1 ((Finset.range (n+1)).sup r)
      have db (n : ℕ) : 1≤d n ∧ d n<a := by
        refine ⟨le_max_left _ _,max_lt e ?_⟩
        exact (Finset.sup_lt_iff (show (⊥ : Rank)<a from zero_lt_one.trans e)).2
          (fun j _=>(hr j).2)
      have sd (n : ℕ) : BorelMultiplicative (d n) (S n) :=
        finiteUnion_multiplicative (db n).1 _ K fun j hj=>
          (hK j).mono ((Finset.le_sup (f:=r) hj).trans (le_max_right _ _))
      have eq' : R=⋃ n,S n := by
        rw [eq]
        ext x
        simp only [S,mem_iUnion]
        exact ⟨fun ⟨n,h⟩=>⟨n,n,Finset.mem_range.2 (Nat.lt_succ_self _),h⟩,
          fun ⟨n,j,_,h⟩=>⟨j,h⟩⟩
      have mo : Monotone S := by
        intro n m hn x hx
        simp only [S,mem_iUnion] at hx ⊢
        obtain ⟨j,hj,hh⟩ := hx
        exact ⟨j,Finset.range_mono (Nat.succ_le_succ hn) hj,hh⟩
      let Q (k : ℕ) : Set (ProbabilityMeasure (Cantor×Cantor)) :=
        {p | c+1/(k.unpair.2+1)≤(p : Measure (Cantor×Cantor)).real (S k.unpair.1)}
      have qt : {p : ProbabilityMeasure (Cantor×Cantor) | c<(p : Measure (Cantor×Cantor)).real R}
          =⋃ k,Q k := by
        ext p
        simp only [mem_ofPred_eq,eq',monotone_probability_eval_gt p S mo,mem_iUnion,Q]
        constructor
        · rintro ⟨n,h⟩
          have hh := (tendsto_one_div_add_atTop_nhds_zero_nat.const_add c).eventually
            (gt_mem_nhds (by simpa only [add_zero] using h))
          obtain ⟨m,hm⟩ := hh.exists
          exact ⟨Nat.pair n m,by simpa only [Nat.unpair_pair] using hm.le⟩
        · rintro ⟨k,h⟩
          exact ⟨k.unpair.1,(lt_add_of_pos_right _ (by positivity)).trans_le h⟩
      rw [qt]
      refine .lowerComplements a e (fun k=>d k.unpair.1) (fun k=>db k.unpair.1) Q fun k=>?_
      apply eval_ge_of_eval_compl_gt ((sd k.unpair.1).measurableSet.of_compl)
      exact ih (d k.unpair.1) (db k.unpair.1).2 _ (sd k.unpair.1)

theorem probability_eval_preserves_multiplicative (a : Rank) (R : Set (Cantor×Cantor))
    (hR : BorelMultiplicative a R) (c : ℝ) :
    BorelMultiplicative a {p : ProbabilityMeasure (Cantor×Cantor) |
      c≤(p : Measure (Cantor×Cantor)).real R} :=
  eval_ge_of_eval_compl_gt (BorelAdditive.measurableSet hR).of_compl
    (probability_eval_preserves_additive a _ hR) c

#print axioms probability_eval_preserves_additive
#print axioms probability_eval_preserves_multiplicative
end
end InvariantsUniversality.Transport.LocalRank

@[expose] public section
open Set Function MeasureTheory Topology TopologicalSpace Filter ProbabilityTheory
open scoped ENNReal Topology Classical
namespace InvariantsUniversality.Transport.LocalRank
open InvariantsUniversality.Transport.FinitePermutation
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SimultaneousImprovement
noncomputable section
noncomputable local instance : MetricSpace Cantor := TopologicalSpace.metrizableSpaceMetric _

def rankClass {X : Type*} [TopologicalSpace X] (additive : Bool) (a : Rank) (R : Set X) : Prop :=
  if additive then BorelAdditive a R else BorelMultiplicative a R

theorem rankClass_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {j : Bool} {a : Rank} {R : Set X} (h : rankClass j a R) : MeasurableSet R := by
  cases j
  · exact (BorelAdditive.measurableSet (show BorelAdditive a Rᶜ from h)).of_compl
  · exact BorelAdditive.measurableSet h

theorem rankClass_empty {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    (j : Bool) (a : Rank) (ha : 1≤a) : rankClass j a (∅ : Set X) := by
  cases j
  · exact BorelAdditive.mono (.openSet (show IsOpen ((∅ : Set X)ᶜ) by simp)) ha
  · exact BorelAdditive.mono (.openSet isOpen_empty) ha

theorem rankClass_inter_clopen {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    {j : Bool} {a : Rank} (ha : 1≤a) {R U : Set X} (h : rankClass j a R) (hu : IsClopen U) :
    rankClass j a (R∩U) := by
  cases j
  · change BorelAdditive a (R∩U)ᶜ
    rw [compl_inter]
    exact BorelAdditive.union h ((BorelAdditive.openSet hu.1.isOpen_compl).mono ha)
  · exact BorelAdditive.inter h ((BorelAdditive.openSet hu.2).mono ha)

def goodRankOpens (j : Bool) (a : Rank) (T : Set Cantor) :=
  {U : Set Cantor // IsClopen U ∧ rankClass j a (T∩U)}

def badRankShifts (j : Bool) (a : Rank) (T : Set Cantor) : Set Cantor :=
  (⋃ U : goodRankOpens j a T,U.val)ᶜ

theorem closed_badRankShifts (j : Bool) (a : Rank) (T : Set Cantor) :
    IsClosed (badRankShifts j a T) :=
  (isOpen_iUnion fun U=>U.property.1.2).isClosed_compl

theorem exists_global_rank_correction (j : Bool) (a : Rank) (ha : 1≤a) (T : Set Cantor) :
    ∃ C : Set Cantor,rankClass j a C ∧ ∀ x∉badRankShifts j a T,x∈C ↔ x∈T := by
  have hE : rankClass j a (T∩∅) := by simpa only [inter_empty] using rankClass_empty j a ha
  let : Nonempty (goodRankOpens j a T) := ⟨⟨∅,isClopen_empty,hE⟩⟩
  obtain ⟨U,e⟩ := eq_open_union_nat (fun U : goodRankOpens j a T=>U.val) (fun U=>U.property.1.2)
  have hit (x : Cantor) (hx : x∉badRankShifts j a T) : ∃ n,x∈(U n).val := by
    have h : x∈⋃ V : goodRankOpens j a T,V.val := by simpa [badRankShifts] using hx
    exact mem_iUnion.1 (e.symm ▸ h)
  cases j
  · let C := (⋃ n,Tᶜ∩(U n).val)ᶜ
    have Hr (n : ℕ) : BorelAdditive a (Tᶜ∩(U n).val) := by
      have e0 : Tᶜ∩(U n).val=(T∩(U n).val)ᶜ∩(U n).val := by ext x; simp; aesop
      rw [e0]
      exact BorelAdditive.inter (show BorelAdditive a (T∩(U n).val)ᶜ from (U n).property.2)
        ((BorelAdditive.openSet (U n).property.1.2).mono ha)
    have hC : rankClass false a C := by
      change BorelAdditive a Cᶜ
      rw [show Cᶜ=⋃ n,Tᶜ∩(U n).val from compl_compl _]
      exact BorelAdditive.iUnion ha _ Hr
    refine ⟨C,hC,fun x hx=>?_⟩
    obtain ⟨n,hn⟩ := hit x hx
    exact ⟨fun cx=>by by_contra nh; exact cx (mem_iUnion.2 ⟨n,nh,hn⟩),
      fun tx hh=>by obtain ⟨i,hi⟩ := mem_iUnion.1 hh; exact hi.1 tx⟩
  · let C := ⋃ n,T∩(U n).val
    refine ⟨C,BorelAdditive.iUnion ha _ (fun n=>(U n).property.2),fun x hx=>?_⟩
    obtain ⟨n,hn⟩ := hit x hx
    exact ⟨fun h=>(mem_iUnion.1 h).choose_spec.1,fun h=>mem_iUnion.2 ⟨n,h,hn⟩⟩

theorem paidShift_no_deficit_on_bad
    (j : Bool) (a : Rank) (ha : 1≤a) (T : Set Cantor) {R : Set (Cantor×Cantor)}
    (rR : rankClass j a R) {h k : Cantor→Cantor} (mh : Measurable h) (mk : Measurable k)
    {f g : Cantor→ℝ} (mf : Measurable f) (mg : Measurable g)
    (bf : ∀ x,0≤f x ∧ f x≤1) (bg : ∀ x,0≤g x ∧ g x≤1)
    {w : (Cantor×Cantor)→ℝ} (cw : Continuous w) (bw : ∀ z,0≤w z ∧ w z≤1)
    (cov : ∀ s,∀ᵐ x ∂cantorHaar,errorScore T R h k w (x,shift s x)≤f x+g (shift s x))
    (s : Cantor) (hs : s∈badRankShifts j a T) :
    ∀ᵐ x ∂cantorHaar,w (x,shift s x)≤f x+g (shift s x) := by
  let L := paidLaw h k f g bf bg w bw
  apply paidLaw_zero_implies_covered mh mk mf mg bf bg cw bw
  by_contra sn
  have cL : Continuous L := continuous_paidLaw mh mk mf mg bf bg cw bw
  have hp : IsOpen {t : Cantor | L t≠0} := (isClosed_eq cL continuous_const).isOpen_compl
  obtain ⟨U,hU,er,hU0⟩ := exists_isClopen_mem_of_isOpen hp sn
  let D (t : Cantor) := (L t).normalize
  have cD : ContinuousOn D U := (continuousOn_paidLaw_normalized mh mk mf mg bf bg cw bw).mono hU0
  let P : Cantor→ProbabilityMeasure (Cantor×Cantor) := U.piecewise D (fun _=>D s)
  have cP : Continuous P := by
    apply continuous_piecewise (fun x hx=>by rw [hU.frontier_eq] at hx; exact hx.elim)
    · rwa [hU.1.closure_eq]
    · exact continuousOn_const
  have read (t : Cantor) (ht : t∈U) :
      (P t : Measure (Cantor×Cantor)).real R=if t∈T then 1 else 0 := by
    rw [show P t=D t from piecewise_eq_of_mem _ _ _ ht]
    exact paidLaw_reads_truth mh mk mf mg bf bg cw bw T (rankClass_measurable rR) t (hU0 ht) (cov t)
  let E : Set Cantor := {t | if j then (1/2:ℝ)<(P t : Measure (Cantor×Cantor)).real R
                             else (1/2:ℝ)≤(P t : Measure (Cantor×Cantor)).real R}
  have EΓ : rankClass j a E := by
    cases j
    · exact BorelMultiplicative.preimage cP (probability_eval_preserves_multiplicative a R rR (1/2))
    · exact BorelAdditive.preimage cP (probability_eval_preserves_additive a R rR (1/2))
  have eq : T∩U=E∩U := by
    ext t
    refine and_congr_left fun ht=>?_
    have H := read t ht
    change t∈T ↔ if j then (1/2:ℝ)<(P t : Measure (Cantor×Cantor)).real R
                     else (1/2:ℝ)≤(P t : Measure (Cantor×Cantor)).real R
    rw [H]
    cases j <;> by_cases ht : t∈T <;> norm_num [ht]
  let ud : goodRankOpens j a T := ⟨U,hU,eq ▸ rankClass_inter_clopen ha EΓ hU⟩
  exact hs (mem_iUnion.2 ⟨ud,er⟩)

#print axioms exists_global_rank_correction
#print axioms paidShift_no_deficit_on_bad
end
end InvariantsUniversality.Transport.LocalRank

@[expose] public section
open Set Function MeasureTheory Topology TopologicalSpace Filter ProbabilityTheory
open scoped ENNReal Topology Classical symmDiff
namespace InvariantsUniversality.Transport.LocalRank
open InvariantsUniversality.Transport.FinitePermutation
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Quotas
noncomputable section
noncomputable local instance : MetricSpace Cantor := TopologicalSpace.metrizableSpaceMetric _

structure RankDecoder (j : Bool) (a : Rank) where
  leftLabel : Cantor→Cantor
  rightLabel : Cantor→Cantor
  leftAE : AEMeasurable leftLabel cantorHaar
  rightAE : AEMeasurable rightLabel cantorHaar
  event : Set (Cantor×Cantor)
  ranked : rankClass j a event

def RankDecoder.score {j : Bool} {a : Rank} (D : RankDecoder j a) (T : Set Cantor)
    (w : (Cantor×Cantor)→ℝ) : (Cantor×Cantor)→ℝ :=
  errorScore T D.event D.leftLabel D.rightLabel w

def finiteDecoderValues {j : Bool} {a : Rank} (D : RankDecoder j a)
    (T : Set Cantor) (w : (Cantor×Cantor)→ℝ) :=
  finitePermutationScores (fun x y=>D.score T w (x,y))

def fullDecoderValues {j : Bool} {a : Rank} (D : RankDecoder j a)
    (T : Set Cantor) (w : (Cantor×Cantor)→ℝ) :=
  range (fun p : CompactQuotaLaw cantorProb cantorProb=>∫ z,D.score T w z ∂p.measure)

theorem errorScore_measurable_Borel {T : Set Cantor} (mT : MeasurableSet T)
    {R : Set (Cantor×Cantor)} (mR : MeasurableSet R)
    {h k : Cantor→Cantor} (mh : Measurable h) (mk : Measurable k)
    {w : (Cantor×Cantor)→ℝ} (mw : Measurable w) :
    Measurable (errorScore T R h k w) :=
  mw.indicator ((measurable_xorDifference mT).symmDiff
    (((mh.comp measurable_fst).prodMk (mk.comp measurable_snd)) mR))

theorem errorScore_congr_AE_carrier (T : Set Cantor) (R : Set (Cantor×Cantor))
    {h h₀ k k₀ : Cantor→Cantor}
    (hh : h=ᵐ[cantorHaar] h₀) (hk : k=ᵐ[cantorHaar] k₀)
    (w : (Cantor×Cantor)→ℝ) (p : CompactQuotaLaw cantorProb cantorProb) :
    errorScore T R h k w=ᵐ[p.measure] errorScore T R h₀ k₀ w := by
  have eh := ae_eq_comp' (μ:=p.measure) measurable_fst.aemeasurable hh
    (Measure.absolutelyContinuous_of_eq (compactQuotaLaw_map_fst p))
  have ek := ae_eq_comp' (μ:=p.measure) measurable_snd.aemeasurable hk
    (Measure.absolutelyContinuous_of_eq (compactQuotaLaw_map_snd p))
  filter_upwards [eh,ek] with z ch ck
  simp only [Function.comp_def] at ch ck
  simp only [errorScore,indicator,mem_symmDiff,mem_preimage,ch,ck]

theorem errorScore_congr_AE_permutation (T : Set Cantor) (R : Set (Cantor×Cantor))
    {h h₀ k k₀ : Cantor→Cantor}
    (hh : h=ᵐ[cantorHaar] h₀) (hk : k=ᵐ[cantorHaar] k₀)
    (w : (Cantor×Cantor)→ℝ) (φ : FiniteClopenTranslation) :
    (fun x=>errorScore T R h k w (x,φ x))=ᵐ[cantorHaar] fun x=>errorScore T R h₀ k₀ w (x,φ x) := by
  have ek := (preserves_fair_of_finiteClopenTranslation φ).quasiMeasurePreserving.ae_eq_comp hk
  filter_upwards [hh,ek] with x ch ck
  simp only [Function.comp_def] at ck
  simp only [errorScore,indicator,mem_symmDiff,mem_preimage,ch,ck]

theorem lower_bound_for_Borel_labels (j : Bool) (a : Rank) (ha : 1≤a)
    (T : Set Cantor) {R : Set (Cantor×Cantor)} (rR : rankClass j a R)
    {h k : Cantor→Cantor} (mh : Measurable h) (mk : Measurable k)
    {w : (Cantor×Cantor)→ℝ} (cw : Continuous w) (bw : ∀ z,0≤w z ∧ w z≤1)
    (V : ℝ)
    (hV : IsLUB (range fun φ : FiniteClopenTranslation=>
      ∫ x,closedDiffScore (badRankShifts j a T) w (x,φ x) ∂cantorHaar) V) :
    V≤sSup (finitePermutationScores (fun x y=>errorScore T R h k w (x,y))) := by
  let b (x y : Cantor) := errorScore T R h k w (x,y)
  have hm (s : Cantor) : AEMeasurable (fun x=>b x (shift s x)) cantorHaar :=
    (measurable_errorScore_shift T R (rankClass_measurable rR) mh mk w cw.measurable s).aemeasurable
  have hb (x y : Cantor) : 0≤b x y ∧ b x y≤1 := errorScore_bounds T R h k w bw _
  obtain ⟨v,hv,hp⟩ := printed_7_5_1_testing_by_finite_permutations 1 b hm hb
  obtain ⟨f,g,mf,mg,bf,bg,cov,eq⟩ := hp.1
  have C (s : Cantor) : ∀ᵐ x ∂cantorHaar,
      closedDiffScore (badRankShifts j a T) w (x,shift s x)≤f x+g (shift s x) := by
    by_cases hs : s∈badRankShifts j a T
    · have e := paidShift_no_deficit_on_bad j a ha T rR mh mk mf mg bf bg cw bw cov s hs
      refine e.mono fun x hx=>?_
      have tr : xorDifference (x,shift s x)=s := xorDifference_replayShift (s,x)
      have m : (x,shift s x)∈xorDifference ⁻¹' badRankShifts j a T := by
        change xorDifference (x,shift s x)∈badRankShifts j a T
        rwa [tr]
      simpa only [closedDiffScore,indicator_of_mem m] using hx
    · refine Eventually.of_forall fun x=>?_
      have tr : xorDifference (x,shift s x)=s := xorDifference_replayShift (s,x)
      have m : (x,shift s x)∉xorDifference ⁻¹' badRankShifts j a T := by
        change xorDifference (x,shift s x)∉badRankShifts j a T
        rwa [tr]
      rw [closedDiffScore,indicator_of_notMem m]
      exact add_nonneg (bf x).1 (bg (shift s x)).1
  have cv : V≤v := hV.2 (by
    rintro _ ⟨φ,rfl⟩
    rw [← eq]
    exact every_section_cover_bounds_each_permutation
      (fun x y=>closedDiffScore (badRankShifts j a T) w (x,y))
      (fun s=>((continuously_weighted_closedShift_Borel _ (closed_badRankShifts j a T) w cw.measurable).comp
        (measurable_id.prodMk (measurable_shift s))).aemeasurable)
      (fun x y=>closedDiffScore_bounds _ w bw (x,y)) mf mg bf bg C φ)
  exact cv.trans_eq (hv.csSup_eq ⟨_,mem_range_self finiteClopenIdentity⟩).symm

theorem rank_before_full_and_finite_scores {j : Bool} {a : Rank} (D : RankDecoder j a)
    (T : Set Cantor) {w : (Cantor×Cantor)→ℝ} (cw : Continuous w)
    (bw : ∀ z,0≤w z ∧ w z≤1) :
    (finiteDecoderValues D T w).Nonempty ∧ BddAbove (finiteDecoderValues D T w) ∧
      (MeasurableSet T →
        (fullDecoderValues D T w).Nonempty ∧ BddAbove (fullDecoderValues D T w) ∧
          (∀ p : CompactQuotaLaw cantorProb cantorProb,AEMeasurable (D.score T w) p.measure) ∧
          finiteDecoderValues D T w⊆fullDecoderValues D T w) := by
  let h := D.leftAE.mk D.leftLabel
  let k := D.rightAE.mk D.rightLabel
  have hAE := D.leftAE.ae_eq_mk
  have kAE := D.rightAE.ae_eq_mk
  have mR := rankClass_measurable D.ranked
  have m1 (s : Cantor) : AEMeasurable (fun x=>errorScore T D.event h k w (x,shift s x)) cantorHaar :=
    (measurable_errorScore_shift T D.event mR D.leftAE.measurable_mk D.rightAE.measurable_mk w cw.measurable s).aemeasurable
  refine ⟨⟨_,mem_range_self finiteClopenIdentity⟩,⟨1,?_⟩,fun mT=>?_⟩
  · rintro _ ⟨φ,rfl⟩
    have z := (finite_translation_graph_aeMeasurable φ
      (fun x y=>errorScore T D.event h k w (x,y)) m1).congr
        (errorScore_congr_AE_permutation T D.event hAE kAE w φ).symm
    have z' : Integrable (fun x=>D.score T w (x,φ x)) cantorHaar :=
      integrable_unitBound cantorHaar z (fun x=>errorScore_bounds T D.event _ _ w bw _)
    have v := integral_mono z' (integrable_const (1:ℝ)) (fun x=>(errorScore_bounds T D.event _ _ w bw _).2)
    simpa only [integral_const,probReal_univ,one_smul] using v
  · let c := errorScore T D.event h k w
    have mc : Measurable c := errorScore_measurable_Borel mT mR
      D.leftAE.measurable_mk D.rightAE.measurable_mk cw.measurable
    have ae (p : CompactQuotaLaw cantorProb cantorProb) : D.score T w=ᵐ[p.measure] c :=
      errorScore_congr_AE_carrier T D.event hAE kAE w p
    have bm (p : CompactQuotaLaw cantorProb cantorProb) : AEMeasurable (D.score T w) p.measure :=
      mc.aemeasurable.congr (ae p).symm
    refine ⟨range_nonempty _,⟨1,?_⟩,bm,?_⟩
    · rintro _ ⟨p,rfl⟩
      have e := integral_mono (integrable_unitBound p.measure (bm p)
        (fun x=>errorScore_bounds T D.event _ _ w bw _)) (integrable_const (1:ℝ))
        (fun z=>(errorScore_bounds T D.event _ _ w bw z).2)
      simpa only [integral_const,probReal_univ,one_smul] using e
    · rintro _ ⟨φ,rfl⟩
      refine ⟨physicalPermutationCoupling φ,?_⟩
      change (∫ z,D.score T w z ∂(physicalPermutationCoupling φ).measure)=∫ x,D.score T w (x,φ x) ∂cantorHaar
      rw [integral_congr_ae (ae (physicalPermutationCoupling φ)), physicalPermutationCoupling_integral φ c mc]
      exact integral_congr_ae (errorScore_congr_AE_permutation T D.event hAE kAE w φ).symm

theorem lower_bound_for_any_decoder {j : Bool} {a : Rank} (ha : 1≤a)
    (D : RankDecoder j a) (T : Set Cantor) {w : (Cantor×Cantor)→ℝ} (cw : Continuous w)
    (bw : ∀ z,0≤w z ∧ w z≤1) (V : ℝ)
    (hV : IsLUB (range fun φ : FiniteClopenTranslation=>
      ∫ x,closedDiffScore (badRankShifts j a T) w (x,φ x) ∂cantorHaar) V) :
    V≤sSup (finiteDecoderValues D T w) := by
  let h := D.leftAE.mk D.leftLabel
  let k := D.rightAE.mk D.rightLabel
  have eq : finitePermutationScores (fun x y=>errorScore T D.event h k w (x,y))=
      finiteDecoderValues D T w := by
    ext r
    refine ⟨?_,?_⟩
    · rintro ⟨φ,rfl⟩
      exact ⟨φ,integral_congr_ae (errorScore_congr_AE_permutation T D.event D.leftAE.ae_eq_mk
        D.rightAE.ae_eq_mk w φ)⟩
    · rintro ⟨φ,rfl⟩
      exact ⟨φ,integral_congr_ae (errorScore_congr_AE_permutation T D.event D.leftAE.ae_eq_mk
        D.rightAE.ae_eq_mk w φ).symm⟩
  rw [← eq]
  exact lower_bound_for_Borel_labels j a ha T D.ranked D.leftAE.measurable_mk
    D.rightAE.measurable_mk cw bw V hV

set_option maxHeartbeats 1000000 in
/-- One actual identity-label decoder, chosen before the continuous weight.
For arbitrary truth sets the first minimax identity uses only the finite
permutation opponents. For Borel truth sets the second uses all couplings. -/
theorem printed_7_5_2_weighted_local_rank (j : Bool) (a : Rank) (ha : 1≤a) (T : Set Cantor) :
    ∃ D : RankDecoder j a,D.leftLabel=id ∧ D.rightLabel=id ∧
      ∀ (w : (Cantor×Cantor)→ℝ),Continuous w → (∀ z,0≤w z ∧ w z≤1) →
      ∃ p : CompactQuotaLaw cantorProb cantorProb,
        let V := ∫ z,closedDiffScore (badRankShifts j a T) w z ∂p.measure
        (∀ q : CompactQuotaLaw cantorProb cantorProb,
          (∫ z,closedDiffScore (badRankShifts j a T) w z ∂q.measure)≤V) ∧
        IsLUB (finiteDecoderValues D T w) V ∧
        IsLeast (range fun B : RankDecoder j a=>sSup (finiteDecoderValues B T w)) V ∧
        (MeasurableSet T → IsLUB (fullDecoderValues D T w) V ∧
          IsLeast (range fun B : RankDecoder j a=>sSup (fullDecoderValues B T w)) V) := by
  obtain ⟨C,hC,agree⟩ := exists_global_rank_correction j a ha T
  have rC : rankClass j a (xorDifference ⁻¹' C) := by
    cases j
    · exact BorelMultiplicative.preimage continuous_shift_pair hC
    · exact BorelAdditive.preimage continuous_shift_pair hC
  let D : RankDecoder j a := ⟨id,id,measurable_id.aemeasurable,measurable_id.aemeasurable,_,rC⟩
  refine ⟨D,rfl,rfl,fun w cw bw=>?_⟩
  obtain ⟨p,hp,hV⟩ := weighted_closedSupport_exact (badRankShifts j a T) (closed_badRankShifts _ _ _)
    w cw bw
  let V := ∫ z,closedDiffScore (badRankShifts j a T) w z ∂p.measure
  have upper (z : Cantor×Cantor) : D.score T w z≤closedDiffScore (badRankShifts j a T) w z := by
    by_cases h : xorDifference z∈badRankShifts j a T
    · rw [closedDiffScore,indicator_of_mem (show z∈xorDifference ⁻¹' badRankShifts j a T from h)]
      exact indicator_le_self' (fun _ _=>(bw z).1) _
    · have e := agree (xorDifference z) h
      rw [closedDiffScore,indicator_of_notMem (show z∉xorDifference ⁻¹' badRankShifts j a T from h)]
      change ((xorDifference ⁻¹' T) ∆ (xorDifference ⁻¹' C)).indicator w z≤0
      rw [indicator_of_notMem (show z∉(xorDifference ⁻¹' T) ∆ (xorDifference ⁻¹' C) from by
        simp only [mem_symmDiff,mem_preimage]; exact fun q=>q.elim (fun h=>h.2 (e.2 h.1)) (fun h=>h.2 (e.1 h.1)))]
  have lower (B : RankDecoder j a) : V≤sSup (finiteDecoderValues B T w) :=
    lower_bound_for_any_decoder ha B T cw bw V hV
  have fu : IsLUB (finiteDecoderValues D T w) V := by
    refine ⟨?_,fun B hB=>(lower D).trans (csSup_le (rank_before_full_and_finite_scores D T cw bw).1 hB)⟩
    rintro _ ⟨φ,rfl⟩
    have e := hV.1 (mem_range_self φ)
    apply le_trans _ e
    have mr : MeasurableSet D.event := rankClass_measurable D.ranked
    have mq (s : Cantor) : AEMeasurable (fun x=>D.score T w (x,shift s x)) cantorHaar :=
      (measurable_errorScore_shift T D.event mr (show Measurable D.leftLabel from measurable_id)
        (show Measurable D.rightLabel from measurable_id) w cw.measurable s).aemeasurable
    exact integral_mono (integrable_unitBound cantorHaar
      (finite_translation_graph_aeMeasurable φ (fun x y=>D.score T w (x,y)) mq)
      (fun x=>errorScore_bounds T D.event _ _ w bw _)) (integrable_unitBound cantorHaar
        ((continuously_weighted_closedShift_Borel _ (closed_badRankShifts j a T) w cw.measurable).comp
          (measurable_id.prodMk φ.map.continuous_toFun.measurable)).aemeasurable
          (fun x=>closedDiffScore_bounds _ w bw _)) (fun x=>upper (x,φ x))
  refine ⟨p,hp,fu,⟨⟨D,fu.csSup_eq ⟨_,mem_range_self finiteClopenIdentity⟩⟩,?_⟩,?_⟩
  · rintro _ ⟨B,rfl⟩
    exact lower B
  · intro mT
    have ff (B : RankDecoder j a) := (rank_before_full_and_finite_scores B T cw bw).2.2 mT
    have cs (B : RankDecoder j a) : sSup (finiteDecoderValues B T w)≤sSup (fullDecoderValues B T w) :=
      csSup_le_csSup (ff B).2.1 (rank_before_full_and_finite_scores B T cw bw).1 (ff B).2.2.2
    have bu : IsLUB (fullDecoderValues D T w) V := by
      refine ⟨?_,?_⟩
      · rintro _ ⟨q,rfl⟩
        exact (integral_mono
          (integrable_unitBound q.measure ((ff D).2.2.1 q) (fun z=>errorScore_bounds T D.event _ _ w bw z))
          (integrable_unitBound q.measure
            (continuously_weighted_closedShift_Borel _ (closed_badRankShifts j a T) w cw.measurable).aemeasurable
            (closedDiffScore_bounds _ w bw)) upper).trans (hp q)
      · exact fun _ h=>fu.2 (fun _ e=>h ((ff D).2.2.2 e))
    refine ⟨bu,⟨⟨D,bu.csSup_eq (range_nonempty _)⟩,?_⟩⟩
    rintro _ ⟨B,rfl⟩
    exact (lower B).trans (cs B)

#print axioms printed_7_5_2_weighted_local_rank
end
end InvariantsUniversality.Transport.LocalRank
