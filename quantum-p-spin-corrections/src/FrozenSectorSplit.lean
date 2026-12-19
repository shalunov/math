module

public import FrozenCropIdentity
public import Paper3.TurnLaw
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical Topology
namespace Paper3.FrozenShort
open Paper3.Lap Paper3.Cut Paper3.Thermo Paper3.Interp
variable {n p : ℕ}

def pathSplit (L : ℝ) (w : Paper3.Paths n) : Paper3.Spin n × Paper3.Paths n :=
  (orient L ∘ w, shape L ∘ w)

theorem fair_finite : IsFiniteMeasure fair := by
  constructor
  simp [fair,smul_eq_mul]

theorem fair_atom (b : Bool) : fair {b} = ENNReal.ofReal (1/2) := by
  cases b <;> simp [fair,Measure.dirac_apply' _ (measurableSet_singleton _),smul_eq_mul]

abbrev orientationLaw (n : ℕ) : Measure (Paper3.Spin n) := Measure.pi fun _ : Fin n => fair

theorem fair_sector (y : Paper3.Spin n) : (orientationLaw n).real {y} = (1/2:ℝ)^n := by
  letI := fair_finite
  have he : ({y} : Set (Paper3.Spin n)) = (univ : Set (Fin n)).pi (fun i=>{y i}) := by
    ext w; simp only [Set.mem_pi,Set.mem_univ,true_implies,Set.mem_singleton_iff,funext_iff]
  rw [he,Measure.real_def,Measure.pi_pi]
  simp [fair_atom,ENNReal.toReal_pow,ENNReal.toReal_ofReal]

theorem pathSplit_law {L Γ : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) :
    MeasurePreserving (pathSplit L (n:=n))
      (law (Paper3.bare L Γ) n) ((orientationLaw n).prod (law (shapeLaw L Γ) n)) := by
  letI := fair_finite
  letI := bare_fin hL hΓ
  letI := shape_finite hL hΓ
  let f (w : Paper3.Loop) := (orient L w,shape L w)
  have hf : Measurable f := (orient_meas L).prodMk (shape_meas L)
  have hmap : (Paper3.bare L Γ).map f=fair.prod (shapeLaw L Γ) := split_law _ _ (bare_fin hL hΓ)
  have hProd : MeasurePreserving (fun (w : Paper3.Paths n) i => f (w i)) (law (Paper3.bare L Γ) n)
      (Measure.pi (fun _ : Fin n=>fair.prod (shapeLaw L Γ))) := by
    refine ⟨measurable_pi_iff.mpr (fun i=>hf.comp (measurable_pi_apply i)),?_⟩
    rw [Measure.pi_map_pi (f:=fun (_ : Fin n)=>f) (fun _=>hf.aemeasurable),hmap]
  have hProd' := MeasureTheory.measurePreserving_arrowProdEquivProdArrow Bool Paper3.Loop (Fin n)
    (fun _=>fair) (fun _=>shapeLaw L Γ)
  exact hProd'.comp hProd

theorem turns_recover (L : ℝ) (w : Paper3.Paths n) :
    turns (pathSplit L w).1 (pathSplit L w).2 = w := by
  funext i
  exact recover L (w i)

theorem turns_joint_meas :
    Measurable (fun z : Paper3.Spin n × Paper3.Paths n=>turns z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun z : Paper3.Spin n × Paper3.Paths n =>
    if z.1 i then z.2 i else Paper3.Cut.reflect (z.2 i))
  exact Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
    measurable_const) ((measurable_pi_apply i).comp measurable_snd)
    (flip_meas.comp ((measurable_pi_apply i).comp measurable_snd))

theorem turns_q (y : Paper3.Spin n) (w : Paper3.Paths n) :
    Paper3.Thermo.q (turns y w) = Paper3.Thermo.q w := by
  funext z
  have h (i : Fin n) : Paper3.Thermo.pair (turns y w i) z = Paper3.Thermo.pair (w i) z := by
    unfold turns
    split
    · rfl
    exact flip_pair _ _
  simp only [Paper3.Thermo.q,Paper3.Thermo.total,h]

theorem turns_feature_crop (hn : 0<n) (p : ℕ) {L d e : ℝ} (hL : 0<L)
    (y : Paper3.Spin n) (w : Paper3.Paths n) :
    turns y w ∈ Paper3.OpenGlue.warmFeatureCrop p L d e ↔
      w ∈ Paper3.OpenGlue.warmFeatureCrop p L d e := by
  have ha : active (turns y w)=active w := by
    unfold active
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases h : y i <;> simp [turns,h,Paper3.Cut.reflect]
  have hfeat : ‖Paper3.OpenGlue.bareFeatureMean p L (turns y w)‖^2 =
      ‖Paper3.OpenGlue.bareFeatureMean p L w‖^2 := by
    rw [integrated_feature_eq,integrated_feature_eq,FrozenUpper.mean_feature_sq hn p hL,
      FrozenUpper.mean_feature_sq hn p hL,turns_q]
  simp only [Paper3.OpenGlue.warmFeatureCrop,Set.mem_ofPred_eq,ha,hfeat]

def warmSector (L Γ : ℝ) (g : Paper3.Couplings n p) (E : Set (Paper3.Paths n)) (y : Paper3.Spin n) :=
  ∫ w in E, Real.exp (Paper3.action L g (turns y w)) ∂law (shapeLaw L Γ) n

theorem warmSector_nonneg (L Γ : ℝ) (g : Paper3.Couplings n p) (E : Set (Paper3.Paths n)) (y : Paper3.Spin n) :
    0≤warmSector L Γ g E y := integral_nonneg (fun _=>(Real.exp_pos _).le)

/-- Literal majority-sign decomposition of the original trace, with one and only one
    factor 2^{-N}, using the Pro checked sign/shape product factorization. -/
theorem finite_sector_split {L Γ : ℝ} (hL : 0≤L) (hΓ : 0≤Γ)
    (g : Paper3.Couplings n p) (E : Set (Paper3.Paths n)) (hE : MeasurableSet E)
    (hInv : ∀ (y : Paper3.Spin n) (w : Paper3.Paths n), turns y w∈E ↔ w∈E) :
    piece L Γ g E = (1/2:ℝ)^n*(∑ y : Paper3.Spin n, warmSector L Γ g E y) := by
  letI := fair_finite
  letI := bare_fin hL hΓ
  letI := shape_finite hL hΓ
  let F (w : Paper3.Paths n) := E.indicator (fun z=>Real.exp (Paper3.action L g z)) w
  let G (z : Paper3.Spin n × Paper3.Paths n) := F (turns z.1 z.2)
  have hF : Measurable F := (Paper3.measurable_action g L).exp.indicator hE
  have hG : Measurable G := hF.comp turns_joint_meas
  have hI : Integrable G ((orientationLaw n).prod (law (shapeLaw L Γ) n)) := by
    apply Integrable.of_bound hG.aestronglyMeasurable (Real.exp (‖Paper3.U g‖*L))
    apply Eventually.of_forall
    intro z
    change ‖G z‖ ≤ _
    by_cases hz : turns z.1 z.2 ∈ E
    · simp only [G,F,Set.indicator_of_mem hz,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
      exact (le_abs_self _).trans (Paper3.action_bound g _ hL)
    · simp only [G,F,Set.indicator_of_notMem hz,norm_zero]
      exact (Real.exp_pos _).le
  have hh (s : Paper3.Spin n) : (∫ w,G (s,w) ∂law (shapeLaw L Γ) n) = warmSector L Γ g E s := by
    unfold warmSector
    rw [← integral_indicator hE]
    congr 1
    funext w
    by_cases hw : w∈E
    · simp [G,F,hw,(hInv s w).mpr hw]
    · have hw' : turns s w ∉ E := fun hh => hw ((hInv s w).mp hh)
      simp [G,F,hw,hw']
  unfold piece
  rw [← integral_indicator hE]
  change (∫ w,F w ∂law (Paper3.bare L Γ) n) = _
  have hP := pathSplit_law (n:=n) hL hΓ
  have hT : (∫ w,G (pathSplit L w) ∂law (Paper3.bare L Γ) n) =
      (∫ z,G z ∂(orientationLaw n).prod (law (shapeLaw L Γ) n)) := by
    rw [← hP.map_eq]
    exact (integral_map hP.measurable.aemeasurable hG.aestronglyMeasurable).symm
  have hJ (w : Paper3.Paths n) : G (pathSplit L w) = F w := by unfold G; rw [turns_recover]
  simp_rw [hJ] at hT
  rw [hT,integral_prod _ hI,integral_fintype hI.integral_prod_left]
  simp_rw [hh,fair_sector,smul_eq_mul,mul_sum]

theorem warm_crop_sector_split (hn : 0<n) (p : ℕ) {L Γ : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (g : Paper3.Couplings n p) (d e : ℝ) :
    piece L Γ g (Paper3.OpenGlue.warmFeatureCrop p L d e) =
        (1/2:ℝ)^n*(∑ y : Paper3.Spin n,
          warmSector L Γ g (Paper3.OpenGlue.warmFeatureCrop p L d e) y) :=
  finite_sector_split hL.le hΓ g _ (Paper3.OpenGlue.warmFeatureCrop_meas p L d e)
    (turns_feature_crop hn p hL)

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.warm_crop_sector_split
