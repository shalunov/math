module

public import Mathlib

/-! Draft protected article statement. This staging source has not yet been elaborated or compared. -/

/-! Original finite-volume SK spectral observable.
Standalone Palomar statement fragment; source-only, not yet compiled. -/

@[expose] public section
noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology Unitary
open scoped ENNReal NNReal

namespace Paper1Palomar

abbrev SpectrumP := ProbabilityMeasure ℝ

/-- The probability law is concentrated on nonnegative frequencies. -/
def NonnegFreq (ν : SpectrumP) : Prop := ∀ᵐ w ∂(ν : Measure ℝ), 0 ≤ w

/-- Neighborhood convergence in disorder probability, with a different
sample space at each size. The target carries the weak topology. -/
def WeakInProb {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (v : ∀ n, Ω n → SpectrumP) (ν : SpectrumP) : Prop :=
  ∀ U ∈ 𝓝 ν, Tendsto (fun n => P n {J | v n J ∉ U}) atTop (𝓝 0)

abbrev SpinConfig (n : ℕ) := Fin n → Bool
abbrev BondPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Bonds (n : ℕ) := BondPair n → ℝ
abbrev SpinMatrix (n : ℕ) := Matrix (SpinConfig n) (SpinConfig n) ℂ

/-- Independent variance-one, mean-zero real Gaussians, one per i < j. -/
def bondLaw (n : ℕ) : Measure (Bonds n) := Measure.pi (fun _ => gaussianReal 0 1)

def spinSign {n : ℕ} (x : SpinConfig n) (i : Fin n) : ℝ := if x i then -1 else 1

def longitudinalEnergy {n : ℕ} (J : Bonds n) (x : SpinConfig n) : ℝ :=
  -(Real.sqrt (n : ℝ))⁻¹ *
    ∑ p : BondPair n, J p * (spinSign x p.val.1 * spinSign x p.val.2)

def flipSpin {n : ℕ} (i : Fin n) (x : SpinConfig n) : SpinConfig n :=
  fun j => if j = i then !(x j) else x j

def pauliX {n : ℕ} (i : Fin n) : SpinMatrix n :=
  Matrix.of fun x y => if flipSpin i x = y then 1 else 0

def pauliZ {n : ℕ} (i : Fin n) : SpinMatrix n :=
  Matrix.diagonal fun x => if x i then -1 else 1

/-- Original SK Hamiltonian, with transverse field Γ and no longitudinal field. -/
def hamiltonian {n : ℕ} (Γ : ℝ) (J : Bonds n) : SpinMatrix n :=
  Matrix.diagonal (fun x => (longitudinalEnergy J x : ℂ)) -
    (Γ : ℂ) • (∑ i : Fin n, pauliX i)

theorem flipSpin_twice {n : ℕ} (i : Fin n) (x : SpinConfig n) :
    flipSpin i (flipSpin i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flipSpin, h]

theorem pauliX_star {n : ℕ} (i : Fin n) : star (pauliX i) = pauliX i := by
  ext x y
  rw [Matrix.star_apply]
  have h : flipSpin i y = x ↔ flipSpin i x = y :=
    ⟨fun e => by rw [← e, flipSpin_twice], fun e => by rw [← e, flipSpin_twice]⟩
  simp [pauliX, h]

theorem pauliZ_star {n : ℕ} (i : Fin n) : star (pauliZ i) = pauliZ i := by
  ext x y
  rw [Matrix.star_apply]
  by_cases h : x = y
  · subst y
    cases e : x i <;> simp [pauliZ, e]
  · simp [pauliZ, h, Ne.symm h]

theorem pauliZ_sq {n : ℕ} (i : Fin n) : pauliZ i * pauliZ i = 1 := by
  have h (x : SpinConfig n) :
      (if x i then (-1 : ℂ) else 1) * (if x i then (-1 : ℂ) else 1) = 1 := by
    cases e : x i <;> simp [e]
  simp [pauliZ, Matrix.diagonal_mul_diagonal, h]

theorem hamiltonian_hermitian {n : ℕ} (Γ : ℝ) (J : Bonds n) :
    (hamiltonian Γ J).IsHermitian := by
  change star (hamiltonian Γ J) = hamiltonian Γ J
  have hd : star (Matrix.diagonal (fun x => (longitudinalEnergy J x : ℂ))) =
      Matrix.diagonal (fun x => (longitudinalEnergy J x : ℂ)) := by
    ext x y
    rw [Matrix.star_apply]
    by_cases e : x = y
    · subst y
      simp
    · have ee : y ≠ x := Ne.symm e
      simp [e, ee]
  rw [hamiltonian, star_sub, star_smul, hd, star_sum]
  simp only [pauliX_star, Complex.star_def, Complex.conj_ofReal]

section FiniteSpectrum

variable {n : ℕ} (Γ β : ℝ) (J : Bonds n)

/-- Eigenvalues in a Mathlib Hermitian eigenframe, with multiplicities. -/
def energyLevel : SpinConfig n → ℝ := (hamiltonian_hermitian Γ J).eigenvalues

/-- Matrix of Z_i in that same eigenframe. -/
def spinInEigenframe (i : Fin n) : SpinMatrix n :=
  (conjStarAlgAut ℂ (SpinMatrix n)
    (hamiltonian_hermitian Γ J).eigenvectorUnitary).symm (pauliZ i)

/-- Tr(exp(−βH)), computed in the eigenbasis. -/
def partition : ℝ := ∑ a : SpinConfig n, Real.exp (-β * energyLevel Γ J a)

def gibbsPopulation (a : SpinConfig n) : ℝ :=
  Real.exp (-β * energyLevel Γ J a) / partition Γ β J

/-- Ordered pair transitions (a,b) are weighted by the Gibbs weight of a. -/
def siteWeight (i : Fin n) (k : SpinConfig n × SpinConfig n) : ℝ :=
  gibbsPopulation Γ β J k.1 * ‖spinInEigenframe Γ J i k.2 k.1‖ ^ 2

def transitionWeight (k : Fin n × SpinConfig n × SpinConfig n) : ℝ :=
  siteWeight Γ β J k.1 k.2 / Fintype.card (Fin n)

def transitionFrequency (k : Fin n × SpinConfig n × SpinConfig n) : ℝ :=
  |energyLevel Γ J k.2.2 - energyLevel Γ J k.2.1|

theorem partition_pos : 0 < partition Γ β J :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem gibbsPopulation_nonneg (a : SpinConfig n) : 0 ≤ gibbsPopulation Γ β J a :=
  div_nonneg (Real.exp_pos _).le (partition_pos Γ β J).le

theorem gibbsPopulation_sum : ∑ a, gibbsPopulation Γ β J a = 1 := by
  unfold gibbsPopulation
  rw [← Finset.sum_div]
  exact div_self (partition_pos Γ β J).ne'

theorem spinInEigenframe_unit (i : Fin n) :
    star (spinInEigenframe Γ J i) * spinInEigenframe Γ J i = 1 := by
  unfold spinInEigenframe
  rw [← map_star, ← map_mul, pauliZ_star, pauliZ_sq, map_one]

theorem norm_sq_eq_complex_normSq (z : ℂ) : ‖z‖ ^ 2 = Complex.normSq z :=
  (Complex.normSq_eq_norm_sq z).symm

theorem spinInEigenframe_column (i : Fin n) (a : SpinConfig n) :
    ∑ b : SpinConfig n, ‖spinInEigenframe Γ J i b a‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  have h := congrArg (fun M : SpinMatrix n => M a a) (spinInEigenframe_unit Γ J i)
  change (star (spinInEigenframe Γ J i) * spinInEigenframe Γ J i) a a =
    (1 : SpinMatrix n) a a at h
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simpa only [Complex.ofReal_sum, norm_sq_eq_complex_normSq,
    Complex.normSq_eq_conj_mul_self, Complex.star_def, Matrix.star_apply, Complex.ofReal_one]
    using h

theorem siteWeight_sum (i : Fin n) : ∑ k, siteWeight Γ β J i k = 1 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ a, gibbsPopulation Γ β J a := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [siteWeight]
      rw [← Finset.mul_sum, spinInEigenframe_column, mul_one]
    _ = 1 := gibbsPopulation_sum Γ β J

theorem transitionWeight_nonneg (k : Fin n × SpinConfig n × SpinConfig n) :
    0 ≤ transitionWeight Γ β J k :=
  div_nonneg (mul_nonneg (gibbsPopulation_nonneg Γ β J _) (sq_nonneg _)) (by positivity)

theorem transitionWeight_sum (hn : 0 < n) : ∑ k, transitionWeight Γ β J k = 1 := by
  rw [Fintype.sum_prod_type]
  have hc : (Fintype.card (Fin n) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast hn.ne'
  calc
    _ = ∑ _i : Fin n, (1 : ℝ) / Fintype.card (Fin n) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [transitionWeight]
      rw [← Finset.sum_div, siteWeight_sum]
    _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, mul_inv_cancel₀ hc]

/-- Uniform site average of folded normalized Gibbs spectra. Every ordered
transition pair is included once. Equal absolute gaps coalesce, including 0. -/
def bondSpectrumMeasure : Measure ℝ :=
  ∑ k : Fin n × SpinConfig n × SpinConfig n,
    ENNReal.ofReal (transitionWeight Γ β J k) • Measure.dirac (transitionFrequency Γ J k)

theorem bondSpectrumMeasure_probability (hn : 0 < n) :
    IsProbabilityMeasure (bondSpectrumMeasure Γ β J) := by
  constructor
  rw [bondSpectrumMeasure, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => transitionWeight_nonneg Γ β J i),
    transitionWeight_sum Γ β J hn, ENNReal.ofReal_one]

end FiniteSpectrum

/-- Folded Gibbs spectrum of the original n-spin Hamiltonian. -/
def bondSpectrum {n : ℕ} (hn : 0 < n) (Γ β : ℝ) (J : Bonds n) : SpectrumP :=
  ⟨bondSpectrumMeasure Γ β J, bondSpectrumMeasure_probability Γ β J hn⟩

end Paper1Palomar
end
end


/-! Protected Challenge draft, definitions only. No project proof imports.
The public statement fragment uses SpectrumP and NonnegFreq from the matching
finite-spectrum statement fragment. This file has not been elaborated. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators RealInnerProductSpace

namespace Paper1Palomar

/- Original unmarked closed SK histories, using the same ordered Gaussian
representation as the native joint retained law, not a separate impurity. -/
abbrev LeftCube (n : ℕ) := Fin n → Bool
abbrev LeftBond (n : ℕ) := Fin n × Fin n
abbrev LeftDisorder (n : ℕ) := LeftBond n → ℝ

def leftDisorder (n : ℕ) : Measure (LeftDisorder n) :=
  Measure.pi (fun _ => gaussianReal 0 1)

def leftSign {n : ℕ} (x : LeftCube n) (i : Fin n) : ℝ :=
  if x i then -1 else 1

def leftEnergy {n : ℕ} (g : LeftDisorder n) (x : LeftCube n) : ℝ :=
  -(Real.sqrt (2 * n))⁻¹ * ∑ p, g p * (leftSign x p.1 * leftSign x p.2)

def leftFlip {n : ℕ} (i : Fin n) (x : LeftCube n) : LeftCube n :=
  fun j => if j = i then !(x j) else x j

def LeftTape (n : ℕ) : ℕ → Type
  | 0 => Unit
  | k + 1 => Fin n × ℝ × LeftTape n k

instance leftTapeSpace (n : ℕ) : (k : ℕ) → MeasurableSpace (LeftTape n k)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | k + 1 => @MeasurableSpace.prod (Fin n) (ℝ × LeftTape n k) inferInstance
      (@MeasurableSpace.prod ℝ (LeftTape n k) inferInstance (leftTapeSpace n k))

def leftBaseTape (n : ℕ) (β : ℝ) : (k : ℕ) → Measure (LeftTape n k)
  | 0 => Measure.dirac (show LeftTape n 0 from ())
  | k + 1 => (Measure.count (α := Fin n)).prod
      ((volume.restrict (Ioo 0 β)).prod (leftBaseTape n β k))

def leftFinish {n : ℕ} (x : LeftCube n) : (k : ℕ) → LeftTape n k → LeftCube n
  | 0, _ => x
  | k + 1, w =>
    let z : Fin n × ℝ × LeftTape n k := w
    leftFinish (leftFlip z.1 x) k z.2.2

def leftPathAt {n : ℕ} (t : ℝ) (x : LeftCube n) :
    (k : ℕ) → LeftTape n k → LeftCube n
  | 0, _ => x
  | k + 1, w =>
    let z : Fin n × ℝ × LeftTape n k := w
    if t < z.2.1 then x else leftPathAt t (leftFlip z.1 x) k z.2.2

def leftStay {n : ℕ} (d : LeftCube n → ℝ) (s u : ℝ) (x : LeftCube n) :=
  Real.exp ((s - u) * d x)

def leftDysonWeight {n : ℕ} (d : LeftCube n → ℝ) (Γ β s : ℝ) (x : LeftCube n) :
    (k : ℕ) → LeftTape n k → ℝ
  | 0, _ => leftStay d s β x
  | k + 1, w =>
    let z : Fin n × ℝ × LeftTape n k := w
    if s < z.2.1 ∧ z.2.1 < β then
      leftStay d s z.2.1 x * Γ * leftDysonWeight d Γ β z.2.1 (leftFlip z.1 x) k z.2.2
    else 0

structure LeftHistory (n : ℕ) where
  start : LeftCube n
  count : ℕ
  tape : LeftTape n count

def leftRecord {n : ℕ} (x : LeftCube n) (k : ℕ) (w : LeftTape n k) :
    LeftHistory n := ⟨x, k, w⟩

instance leftHistorySpace (n : ℕ) : MeasurableSpace (LeftHistory n) :=
  ⨅ x : LeftCube n, ⨅ k : ℕ, (leftTapeSpace n k).map (leftRecord x k)

def leftSpin {n : ℕ} (p : LeftHistory n) (i : Fin n) (u : ℝ) : ℝ :=
  leftSign (leftPathAt u p.start p.count p.tape) i

def leftClosedWeight {n : ℕ} (d : LeftCube n → ℝ) (Γ β : ℝ)
    (x : LeftCube n) (k : ℕ) (w : LeftTape n k) : ℝ≥0∞ :=
  ENNReal.ofReal (if leftFinish x k w = x then leftDysonWeight d Γ β 0 x k w else 0)

def leftLoopMass {n : ℕ} (d : LeftCube n → ℝ) (Γ β : ℝ) : Measure (LeftHistory n) :=
  Measure.sum (fun x : LeftCube n => Measure.sum (fun k : ℕ =>
    ((leftBaseTape n β k).withDensity (leftClosedWeight d Γ β x k)).map (leftRecord x k)))

/-- Unmarked physical Gibbs probability, defined by normalizing the genuine
ordered-simplex closed-word mass. In Solution the literal identity of this
normalizer with the matrix partition follows from SK.partition_mass. -/
def leftGibbs {n : ℕ} (Γ β : ℝ) (g : LeftDisorder n) : Measure (LeftHistory n) :=
  let m := leftLoopMass (leftEnergy g) Γ β
  ENNReal.ofReal ((m.real univ)⁻¹) • m

/- The retained variable is an L² overlap array AND the two actual families
of moments on that very array. Repeated labels in the finite word count. -/
def leftClock : Measure ℝ := volume.restrict (Ioc 0 1)

instance leftClockProbability : IsProbabilityMeasure leftClock := by
  constructor
  simp [leftClock, Real.volume_Ioc]

abbrev leftClock2 := leftClock.prod leftClock
abbrev LeftKern := Lp ℝ 2 leftClock2

instance leftKernMeasurable : MeasurableSpace LeftKern := borel LeftKern
instance leftKernBorel : BorelSpace LeftKern := ⟨rfl⟩

instance leftKernSecondCountable : SecondCountableTopology LeftKern := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact Lp.SecondCountableTopology

def leftOverlap {n : ℕ} (x y : LeftCube n) : ℝ :=
  (∑ i, leftSign x i * leftSign y i) / n

def leftCross {n : ℕ} (β : ℝ) (p r : LeftHistory n) (y : ℝ × ℝ) : ℝ :=
  leftOverlap (leftPathAt (β * y.1) p.start p.count p.tape)
    (leftPathAt (β * y.2) r.start r.count r.tape)

theorem leftJointTape {n : ℕ} (x : LeftCube n) (k : ℕ) :
    Measurable (fun y : LeftTape n k × ℝ => leftPathAt y.2 x k y.1) := by
  induction k generalizing x with
  | zero => exact measurable_const
  | succ k ih =>
    have a : Measurable (fun y : Fin n × (LeftTape n k × ℝ) =>
        leftPathAt y.2.2 (leftFlip y.1 x) k y.2.1) :=
      measurable_from_prod_countable_right fun i => ih (leftFlip i x)
    change Measurable (fun y : (Fin n × ℝ × LeftTape n k) × ℝ =>
      if y.2 < y.1.2.1 then x else leftPathAt y.2 (leftFlip y.1.1 x) k y.1.2.2)
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst.snd.fst)
      measurable_const (a.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.snd.prodMk measurable_snd)))

theorem leftTimePath {n : ℕ} (β : ℝ) (p : LeftHistory n) :
    Measurable (fun u => leftPathAt (β * u) p.start p.count p.tape) :=
  (leftJointTape p.start p.count).comp (measurable_const.prodMk (measurable_const.mul measurable_id))

theorem leftAbsSign {n : ℕ} (x : LeftCube n) (i : Fin n) : |leftSign x i| = 1 := by
  unfold leftSign
  split <;> simp

theorem leftOverlapBound {n : ℕ} (x y : LeftCube n) : |leftOverlap x y| ≤ 1 := by
  by_cases h : 0 < n
  · unfold leftOverlap
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mpr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp [abs_mul, leftAbsSign]
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos h
    simp [leftOverlap]

theorem leftCrossMem {n : ℕ} (β : ℝ) (p r : LeftHistory n) :
    MemLp (leftCross β p r) 2 leftClock2 := by
  have hm : Measurable (leftCross β p r) :=
    (measurable_of_finite (fun z : LeftCube n × LeftCube n => leftOverlap z.1 z.2)).comp
      (((leftTimePath β p).comp measurable_fst).prodMk ((leftTimePath β r).comp measurable_snd))
  exact MemLp.of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall (fun _ => by
      rw [Real.norm_eq_abs]
      exact leftOverlapBound _ _))

def leftBlock {n : ℕ} (β : ℝ) (p r : LeftHistory n) : LeftKern :=
  (leftCrossMem β p r).toLp _

abbrev LeftBand := ↥(Icc (-1 : ℝ) 1)
abbrev LeftMomentKey := (d : ℕ) × (Fin d → ℕ)
abbrev LeftRetained := ((ℕ × ℕ) → LeftKern) × (LeftMomentKey → LeftBand × LeftBand)

def leftTimeMean {n : ℕ} (β : ℝ) (p : LeftHistory n) (j : Fin n) : ℝ :=
  ∫ t, leftSpin p j (β * t) ∂leftClock

theorem leftTimeMeanBound {n : ℕ} (β : ℝ) (p : LeftHistory n) (j : Fin n) :
    |leftTimeMean β p j| ≤ 1 := by
  rw [leftTimeMean, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
  exact Eventually.of_forall (fun _ => by
    rw [Real.norm_eq_abs, leftSpin, leftAbsSign])

def leftSiteMoment {n d : ℕ} (β : ℝ) (r : Fin d → ℕ)
    (p : ℕ → LeftHistory n) (j : Fin n) : ℝ :=
  ∏ a, leftTimeMean β (p (r a)) j

theorem leftSiteMomentBound {n d : ℕ} (β : ℝ) (r : Fin d → ℕ)
    (p : ℕ → LeftHistory n) (j : Fin n) : |leftSiteMoment β r p j| ≤ 1 := by
  rw [leftSiteMoment, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    (fun a _ => leftTimeMeanBound β (p (r a)) j)

def leftEmpiricalMoment {n d : ℕ} (β : ℝ) (r : Fin d → ℕ) (p : ℕ → LeftHistory n) : ℝ :=
  (∑ j, leftSiteMoment β r p j) / n

theorem leftEmpiricalMomentBound {n d : ℕ} (hn : 0 < n) (β : ℝ)
    (r : Fin d → ℕ) (p : ℕ → LeftHistory n) : |leftEmpiricalMoment β r p| ≤ 1 := by
  unfold leftEmpiricalMoment
  rw [abs_div, Nat.abs_cast]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
  rw [one_mul]
  calc
    |∑ i, leftSiteMoment β r p i| ≤ ∑ i, |leftSiteMoment β r p i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => leftSiteMomentBound β r p i
    _ = n := by simp

def leftRetain {n : ℕ} (β : ℝ) (i : Fin n) (p : ℕ → LeftHistory n) : LeftRetained :=
  (fun j => leftBlock β (p j.1) (p j.2),
    fun k => (⟨leftSiteMoment β k.2 p i, abs_le.mp (leftSiteMomentBound β k.2 p i)⟩,
      ⟨leftEmpiricalMoment β k.2 p, abs_le.mp (leftEmpiricalMomentBound (Fin.pos i) β k.2 p)⟩))

/-- One disorder realization is drawn once. All the histories are independent
conditional on that SAME sample. The disorder mixture happens outside the
countably infinite product, never independently for each replica. -/
def leftRetainedMeasure {n : ℕ} (Γ β : ℝ) (i : Fin n) : Measure LeftRetained :=
  ((leftDisorder n).bind (fun g => Measure.infinitePi
    (fun _ : ℕ => leftGibbs Γ β g))).map (leftRetain β i)

def leftDiagonal (j : ℕ) (x : LeftRetained) : LeftKern := x.1 (j, j)

/- Decode exactly the native lag of the same retained diagonal. This keeps
the restricted-clock windows, both clips, EReal limsup, and the 2Γ dyadic
extension; there is no unrelated continuous or folded law witness. -/
def leftClip (x : ℝ) : ℝ := max (-1) (min 1 x)

def leftPinCrop (u ε : ℝ) : Set ℝ := Ioc (max 0 (u - ε)) (min 1 (u + ε))

def leftPinRectangle (u v ε : ℝ) : Set (ℝ × ℝ) := leftPinCrop u ε ×ˢ leftPinCrop v ε

theorem leftPinRectangleMeas (u v ε : ℝ) : MeasurableSet (leftPinRectangle u v ε) :=
  measurableSet_Ioc.prod measurableSet_Ioc

def leftWindowFn (A : Set (ℝ × ℝ)) (x : ℝ × ℝ) : ℝ :=
  A.indicator (fun _ => (leftClock2.real A)⁻¹) x

theorem leftWindowMem {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    MemLp (leftWindowFn A) 2 leftClock2 :=
  (memLp_const _).indicator hA.nullMeasurableSet

def leftWindowValue (u v : ℝ) (k : ℕ) (D : LeftKern) : ℝ :=
  let ε : ℝ := ((k : ℝ) + 1)⁻¹
  leftClip (inner ℝ ((leftWindowMem (leftPinRectangleMeas u v ε)).toLp _) D)

def leftRetainedPin (u v : ℝ) (D : LeftKern) : ℝ :=
  leftClip (limsup (fun k => (leftWindowValue u v k D : EReal)) atTop).toReal

def leftTicks (β : ℝ) : Set ℝ :=
  Icc 0 β ∩ Set.range (fun p : ℕ × ℕ => (p.2 : ℝ) * (β / 2 ^ p.1))

def leftRetainedLag (Γ β : ℝ) (D : LeftKern) (t : ℝ) : ℝ :=
  ⨅ a : ↥(leftTicks β), leftRetainedPin (0 / β) (a.val / β) D +
    2 * Γ * |t - a.val|

def leftThermalKernel (β t w : ℝ) : ℝ :=
  (Real.exp (-t * w) + Real.exp (-(β - t) * w)) / (1 + Real.exp (-β * w))

end Paper1Palomar

end
end


@[expose] public section

/- Integrate in the protected public statement after importing/including
LeftDefinitions and the finite-spectrum declarations. No native SK imports. -/
namespace Paper1Palomar

open MeasureTheory Set Filter Topology
open scoped ENNReal Topology

/-- The original fixed-temperature phase on the strong support of the
diagonal marginal of an n-first joint retained law, with its own spectrum. -/
def OriginalArticleStrongPhase (Γ β : ℝ) (law : SpectrumP) : Prop :=
  0 ≤ Γ ∧ 0 < β ∧
    ∃ (N : ℕ → ℕ) (i : ∀ k, Fin (N k))
      (ρ : ProbabilityMeasure LeftRetained) (j : ℕ) (D : LeftKern)
      (η : ℕ → ProbabilityMeasure LeftRetained),
      Tendsto N atTop atTop ∧
      (∀ k, (η k : Measure LeftRetained) = leftRetainedMeasure Γ β (i k)) ∧
      Tendsto η atTop (𝓝 ρ) ∧
      D ∈ (ρ.toMeasure.map (leftDiagonal j)).support ∧
      NonnegFreq law ∧
      ∀ t ∈ Icc 0 β, leftRetainedLag Γ β D t =
        ∫ w, leftThermalKernel β t w ∂(law : Measure ℝ)

/-- Every weak accumulation law of the realized ordered phases in a left
neighborhood has positive zero-frequency mass. No phase existence or
uniqueness is assumed or claimed. The same θ is used in the right branch. -/
def ArticleLeftConclusion (θ : ℝ) : Prop :=
  ∃ ε > 0, ∀ Γ : ℝ, 1 < Γ → θ - ε < Γ → Γ < θ →
    ∀ β : ℕ → ℝ, (∀ n, 0 < β n) → Tendsto β atTop atTop →
    ∀ ν : ℕ → SpectrumP, (∀ n, OriginalArticleStrongPhase Γ (β n) (ν n)) →
    ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ v : SpectrumP,
      Tendsto (ν ∘ φ) atTop (𝓝 v) → 0 < (v : Measure ℝ) {0}

end Paper1Palomar

end


@[expose] public section

/- Standalone Challenge post-import fragment. Uncompiled. -/
namespace Paper1Palomar
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Topology

def coldGibbsCorrelation (ν : SpectrumP) (t : ℝ) : ℝ :=
  ∫ w, Real.exp (-w * |t|) ∂(ν : Measure ℝ)

def articleS (ρ : Measure ℝ) (z : ℝ) : ℝ :=
  ∫ w, 2*w/(w^2+z) ∂ρ

def articlePi (ρ : Measure ℝ) (z : ℝ) : ℝ :=
  articleS ρ z / (1+(articleS ρ z)^2)

/-- Local L¹ convergence of the rescaled density, not pointwise convergence. -/
def OhmicDensityLocalL1 (ρ : Measure ℝ) (v : ℝ) : Prop :=
  ∀ L : ℝ, 0 < L →
    Tendsto (fun ε => ∫ x in Icc 0 L,
      |(ρ.rnDeriv volume (ε*x)).toReal / ε - v/Real.pi*x|) (𝓝[>] 0) (𝓝 0)

/-- One positive coefficient for all limits on the same cold Gibbs law. -/
structure ArticleCriticalAt (ν : SpectrumP) (P : Measure ℝ) (v : ℝ) : Prop where
  static_eq_one : articleS (ν : Measure ℝ) 0 = 1
  proper_finite : IsFiniteMeasure P
  proper_fourier : ∀ s : ℝ, charFun P s = (articlePi (ν : Measure ℝ) (s^2) : ℂ)
  coefficient_pos : 0<v
  coefficient_moment : v^2 = 2*(∫ t,t^2 ∂P)
  reciprocal_limit : Tendsto (fun x=>((articlePi (ν : Measure ℝ) (x^2))⁻¹-2)/x^2)
    (𝓝[>] 0) (𝓝 (v^2))
  susceptibility_limit : Tendsto (fun x=>(1-articleS (ν : Measure ℝ) (x^2))/x)
    (𝓝[>] 0) (𝓝 v)
  cumulative_limit : Tendsto (fun x=>(ν : Measure ℝ).real (Ioc 0 x)/x^2)
    (𝓝[>] 0) (𝓝 (v/(2*Real.pi)))
  autocorrelation_limit : Tendsto (fun t=>t^2*coldGibbsCorrelation ν t) atTop (𝓝 (v/Real.pi))
  resolved_density_local_L1 : OhmicDensityLocalL1 (ν : Measure ℝ) v

/-- First take n→∞ at each fixed positive β, then take β→∞. -/
structure ArticleRightAt (Γstar Γ : ℝ) (ν : SpectrumP) : Prop where
  volume_then_cold : ∃ u : ℝ→SpectrumP,
    (∀ β : ℝ, 0<β →
      WeakInProb (fun n : ℕ=>bondLaw (n+1)) (fun n=>bondSpectrum (Nat.succ_pos n) Γ β) (u β)) ∧
      Tendsto u atTop (𝓝 ν)
  nonnegative_frequency : NonnegFreq ν
  density_dominated : (ν : Measure ℝ)≤ENNReal.ofReal (1/Real.pi) • (volume : Measure ℝ)
  density_exists : (ν : Measure ℝ) ≪ volume
  no_elastic : (ν : Measure ℝ) {0}=0
  hard_local_gap : Γstar<Γ → ∃ g>0,(ν : Measure ℝ).support ⊆ Ici g
  critical : Γ=Γstar → ∃ P : Measure ℝ, ∃ v : ℝ, ArticleCriticalAt ν P v

/-- Review-stage projection only. The full theorem binds the same witness on both sides. -/
def RightCriticalConclusion : Prop :=
  ∃ Γstar : ℝ, 1<Γstar ∧ Γstar<2 ∧
    (∀ Γ≥Γstar, ∃ ν : SpectrumP, ArticleRightAt Γstar Γ ν)
end
end Paper1Palomar

end


@[expose] public section

namespace Paper1Palomar

/-- The thermodynamic original-model local spectrum has a hard cold gap above
    the common threshold; at the endpoint the imaginary-time autocorrelation
    has the Miller–Huse inverse-square asymptotic. Below it, the specified
    cold accumulations carry elastic mass. -/
def ArticleTarget : Prop :=
  ∃ Γstar : ℝ, 1 < Γstar ∧ Γstar < 2 ∧
    (∀ Γ ≥ Γstar, ∃ ν : SpectrumP, ArticleRightAt Γstar Γ ν) ∧
    ArticleLeftConclusion Γstar
end Paper1Palomar

/-- Standalone article result, with the same field in all three regimes. -/
theorem SK.Palomar.gap_ohmic_dichotomy : Paper1Palomar.ArticleTarget := by
  sorry

end
