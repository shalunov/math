module

public import SKR102PositiveOscillatorProbe
public import SKReflection

@[expose] public section


noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Micro WardSpectral
open scoped ENNReal Topology RealInnerProductSpace
namespace SK

/-- Exact two rank-one terms across the physical midpoint for the literal
calibrated oscillator. This is the sum kernel in reflected half times,
not an arbitrary positive clock operator. -/
theorem r102_probe_cross_half_rank_two {β u w s t : ℝ}
    (hb : 0<β) (hu : 0<u) (hw : 0<w)
    (hs : s∈Icc (0:ℝ) (β/2)) (ht : t∈Icc (0:ℝ) (β/2)) :
    (β^2/2)*r102ProbeBath β u w (s+t) =
      (u/(1+Real.exp (-β*w)))*
        (Real.exp (-s*w)*Real.exp (-t*w)+
          Real.exp (-β*w)*(Real.exp (s*w)*Real.exp (t*w))) := by
  have h : s+t∈Icc (0:ℝ) β := ⟨add_nonneg hs.1 ht.1,by linarith only [hs.2,ht.2]⟩
  have a : Real.exp (-s*w)*Real.exp (-t*w)=Real.exp (-(s+t)*w) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have b : Real.exp (-β*w)*(Real.exp (s*w)*Real.exp (t*w))=
      Real.exp (-(β-(s+t))*w) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [r102_physical_probe_fold_on_clock hb hu hw h,a,b,thermal]
  ring

/-- Exact many-spin marked probability relative to the original spin
Gibbs path measure; the positive normalization is the actual marked
partition, not a one-site or auxiliary mixed partition. -/
theorem r102_marked_law_from_original_gibbs {n : ℕ} {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (K : Kern) (g : Sample n) :
    tiltedPathLaw Γ β K g =
      ENNReal.ofReal ((volumeZ Γ β 1 0 K g)⁻¹ *
        (Micro.partition (Micro.basis (energy g) Γ) β /
          Micro.partition (Micro.basis (0 : Cube n → ℝ) Γ) β)) •
          (gibbsLoops (energy g) Γ β).withDensity
            (fun p=>ENNReal.ofReal (Real.exp (localMark β K p))) := by
  let M := fun p : History n=>ENNReal.ofReal (Real.exp (localMark β K p))
  have mM : Measurable M := (local_tilt_tame β K n).1.exp.ennreal_ofReal
  have e : (fun p : History n=>ENNReal.ofReal (pathWeight β 1 0 K g p)) = expG β g*M := by
    funext p
    change ENNReal.ofReal (pathWeight β 1 0 K g p)=expG β g p*M p
    simp only [pathWeight,one_mul,markTerm,zero_mul,add_zero,localMark,expG,M]
    rw [Real.exp_add,ENNReal.ofReal_mul (by positivity)]
  have f : 0≤(volumeZ Γ β 1 0 K g)⁻¹ := (inv_nonneg.mpr (volume_pos hg hb ..).le)
  rw [tiltedPathLaw,e,withDensity_mul _ (expG_meas β g) mM,physical_tilt hg hb g,
    withDensity_smul_measure,smul_smul,← ENNReal.ofReal_mul f]

theorem r102_positive_probe_law_from_original_gibbs {n : ℕ} {Γ β u w : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (hu : 0<u) (hw : 0<w) (g : Sample n) :
    tiltedPathLaw Γ β (u • probeMark hb w) g =
      ENNReal.ofReal ((volumeZ Γ β 1 0 (u • probeMark hb w) g)⁻¹ *
        (Micro.partition (Micro.basis (energy g) Γ) β /
          Micro.partition (Micro.basis (0 : Cube n → ℝ) Γ) β)) •
          (gibbsLoops (energy g) Γ β).withDensity
            (fun p=>ENNReal.ofReal (Real.exp (r102PhysicalProbeAction (n:=n) β u w p))) := by
  simp_rw [r102_actual_positive_probe_action hb hu hw]
  exact r102_marked_law_from_original_gibbs hg hb (u • probeMark hb w) g

#print axioms SK.r102_probe_cross_half_rank_two
#print axioms SK.r102_marked_law_from_original_gibbs
#print axioms SK.r102_positive_probe_law_from_original_gibbs
end SK
