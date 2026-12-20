module
public import SKBathFactors

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ γ : ℝ} {a : ℕ → ℝ} {K D : Kern}
variable {V : History n → ℝ} {ι : Type} [Fintype ι]

def tiltedBase (β : ℝ) (X : Kern) (V : History n → ℝ) (p : History n) := localMark β X p + V p
def scaledSite (β : ℝ) (i : Bond n) (p : History n) := cavityAmp n * siteLoad β i p

theorem tiltedBase_tame (v : Tame V) (β : ℝ) (X : Kern) : Tame (tiltedBase β X V) :=
  tame_add (local_tilt_tame ..) v

theorem scaled_tame (β : ℝ) (i : Bond n) : Tame (scaledSite β i) :=
  tame_mul (tame_const _) (site_tame β i)

theorem tiltedBase_score (hn : 0 < n) (β : ℝ) (X : Kern) (V : History n → ℝ)
    (g : Sample n) (p : History n) :
    Real.exp (gScore (tiltedBase β X V) (scaledSite β) 1 (renorm 1) g p) =
    pathWeight β (cavityAmp n) (-(cavityAmp n ^ 2*β^2/4)) X g p * Real.exp (V p) := by
  rw [pathWeight,← Real.exp_add]
  congr 1
  simp only [gScore,tiltedBase,scaledSite,renorm,localMark,siteLoad,Pi.one_apply,one_mul,
    Finset.sum_add_distrib,Gaction,linear,markTerm,Qblock,
    mul_mul_mul_comm (cavityAmp n) _ (cavityAmp n),mul_left_comm (g _) (cavityAmp n),
    ← Finset.mul_sum,clockCoeff_product hn]
  rw [show (∑ i, g i * clockCoeff β p i) = ∑ i, clockCoeff β p i * g i from
    sum_congr rfl fun _ _ => mul_comm ..]
  ring

theorem live_integral (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (X : Kern) (v : Tame V) (g : Sample n) (f : History n → ℝ) :
    (∫ p, f p ∂reweight (freeLoops n Γ β) (gScore (tiltedBase β X V) (scaledSite β) 1 (renorm 1) g)) =
    ∫ p, f p ∂reweight (cavityBath Γ β X g) V := by
  have := free_prob hg hb n
  have := cavity_prob hg hb X g
  rw [reweight_int (score_tame (tiltedBase_tame v β X) (scaled_tame β) _ _ _),reweight_int v,
    expoZ,expoZ,cavityBath,bath_integral hg hb,bath_integral hg hb,
    div_div_div_cancel_right₀ (volume_pos hg hb (cavityAmp n) (-(cavityAmp n ^ 2*β^2/4)) X g).ne']
  simp_rw [tiltedBase_score hn,mul_assoc]

def sameLog (Γ β : ℝ) (X : Kern) (V : History n → ℝ)
    (d : Duo n 1 → ℝ) (G : ι → Duo n 1 → ℝ) :=
  ∫ g : Bond n ⊕ ι → ℝ, Real.log (∫ p,
    (∫ q, Real.exp (gScore d G 1 (renorm 1) (g ∘ Sum.inr) (p,q)) ∂freeLoops 1 Γ β)
    ∂reweight (cavityBath Γ β X (g ∘ Sum.inl)) V) ∂white (Bond n ⊕ ι)

theorem same_log (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (X : Kern) (v : Tame V) {d : Duo n 1 → ℝ} (m : Tame d)
    {G : ι → Duo n 1 → ℝ} (w : ∀ i, Tame (G i)) :
    logAdd (freePair n 1 Γ β) (fun z => tiltedBase β X V z.1) (livePart β) d G =
      sameLog Γ β X V d G := by
  have := free_prob hg hb n
  have := free_prob hg hb 1
  apply integral_congr_ae
  filter_upwards with g
  have t := score_tame (tiltedBase_tame v β X) (scaled_tame β) 1 (renorm 1) (g ∘ Sum.inl)
  exact congrArg Real.log ((reweight_lift (freeLoops n Γ β) (freeLoops 1 Γ β) t
    (score_tame m w 1 (renorm 1) (g ∘ Sum.inr))).trans (live_integral hg hb hn X v _ _))

-- REPORTS
end SK
end
end
#check SK.tiltedBase_tame
#print axioms SK.tiltedBase_tame
#check SK.scaled_tame
#print axioms SK.scaled_tame
#check SK.tiltedBase_score
#print axioms SK.tiltedBase_score
#check SK.live_integral
#print axioms SK.live_integral
#check SK.same_log
#print axioms SK.same_log
