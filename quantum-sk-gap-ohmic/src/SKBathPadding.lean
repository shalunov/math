module
public import SKGainFloor

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}
variable {V : History n → ℝ} {ι : Type} [Fintype ι]

theorem bath_offset_int (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (g : Sample n)
    (f : History n → ℝ) :
    (∫ p, f p ∂cavityBath Γ β X g) =
      ∫ p, f p ∂cavityBath Γ β X (padBonds (fun i => coupling i g)) := by
  let l := cavityAmp n
  let c := Real.exp (l*(-β * offset g))
  have e (p : History n) : pathWeight β l (-(l^2*β^2/4)) X g p * f p =
      c * (pathWeight β l (-(l^2*β^2/4)) X (padBonds (fun i => coupling i g)) p * f p) := by
    rw [← mul_assoc]
    congr 1
    simp only [c,pathWeight,offset_act β g,← Real.exp_add]
    congr 1;ring
  rw [cavityBath,cavityBath,bath_integral hg hb,bath_integral hg hb,offset_volume Γ β _ _ X g,← pad_z]
  unfold l at e
  simp_rw [e]
  rw [integral_const_mul,mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem bath_offset (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (g : Sample n) :
    cavityBath Γ β X g = cavityBath Γ β X (padBonds (fun i => coupling i g)) := by
  have := cavity_prob hg hb X g
  have := cavity_prob hg hb X (padBonds (fun i => coupling i g))
  ext S m
  rw [← ofReal_measureReal (μ:=cavityBath Γ β X g) (s:=S),
    ← ofReal_measureReal (μ:=cavityBath Γ β X (padBonds (fun i => coupling i g))) (s:=S)]
  apply congrArg ENNReal.ofReal
  rw [← integral_indicator_one m,← integral_indicator_one m,bath_offset_int hg hb X g]

theorem marked_bath_event (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (V : History n → ℝ)
    (E : Measure (History n) → Prop) :
    (disorder n).real {g | E (markedBath Γ β X V g)} ≤
    (bondLaw n).real {J | E (markedBath Γ β X V (padBonds J))} := by
  let S := {J : Bonds n | E (markedBath Γ β X V (padBonds J))}
  let f := fun g : Sample n => fun i => coupling i g
  have e : {g | E (markedBath Γ β X V g)} = f ⁻¹' S := by
    ext g
    change E (reweight (cavityBath Γ β X g) V) ↔ E (reweight (cavityBath Γ β X (padBonds (f g))) V)
    rw [bath_offset hg hb X g]
  rw [e,Measure.real,Measure.real,← original_law]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (Measure.le_map_apply (measurable_pi_lambda _ coupling_meas).aemeasurable _)

-- REPORTS
end SK
end
end
#check SK.bath_offset_int
#print axioms SK.bath_offset_int
#check SK.bath_offset
#print axioms SK.bath_offset
#check SK.marked_bath_event
#print axioms SK.marked_bath_event
