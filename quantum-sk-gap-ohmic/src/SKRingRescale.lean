module
public import SKRingCeiling

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

variable {t : ℝ}

theorem free_arc_scale (ht : 0 < t) (Γ a b : ℝ) (n : ℕ) :
    propM (0 : Cube n → ℝ) (Γ/t) (t*a) (t*b) = propM 0 Γ a b := by
  have e := amp_hamiltonian ht (0 : Sample n) Γ
  have z : energy (0 : Sample n) = 0 := by funext x;simp [energy]
  rw [smul_zero,z] at e
  rw [propM_energy,propM_energy,energyExp,energyExp,e,smul_smul]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul]
  rw [show -((t:ℂ)*b - (t:ℂ)*a) = -((b:ℂ)-a)*t by ring]

theorem pins_scale (ht : 0 < t) (Γ β a : ℝ) (x : Rail n) (l : List ℝ) :
    markedM 0 (Γ/t) (t*β) (t*a) (pins (t*β) x l) = markedM 0 Γ β a (pins β x l) := by
  induction l generalizing a with
  | nil => exact free_arc_scale ht .. 
  | cons y l ih =>
    have u : atUnit (t*β) y = t*atUnit β y := by rw [atUnit,atUnit,mul_assoc]
    simp only [pins,List.map_cons,markedM,u,free_arc_scale ht]
    rw [show List.map (fun z => (atUnit (t*β) z,fun v => if v=x z then (1:ℂ) else 0)) l =
      pins (t*β) x l from rfl,ih]
    rfl

theorem free_time_scale (hg : 0 ≤ Γ) (hb : 0 < β) (ht : 0 < t) (n : ℕ) :
    (freeLoops n (Γ/t) (t*β)).map (rail (t*β)) = (freeLoops n Γ β).map (rail β) := by
  have a := div_nonneg hg ht.le
  have b := mul_pos ht hb
  have := free_prob a b n
  have := free_prob hg hb n
  apply rail_ext
  intro S x
  have v : MeasurableSet {p : Rail n | ∀ u ∈ S, p u = x u} := by
    have r : {p : Rail n | ∀ u ∈ S, p u = x u} = (S.restrict : Rail n → _) ⁻¹' {S.restrict x} := by
      ext p
      change (∀ u ∈ S, p u = x u) ↔ S.restrict p = S.restrict x
      exact ⟨fun h => funext fun i => h _ i.property,fun h i hi => congrFun h ⟨i,hi⟩⟩
    rw [r]
    exact S.measurable_restrict (measurableSet_singleton _)
  rw [Measure.map_apply (rail_m _) v,Measure.map_apply (rail_m _) v]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (freeLoops n (Γ/t) (t*β)).real (pinEvent (t*β) x S) =
    (freeLoops n Γ β).real (pinEvent β x S)
  apply Complex.ofReal_injective
  rw [pins_trace a b,pins_trace hg hb,show t*β*(Γ/t) = β*Γ by field_simp]
  simpa only [mul_zero] using congrArg (fun A => Matrix.trace A / (↑((2 * Real.cosh (β*Γ))^n) : ℂ))
    (pins_scale ht Γ β 0 x (S.sort (· ≤ ·)))

theorem ring_scale (hg : 0 ≤ Γ) (hb : 0 < β) (ht : 0 < t) (X : Kern) :
    ringFree (Γ/t) (t*β) X = ringFree Γ β X := by
  change Real.log (freeLogZ 1 (Γ/t) (t*β) X) = Real.log (freeLogZ 1 Γ β X)
  rw [free_push (mul_pos ht hb),free_push hb,free_time_scale hg hb ht]

-- REPORTS
end SK
end
end
#check SK.free_arc_scale
#print axioms SK.free_arc_scale
#check SK.pins_scale
#print axioms SK.pins_scale
#check SK.free_time_scale
#print axioms SK.free_time_scale
#check SK.ring_scale
#print axioms SK.ring_scale
