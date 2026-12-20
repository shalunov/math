module
public import SKClonePretopConditionalCoreSmoke
public import SKTClockBlocks

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical
namespace SK

variable {F G B : ℝ→ℝ} {C D : ℝ}

/-- The normalized forward read is stable under a uniform terminal
price perturbation with a bound independent of the number of
cells. Each comparison uses the full finite price, not a sum of
per-step denominator perturbations. -/
theorem clone_scalar_march_read_stable (hF : controlledLog C F) (hG : controlledLog D G)
    (hB : Tame B) (hCap : ∀ x,|B x|≤1) {ε : ℝ} (hC : ∀ x,|F x-G x|≤ε)
    (w : ℕ→ℝ) (hw : inMass w) (s : ℝ) (l : ℕ) {θ : ℝ} (hθ : 0<θ) :
    |(∫ x,B x ∂march w s l F)-(∫ x,B x ∂march w s l G)|≤(2*ε+θ^2/2)/θ := by
  let P := fun H=>heatTower w (fun _=>s) l H 0
  let J := fun H=>∫ x,B x ∂march w s l H
  let I := fun (H : ℝ→ℝ) (x : ℝ)=>H x+θ*B x
  have htest := tame_mul (tame_const θ) hB
  have core {H : ℝ→ℝ} {K : ℝ} (hh : controlledLog K H) :
      θ*J H≤P (I H)-P H ∧ P (I H)-P H≤θ*J H+θ^2/2 := by
    let μ := march w s l H
    have : IsProbabilityMeasure μ := march_prob hh (fun i=>(hw i).1) s l
    have e := march_insert hh htest hw s l
    change (∫ x,θ*B x ∂μ) ≤ P (I H)-P H ∧
      Real.exp (P (I H)-P H) ≤ ∫ x,Real.exp (θ*B x) ∂μ at e
    rw [integral_const_mul] at e
    have hs := clone_test_hoeffding (μ:=μ) hB.1.aemeasurable
      (ae_of_all _ (fun x=>abs_le.mp (hCap x))) θ
    exact ⟨e.1,Real.exp_le_exp.mp (e.2.trans hs)⟩
  have hFI : controlledLog (C+θ) (I F) := by
    refine ⟨hF.1.add htest.1,fun x=>?_⟩
    have e : |θ*B x|≤θ := by
      rw [abs_mul,abs_of_pos hθ]
      exact mul_le_of_le_one_right hθ.le (hCap x)
    exact (abs_add_le ..).trans ((add_le_add (hF.2 x) e).trans_eq (by ring))
  have hGI : controlledLog (D+θ) (I G) := by
    refine ⟨hG.1.add htest.1,fun x=>?_⟩
    have e : |θ*B x|≤θ := by
      rw [abs_mul,abs_of_pos hθ]
      exact mul_le_of_le_one_right hθ.le (hCap x)
    exact (abs_add_le ..).trans ((add_le_add (hG.2 x) e).trans_eq (by ring))
  have hFG (x : ℝ) : F x≤G x+ε := by linarith only [(abs_le.mp (hC x)).2]
  have hGF (x : ℝ) : G x≤F x+ε := by linarith only [(abs_le.mp (hC x)).1]
  have e₀ : P F≤P G+ε := tower_le hF hG (fun i=>(hw i).1) (fun _=>le_rfl) (fun _=>s) l hFG 0
  have e₁ : P G≤P F+ε := tower_le hG hF (fun i=>(hw i).1) (fun _=>le_rfl) (fun _=>s) l hGF 0
  have e₂ : P (I F)≤P (I G)+ε := tower_le hFI hGI (fun i=>(hw i).1) (fun _=>le_rfl)
    (fun _=>s) l (fun x=>by dsimp [I];linarith only [hFG x]) 0
  have e₃ : P (I G)≤P (I F)+ε := tower_le hGI hFI (fun i=>(hw i).1) (fun _=>le_rfl)
    (fun _=>s) l (fun x=>by dsimp [I];linarith only [hGF x]) 0
  obtain ⟨f₀,f₁⟩ := core hF
  obtain ⟨g₀,g₁⟩ := core hG
  change |J F-J G|≤(2*ε+θ^2/2)/θ
  rw [abs_le]
  refine ⟨?_,(le_div_iff₀ hθ).mpr ?_⟩
  · rw [neg_le,neg_sub]
    apply (le_div_iff₀ hθ).mpr
    linarith only [g₀,f₁,e₀,e₃]
  · linarith only [f₀,g₁,e₁,e₂]

theorem clone_scalar_single_cell_mass_error (hF : controlledLog C F) (hL : unitSlope F)
    {m : ℝ} (hm : m∈Icc (0:ℝ) 1) (r x : ℝ) :
    |massStep m r F x-massStep 1 r F x|≤2*heatModulus r := by
  have a := heat_first_bound hF hL x r
  have b := step_order (p:=0) (d:=1) (s:=r) (x:=x) (y:=x) hF hF le_rfl zero_le_one
    (fun _=>le_rfl)
  have c := step_order (p:=0) (d:=m) (s:=r) (x:=x) (y:=x) hF hF le_rfl hm.1 (fun _=>le_rfl)
  have d := heat_last_bound hF hL hm.1 hm.2 x r
  have e := heat_last_bound hF hL zero_le_one le_rfl x r
  rw [abs_le]
  constructor <;> linarith only [a,b,c,d,e]

/-- When one regular cell crosses the actual physical top, the
error from using its true CDF mass in place of the unit-mass
scalar extension is exactly one vanishing heat modulus error. -/
theorem clone_original_crossing_cell_price_error {Γ β q T r : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (X : Kern) (hVar : r^2=β^2*(T-q)) {m : ℝ} (hm : m∈Icc (0:ℝ) 1) (x : ℝ) :
    |massStep m r (terminalLog Γ β X T) x-terminalLog Γ β X q x|≤2*heatModulus r := by
  have hF : controlledLog |terminalLog Γ β X T 0| (terminalLog Γ β X T) := by
    rw [printed_terminal_eq]
    refine ⟨(continuous_iff_continuousAt.mpr fun y=>
      (scalar_terminal_actual_mean hΓ hβ X T y).continuousAt).measurable,fun y=>?_⟩
    rw [add_comm]
    exact terminal_linear hΓ hβ X T y
  have he := clone_scalar_single_cell_mass_error hF (terminal_unit hΓ hβ X T) hm r x
  rw [spin_heat hΓ hβ X q T x r hVar] at he
  exact he

end SK
end
end
#print axioms SK.clone_scalar_march_read_stable
#print axioms SK.clone_original_crossing_cell_price_error
