module
public import SKSelectedIdentities

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {T : (Fin m → History n) → ℝ}

def liveCounter (Γ β γ : ℝ) (X : Kern) (n : ℕ) (a : ℕ → ℝ) (e u q δ : ℝ) :=
  {z : PowerDraw n | z ∉ badPowers n ∧
    fixedGain Γ β X (commonTilt β γ a z) < physicalF Γ β X + e ∧
    u < testedFrequency Γ β X (commonTilt β γ a z) u ∧
    δ < scalarFrequency Γ β X (commonTilt β γ a z) q δ}

theorem deficit_draws (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    {e : ℝ} (p : 0 < e) :
    ∃ b u q δ r : ℝ, 0 < b ∧ 0 < u ∧ q ∈ Set.Ioc (0:ℝ) 1 ∧ 0 < δ ∧ 0 < r ∧
    ∀ K : Kern, ‖K‖ ≤ r → ∀ D ∈ optimizerSet β (physicalF Γ β) K,
      2*e < ringDeficit Γ β K D →
      let X := shiftedMark (β^2/4) K D
      ∀ N v, assSequence Γ β γ X N v →
        ∀ᶠ i in atTop, b < (powerLaw (N i)).real (liveCounter Γ β γ X (N i) (v i) e u q δ) := by
  obtain ⟨b,m,t⟩ := two_stage_threshold β p
  obtain ⟨u,y,s⟩ := tested_floor hg hb p
  obtain ⟨q,δ,r,j,l,o,c⟩ := scalar_witness hg hb p
  refine ⟨b,u,q,δ,r,m,y,j,l,o,?_⟩
  intro K k D d z X N v a
  have g := a.1.eventually ((t.and (c K k D d)).and (small_powers h o))
  filter_upwards [g,(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually
    (gt_mem_nhds (half_pos p))] with i w f
  obtain ⟨hn,ha,x⟩ := a.2.1 i
  by_contra! L
  have y1 := (mul_le_mul_of_nonneg_right (add_le_add le_rfl L)
    (show 0 ≤ e+β^2/2 by positivity)).trans w.1.1.1
  obtain ⟨z',m',n',g'⟩ := draw_excluding hg hb hn X γ ha p
    (x.trans (add_lt_add_right f _)) _ y1
  change 2*e < ringFree Γ β X - physicalF Γ β X at z
  have a1 : e < ringFree Γ β X - fixedGain Γ β X (commonTilt β γ (v i) z') := by linarith
  exact n' ⟨m',g',lt_of_not_ge (fun j' => a1.not_ge
    (s _ hn X _ (draw_tame hn β γ ha m') j')), w.1.2 _ (common_meas β γ (v i) z')
      (fun p' => (uniform_cost hn m' β γ (v i) ha p').2.trans (w.2 _ m')) a1⟩

-- REPORTS
end SK
end
end
#check SK.deficit_draws
#print axioms SK.deficit_draws
