module
public import SKGGError

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {T : (Fin m → History n) → ℝ}

def assSequence (Γ β γ : ℝ) (X : Kern) (N : ℕ → ℕ) (u : ℕ → ℕ → ℝ) :=
  Tendsto N atTop atTop ∧ (∀ i, 0 < N i ∧ (∀ j, u i j ∈ Set.Icc (1:ℝ) 2) ∧
    tensorGain (N i) Γ β γ X (u i) < physicalF Γ β X + 1/((i:ℝ)+1)) ∧
  ∀ k, Tendsto (fun i => normalizedSpread (N i) Γ β γ X (u i) k) atTop (𝓝 0)

def ggAt (Γ β γ : ℝ) (X : Kern) (n : ℕ) (a : ℕ → ℝ) (j : ℕ) (δ : ℝ) :=
  ∀ m : ℕ, ∀ e : Fin m, ∀ T : (Fin m → History n) → ℝ,
    Measurable T → (∀ x, |T x| ≤ 1) → |ggError Γ β γ X a j e T| < δ

theorem small_mark_gg (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2) (k : ℕ)
    {δ : ℝ} (p : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ K : Kern, ‖K‖ ≤ r → ∀ D ∈ optimizerSet β (physicalF Γ β) K,
      let X := shiftedMark (β^2/4) K D
      ∀ N u, assSequence Γ β γ X N u →
        ∀ᶠ i in atTop, ggAt Γ β γ X (N i) (u i) (k+1) δ := by
  obtain ⟨r,b,t⟩ := diagonal_suppression hg hb h (k+1) (show 0 < δ/4 by positivity)
  refine ⟨r,b,?_⟩
  intro K y D d X N u s
  filter_upwards [s.1.eventually (t K y D d),(s.2.2 k).eventually (gt_mem_nhds (half_pos p))]
    with i l z m e T w c
  obtain ⟨hn,ha,_⟩ := s.2.1 i
  exact (gg_estimate hg hb hn ha γ X D k e ⟨w,1,c⟩ c).trans_lt
    ((add_lt_add z (mul_lt_mul_of_pos_left (l (u i) ha) (by norm_num : (0:ℝ)<2))).trans_eq (by ring))

theorem selected_gg (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    {D : Kern} (d : D ∈ optimizerSet β (physicalF Γ β) 0) :
    let X := shiftedMark (β^2/4) 0 D
    ∃ N u, assSequence Γ β γ X N u ∧ ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ i in atTop, ggAt Γ β γ X (N i) (u i) (k+1) δ := by
  intro X
  obtain ⟨N,u,s⟩ := selected_scores hg hb h X
  refine ⟨N,u,s,?_⟩
  intro k δ p
  obtain ⟨r,b,t⟩ := small_mark_gg hg hb h.2 k p
  exact t 0 (by simpa using b.le) D d N u s

-- REPORTS
end SK
end
end
#check SK.small_mark_gg
#print axioms SK.small_mark_gg
#check SK.selected_gg
#print axioms SK.selected_gg
