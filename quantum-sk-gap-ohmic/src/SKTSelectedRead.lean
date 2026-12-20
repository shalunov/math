module
public import SKTRateLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem line_rate_exists [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) (u : ↥Band) (k : ℕ) (a : 0 < t) (b : t ≤ 1/2)
    (h : meshLine Γ β X α u k 0 + t*d < meshLine Γ β X α u k t) :
    ∃ x ∈ Set.Ico (0:ℝ) t, d ≤ lineRate Γ β X α u k x := by
  by_contra! hd
  apply h.not_ge
  apply image_le_of_deriv_right_le_deriv_boundary (B:=fun y => meshLine Γ β X α u k 0 + y*d)
    (B':=fun _ => d) (f':=lineRate Γ β X α u k)
    (mesh_cont hg hb X u k b) (fun x hx =>
      mesh_right hg hb X u k ⟨hx.1,lt_trans hx.2 (by linarith)⟩) (by simp) (by fun_prop)
    (fun x _ => by simpa using! (((hasDerivAt_id' x).mul_const d).const_add
      (meshLine Γ β X α u k 0)).hasDerivWithinAt)
    (fun x hx => (hd x hx).le) (show t ∈ Set.Icc (0:ℝ) t from ⟨a.le,le_rfl⟩)

variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

theorem selected_probe_rate (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (u : ↥Band) (v : 0 ≤ u.val)
    {δ ε : ℝ} (p : 0 < δ) (h : 0 < ε) :
    let X := shiftedMark (β^2/4) 0 D
    ∀ᶠ k in atTop, ∃ x ∈ Set.Ico (0:ℝ) δ,
      β^2/4*(secondMass ρ - u.val^2) - ε ≤ lineRate Γ β X (overlapMarginal ρ) u k x := by
  intro X
  let t := min δ (1/2)
  have ht : 0 < t := lt_min p (by norm_num)
  have b : t ≤ 1/2 := min_le_right _ _
  have j : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.le,by linarith⟩
  let A := β^2/4*(secondMass ρ - u.val^2) - ε
  have m : continuumNum Γ β X (pointMove (overlapMarginal ρ) u 0) + t*A <
      continuumNum Γ β X (pointMove (overlapMarginal ρ) u t) := by
    have w := segment_min hg hb e d s a u v j
    simp only [Set.mem_ofPred_eq, continuumPrice, move_start, move_square u j] at w
    rw [move_start]
    unfold X A secondMass
    linarith [mul_pos ht h]
  have l := (mesh_line_limit (α:=overlapMarginal ρ) hg hb X u (t:=0)
    ⟨le_rfl,zero_le_one⟩).add_const (t*A)
  filter_upwards [l.eventually_lt (mesh_line_limit hg hb X u j) m] with k hk
  obtain ⟨x,hx,i⟩ := line_rate_exists hg hb X u k ht b hk
  exact ⟨x, ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩, i⟩

-- REPORTS
end SK
end
end
#check SK.line_rate_exists
#print axioms SK.line_rate_exists
#check SK.selected_probe_rate
#print axioms SK.selected_probe_rate
