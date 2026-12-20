module
public import SKReplicaMarginal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

theorem panel_expand (ρ : ProbabilityMeasure ReplicaTape) (e : Fin m)
    {F : ReplicaPanel m → ℝ} (h : Continuous F) (p : ℕ) :
    panelMean ρ (ggPanel e F p) =
      (∑ j ∈ Finset.univ.erase e, ∫ z, mixedPair F p z ∂linkedLaw ρ m e j) -
      m * ∫ z, mixedPair F p z ∂linkedLaw ρ m e m := by
  simp_rw [link_moment ρ _ _ h p]
  let S := Finset.univ.erase e
  let g := fun (i : ℕ) (x : ReplicaTape) => F (firstPanel m x) * pairRead x e i ^ p
  have u (i : ℕ) : Integrable (g i) (ρ : Measure ReplicaTape) :=
    compact_int _ ((h.comp (first_panel_cont m)).mul ((pair_read_cont e i).pow p))
  have l (x : ReplicaTape) : ggPanel e F p (firstPanel (m+1) x) =
      (∑ i ∈ S, g i x) - m * g m x := by
    unfold ggPanel
    rw [mul_sub,Finset.mul_sum,mul_left_comm _ (m:ℝ)]
    rfl
  rw [panelMean]
  simp_rw [l]
  rw [integral_sub (integrable_finsetSum S (fun i _ => u i)) ((u m).const_mul _),
    integral_finsetSum S (fun i _ => u i),integral_const_mul]

theorem panel_single (ρ : ProbabilityMeasure ReplicaTape) (p : ℕ) :
    panelMean ρ (ggPanel (0:Fin 1) (fun _ => 1) p) =
    -(∫ x, pairRead x 0 1 ^ p ∂(ρ : Measure ReplicaTape)) := by
  rw [panel_expand ρ _ continuous_const p,link_moment ρ _ _ continuous_const p]
  simp

theorem predictive_moment (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (e : Fin m) {F : ReplicaPanel m → ℝ} (h : Continuous F) (b : ∀ x, |F x| ≤ 1) (p : ℕ) :
    m * (∫ z, mixedPair F p z ∂linkedLaw ρ m e m) =
      (∫ z, mixedPair F p z ∂(panelLaw ρ m).prod (overlapMarginal ρ)) +
      (∑ j ∈ Finset.univ.erase e, ∫ z, mixedPair F p z ∂linkedLaw ρ m e j) := by
  rw [independent_moment ρ h]
  cases p with
  | zero =>
    have r (i : ℕ) : (∫ z, mixedPair F 0 z ∂linkedLaw ρ m e i) = panelMean ρ F := by
      rw [link_moment ρ _ _ h];simp [panelMean]
    simp only [r,pow_zero,integral_const,probReal_univ,one_smul,mul_one,Finset.sum_const,nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ e),Finset.card_univ,Fintype.card_fin,
      Nat.cast_sub (show 1 ≤ m from Nat.succ_le_of_lt (Fin.pos e)),Nat.cast_one]
    ring
  | succ p =>
    have q := panel_gg hg hb s e h b p
    rw [panel_expand ρ _ h,panel_single] at q
    linarith

-- REPORTS
end SK
end
end
#check SK.panel_expand
#print axioms SK.panel_expand
#check SK.panel_single
#print axioms SK.panel_single
#check SK.predictive_moment
#print axioms SK.predictive_moment
