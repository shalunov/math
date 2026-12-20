module
public import SKJoinReplica

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

theorem avg_extend (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (e : Fin m)
    {F : ReplicaPanel m → ℝ} (h : Continuous F) (p : ℕ) :
    offAvg (n:=n) Γ β γ X a p e (fun x => F (overlapPanel β x)) =
      replicaAvg β Γ γ X n a (ggPanel e F p) := by
  have i := sample_test_int hg hb hn ha γ X
    (pair_tame (r:=overlapPanel (n:=n) (m:=m+1) β)
      (compact_tame (gg_panel_cont e h p)) (overlap_panel_meas ..))
  unfold combinedLaw at i
  rw [replicaAvg,testAvg,combinedLaw,integral_prod _ i]
  apply integral_congr_ae
  filter_upwards with J
  have := cavity_prob hg hb X J
  apply integral_congr_ae
  filter_upwards [(common_average hn).1] with z b
  have : IsProbabilityMeasure (commonBath Γ β γ X a J z) :=
    reweight_prob _ ⟨common_meas β γ a z,_,fun q => (common_price hn a ha z b β γ q).2⟩
  exact off_panel β e h p _

def panelMean (ρ : ProbabilityMeasure ReplicaTape) (F : ReplicaPanel m → ℝ) :=
  ∫ x, F (firstPanel m x) ∂(ρ : Measure ReplicaTape)

theorem panel_gg (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (e : Fin m) {F : ReplicaPanel m → ℝ} (h : Continuous F) (b : ∀ x, |F x| ≤ 1) (k : ℕ) :
    panelMean ρ (ggPanel e F (k+1)) =
      panelMean ρ (ggPanel (0:Fin 1) (fun _ => 1) (k+1)) * panelMean ρ F := by
  let p := k+1
  let G := ggPanel (0:Fin 1) (fun _ => 1) p
  have i := s.sample Fin.val Fin.val_injective _ (gg_panel_cont e h p)
  have j := s.sample Fin.val Fin.val_injective G (gg_panel_cont _ continuous_const p)
  have l := s.sample Fin.val Fin.val_injective _ h
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique (i.sub (j.mul l))
  apply Metric.tendsto_nhds.mpr
  intro ε y
  filter_upwards [s.matched.2 k ε y] with r w
  obtain ⟨hn,ha,_⟩ := s.matched.1.2.1 r
  have q := w m e (fun x => F (overlapPanel β x)) (h.measurable.comp (overlap_panel_meas ..))
    (fun _ => b _)
  rw [ggError,avg_extend hg hb hn ha γ X e h] at q
  have t := avg_extend hg hb hn ha γ X (0:Fin 1) (F:=fun _ => 1) continuous_const (k+1)
  rw [t] at q
  rw [Real.dist_eq,sub_zero]
  exact q

-- REPORTS
end SK
end
end
#check SK.avg_extend
#print axioms SK.avg_extend
#check SK.panel_gg
#print axioms SK.panel_gg
