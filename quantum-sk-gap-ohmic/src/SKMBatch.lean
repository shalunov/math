module
public import SKMDraws

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {M B A : BTable} {c : Pattern m l}
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {F : ℝ → P → ℝ} {f : ℝ → ℝ}

abbrev Batch (P : Type) (m l : ℕ) := (Wind m l → ℝ) × (Fin m → P)
def batchLaw (μ : Measure P) (m l : ℕ) := (white (Wind m l)).prod (iidPaths μ m)

instance batchProb (μ : Measure P) [IsProbabilityMeasure μ] (m l : ℕ) :
    IsProbabilityMeasure (batchLaw μ m l) := by unfold batchLaw;infer_instance

def observation (c : Pattern m l) (r : ℕ → ℝ) (i : Fin m) (z : Batch P m l) :=
  (field r z.1 (c i),z.2 i)

def markLoss (c : Pattern m l) (r : ℕ → ℝ) (F : ℝ → P → ℝ) (z : Batch P m l) (i : Fin m) :=
  lossY (-Function.uncurry F (observation c r i z))

def sampledTerm (c : Pattern m l) (r : ℕ → ℝ) (μ : Measure P) (F : ℝ → P → ℝ)
    (e : Fin n → Fin m) :=
  ∫ z, ∏ i, markLoss c r F z (e i) ∂batchLaw μ m l

theorem observation_meas (c : Pattern m l) (r : ℕ → ℝ) (i : Fin m) :
    Measurable (observation (P:=P) c r i) :=
  ((field_meas r _).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd)

theorem markLoss_tame (h : boundedBranch L F) (c : Pattern m l) (r : ℕ → ℝ) (i : Fin m) :
    Tame (fun z => markLoss c r F z i) := by
  have u : Tame (fun z => lossY (-Function.uncurry F z)) := by
    simpa using (loss_tame h.1 (fun z => h.2 z.1 z.2) 1).1
  exact pair_tame (r:=observation (P:=P) c r i) (f:=fun z => lossY (-Function.uncurry F z)) u (observation_meas c r i)

theorem draw_term_bound (h : boundedBranch L F) (c : Pattern m l) (r : ℕ → ℝ)
    (μ : Measure P) [IsProbabilityMeasure μ] (e : Fin n → Fin m) :
    |sampledTerm c r μ F e| ≤ 1 := by
  apply mark_expect_bound
  filter_upwards with z
  rw [Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  have b := loss_range (h.2 (field r z.1 (c (e i))) (z.2 (e i)))
  exact (abs_of_nonneg b.1).trans_le (b.2.trans (loss_lt L).le)

theorem term_restrict (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (k l : ℕ) (r : ℕ → ℝ) (μ : Measure P) [IsProbabilityMeasure μ]
    (h : boundedBranch L F) {e : Fin n → Fin m} (he : Function.Injective e) :
    sampledTerm (keys k l m x) r μ F e =
    sampledTerm (keyAt (keySub (firstPanel m x) e) k l) r μ F id := by
  obtain ⟨f,b,w⟩ := stretch_exists hg hb s hx he k l
  let c := keyAt (keySub (firstPanel m x) e) k l
  have p := (white_crop (stretch_inj b).2).prod (sample_coords μ he)
  have v : Tame (fun z => ∏ i, markLoss c r F z i) :=
    prod_tame _ fun i => markLoss_tame h c r i
  refine Eq.trans ?_ (sampled_integral p v.1)
  apply integral_congr_ae
  filter_upwards with z
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold markLoss observation keys
  rw [w i]
  rfl

theorem term_mix (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (k l : ℕ) (r : ℕ → ℝ) (μ : Measure P) [IsProbabilityMeasure μ]
    (h : boundedBranch L F) {e : Fin n → Fin m} (he : Function.Injective e) :
    mixKeys ρ k (fun c : Pattern m l => sampledTerm c r μ F e) =
    mixKeys ρ k (fun c : Pattern n l => sampledTerm c r μ F id) := by
  rw [← mix_reindex s k (fun c : Pattern n l => sampledTerm c r μ F id) he]
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae] with x hx
  exact term_restrict hg hb s hx k l r μ h he

-- REPORTS
end SK
end
end
#check SK.observation_meas
#print axioms SK.observation_meas
#check SK.markLoss_tame
#print axioms SK.markLoss_tame
#check SK.draw_term_bound
#print axioms SK.draw_term_bound
#check SK.term_restrict
#print axioms SK.term_restrict
#check SK.term_mix
#print axioms SK.term_mix
