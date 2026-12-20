module
public import SKFSuffix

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


def tracks (i : ℕ → ℕ) (t : ℝ) := (∀ k, i k ≤ k+1) ∧
  Tendsto (fun k => level k (i k)) atTop (𝓝 t)

theorem left_index (k : ℕ) (h : t ∈ Set.Icc (0:ℝ) 1) :
    clockIndex k t ≤ k+1 ∧ level k (clockIndex k t) ≤ t ∧
      t < level k (clockIndex k t) + 1/((k:ℝ)+1) := by
  have v : 0 ≤ t*((k:ℝ)+1) := mul_nonneg h.1 (by positivity)
  have b : ((clockIndex k t):ℝ) ≤ t*((k:ℝ)+1) := Nat.floor_le v
  have c : ((clockIndex k t):ℝ) ≤ ↑k+1 := b.trans (mul_le_of_le_one_left (by positivity) h.2)
  refine ⟨by exact_mod_cast c,(div_le_iff₀ (by positivity)).mpr b,?_⟩
  rw [level,←add_div,lt_div_iff₀ (by positivity)]
  exact Nat.lt_floor_add_one _

theorem inner_index (k : ℕ) (h : t ∈ Set.Ico (0:ℝ) 1) : clockIndex k t < k+1 := by
  have b := (left_index k (t:=t) ⟨h.1,h.2.le⟩).2.1.trans_lt h.2
  rw [level,div_lt_iff₀ (by positivity),one_mul] at b
  exact_mod_cast b

theorem tracks_floor {r : ℕ → ℝ} (a : ∀ k, r k ∈ Set.Icc (0:ℝ) 1)
    (e : Tendsto r atTop (𝓝 t)) : tracks (fun k => clockIndex k (r k)) t := by
  have j (k) := left_index k (a k)
  refine ⟨fun k => (j k).1,?_⟩
  have b := e.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le b e
    (fun k => sub_le_iff_le_add.mpr (j k).2.2.le) (fun k => (j k).2.1)

theorem tracks_right (v : t ∈ Set.Ico (0:ℝ) 1) :
    tracks (fun k => clockIndex k t + 1) t := by
  have a := tracks_floor (r:=fun _ => t) (fun _ => ⟨v.1,v.2.le⟩) tendsto_const_nhds
  refine ⟨fun k => inner_index k v,?_⟩
  simpa only [level,Nat.cast_succ,add_div,add_zero] using
    a.2.add tendsto_one_div_add_atTop_nhds_zero_nat

variable [IsProbabilityMeasure α] {i : ℕ → ℕ}

omit [IsProbabilityMeasure α] in
theorem trailing_control (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (k i : ℕ) :
    ∃ C, controlledLog C (trailing Γ β X α k i) :=
  heat_tree_control (w:=fun j => slabMass α k (j+i)) _ _ (terminal_controlled hg hb X)
    (fun _ => measureReal_nonneg)

theorem trailing_spatial (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (k i : ℕ) :
    Spatial (trailing Γ β X α k i) 0 :=
  tower_spatial (w:=fun j => slabMass α k (j+i)) (terminal_controlled hg hb X)
    (terminal_unit hg hb X 1) (terminal_spatial hg hb X 1) ⟨zero_le_one,le_rfl⟩
    (fun _ => slab_unit k _) (fun _ _ p => monotone_nat_of_le_succ (slab_order _)
      (Nat.add_le_add_right p _)) _ _ (fun _ _ => measureReal_le_one)

theorem trailing_uniform (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (a : tracks i t)
    {ε : ℝ} (v : 0 < ε) : ∀ᶠ k in atTop, ∀ x,
    |trailing Γ β X α k (i k) x - backwardHeat Γ β X α t x| < ε := by
  have h := moving_close (α:=α) (terminal_controlled hg hb X) (terminal_unit hg hb X 1)
    β a.2 (half_pos v)
  filter_upwards [h,(modulus_vanish β).eventually (gt_mem_nhds (half_pos v))] with k f g x
  apply (abs_sub_le _ (backwardHeat Γ β X α (level k (i k)) x) _).trans_lt
  exact (add_lt_add ((grid_error hg hb X (a.1 k) x).trans_lt g) (f x)).trans_eq (add_halves _)
-- REPORTS
end SK
end
end
#check SK.left_index
#print axioms SK.left_index
#check SK.inner_index
#print axioms SK.inner_index
#check SK.tracks_floor
#print axioms SK.tracks_floor
#check SK.tracks_right
#print axioms SK.tracks_right
#check SK.trailing_control
#print axioms SK.trailing_control
#check SK.trailing_spatial
#print axioms SK.trailing_spatial
#check SK.trailing_uniform
#print axioms SK.trailing_uniform
