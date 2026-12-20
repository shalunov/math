module
public import SKMFinite

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}

def closeTo (k l : ℕ) (i : Fin m) := {x : ReplicaTape | level k (l+1) ≤ (x (i,m)).val}

theorem close_meas (k l : ℕ) (i : Fin m) : MeasurableSet (closeTo k l i) :=
  measurableSet_le measurable_const (measurable_subtype_coe.comp (measurable_pi_apply _))

theorem weighted_join (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (k : ℕ) (i : Fin m) (f : Pattern m l → ℝ) :
    m * (∫ x, (closeTo k l i).indicator (fun y => f (keys k l m y)) x ∂ρ.toMeasure) =
      mixKeys ρ k (fun c => (copies c (c i) - slabMass (overlapMarginal ρ) k l) * f c) := by
  let size := fun c : Pattern m l => (c i (Fin.last l)).card
  let d := slabMass (overlapMarginal ρ) k l
  have p (c : Pattern m l) (y : ReplicaPanel m) (a : y ∈ shape k c) :
      (rowClass i {z | level k (l+1) ≤ z.val} y).card + 1 = size c := by
    change keyAt y k l = c at a
    subst c
    exact (meet_size ..).symm
  have e : mixKeys ρ k (fun c => ((copies c (c i):ℝ) - d) * f c) =
      mixKeys ρ k (fun c => ((size c:ℝ) - d) * f c) := by
    apply integral_congr_ae
    filter_upwards [Measure.support_mem_ae] with x hx
    dsimp only [keys]
    rw [key_count hg hb s hx,p _ _ (show firstPanel m x ∈ shape k (keyAt (firstPanel m x) k l) from rfl)]
  rw [shape_expand _ (keys_meas _) _ (close_meas ..),e,mix_expand,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc,show (m:ℝ) * ρ.toMeasure.real ({x | keys k l m x = c} ∩ closeTo k l i) =
    (size c - d) * ρ.toMeasure.real {x | keys k l m x = c} from
      cluster_weight hg hb s i (shape_meas k c) _ (p c)]
  ring

theorem mix_reindex (s : SelectedArray Γ β γ X N v ρ) (k : ℕ) (f : Pattern m l → ℝ)
    {e : Fin m → Fin n} (h : Function.Injective e) :
    (∫ x, f (keyAt (keySub (firstPanel n x) e) k l) ∂ρ.toMeasure) = mixKeys ρ k f := by
  have w := (shape_tame (shape_meas k) f).1
  have b := panel_exchange s _ ((Fin.val_injective (n:=n)).comp h)
  exact sampled_integral ⟨(sub_panel_cont _).measurable,b⟩ w |>.trans
    (sampled_integral (μ:=ρ.toMeasure) (ν:=panelLaw ρ m)
      ⟨(first_panel_cont m).measurable,rfl⟩ w).symm

-- REPORTS
end SK
end
end
#check SK.close_meas
#print axioms SK.close_meas
#check SK.weighted_join
#print axioms SK.weighted_join
#check SK.mix_reindex
#print axioms SK.mix_reindex
