module
public import SKPowerSlice

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

def pickedTerm (I : Fin n → Fin m) (β : ℝ) (a : ℕ → ℝ) (h : PowerDraw n) (p : History m)
    (k : ℕ) := (1/2:ℝ)^(k+1)*a k*tensorForm (fun _ i => timeMean β (I i) p) (h k)

def pickedSum (I : Fin n → Fin m) (β γ : ℝ) (a : ℕ → ℝ) (h : PowerDraw n) (p : History m) :=
  (n:ℝ)^γ * ∑' k, pickedTerm I β a h p k

def pickedPart (I : Fin n → Fin m) (β γ : ℝ) (a : ℕ → ℝ) (s : Finset ℕ) (h : PowerDraw n)
    (p : History m) := (n:ℝ)^γ * ∑ k ∈ s, pickedTerm I β a h p k

theorem part_score (I : Fin n → Fin m) (β γ : ℝ) (a : ℕ → ℝ) (s : Finset ℕ) (h : PowerDraw n) :
    pickedPart I β γ a s h =
      gScore (fun _ => 0) (sliceLoad I β γ a s) 1 0 (flatPower s h) := by
  funext p
  simp only [gScore,Pi.one_apply,Pi.zero_apply,zero_mul,add_zero,zero_add,one_mul,Fintype.sum_sigma,
    pickedPart,pickedTerm,tensorForm,Finset.mul_sum]
  rw [← Finset.sum_attach]
  refine sum_congr rfl fun k _ => sum_congr rfl fun u _ => ?_
  simp only [sliceLoad,flatPower]
  ring

theorem part_value (μ : Measure (History m)) [IsProbabilityMeasure μ]
    (I : Fin n → Fin m) (β γ : ℝ) (a : ℕ → ℝ) (s : Finset ℕ) :
    (∫ h, Real.log (expoZ μ (pickedPart I β γ a s h)) ∂powerLaw n) =
      gValue μ (fun _ => 0) (sliceLoad I β γ a s) 1 0 := by
  simp_rw [part_score]
  have z := flat_law n s
  unfold gValue gLog
  rw [← z.map_eq,integral_map z.measurable.aemeasurable
    (g_z_m μ (tame_const 0) (slice_tame_load I β γ a s) 1 0).log.aestronglyMeasurable]

def pickedR (I : Fin n → Fin m) (β : ℝ) (z : Replicas m) :=
  (∑ i : Fin n, timeMean β (I i) z.1 * timeMean β (I i) z.2) / n

theorem slice_dot (hn : 0 < n) (I : Fin n → Fin m) (β γ : ℝ) (a : ℕ → ℝ) (s : Finset ℕ)
    (p q : History m) :
    ∑ j, sliceLoad I β γ a s j p * sliceLoad I β γ a s j q =
    ∑ k ∈ s, ((1/2:ℝ)^(k+1)*a k)^2 * ((n:ℝ)^(2*γ) * pickedR I β (p,q)^(k+1)) := by
  rw [Fintype.sum_sigma,← Finset.sum_attach s]
  refine sum_congr rfl fun k _ => ?_
  let c := (n:ℝ)^γ * ((1/2:ℝ)^(k.val+1)*a k.val)
  have e (u : TensorIndex n (k.val+1)) :
      sliceLoad I β γ a s ⟨k,u⟩ p * sliceLoad I β γ a s ⟨k,u⟩ q =
      c^2 * (multiCoeff (fun _ i => timeMean β (I i) p) u *
        multiCoeff (fun _ i => timeMean β (I i) q) u) := by
    simp only [sliceLoad,c];ring
  simp_rw [e]
  rw [← Finset.mul_sum,tensor_dot,show 2*γ = γ+γ by ring,Real.rpow_add (by positivity)]
  simp only [Finset.prod_const,card_univ,Fintype.card_fin,pickedR,c]
  ring

-- REPORTS
end SK
end
end
#check SK.part_score
#print axioms SK.part_score
#check SK.part_value
#print axioms SK.part_value
#check SK.slice_dot
#print axioms SK.slice_dot
