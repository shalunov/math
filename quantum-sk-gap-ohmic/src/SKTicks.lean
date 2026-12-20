module
public import SKGridLag

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
variable {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}

theorem node_refine (β : ℝ) (m i k : ℕ) :
    node β (m+k) (i*2^k) = node β m i := by
  unfold node widthD
  push_cast
  rw [pow_add]
  field_simp

theorem tick_sub (hb : 0 < β) (a b : Tick β) (e : a.val ≤ b.val) :
    b.val-a.val ∈ ticks β := by
  refine ⟨⟨sub_nonneg.mpr e,(sub_le_self _ a.property.1.1).trans b.property.1.2⟩,?_⟩
  obtain ⟨⟨m,i⟩,hi⟩ := a.property.2
  obtain ⟨⟨k,j⟩,hj⟩ := b.property.2
  have f : node β (m+k) (i*2^k) = a.val := (node_refine ..).trans hi
  have g : node β (m+k) (j*2^m) = b.val := by rw [add_comm,node_refine];exact hj
  have h : i*2^k ≤ j*2^m := by
    rw [← f,← g,node,node] at e
    exact Nat.cast_le.mp (le_of_mul_le_mul_right e (widthD_pos hb _))
  refine ⟨⟨m+k,j*2^m-i*2^k⟩,?_⟩
  change node β (m+k) _ = _
  rw [← f,← g,node,Nat.cast_sub h,sub_mul];rfl

def reflectTick (hb : 0 < β) (a : Tick β) : Tick β :=
  ⟨β-a.val,tick_sub hb a (lastTick hb) a.property.1.2⟩

def lowerTick (hb : 0 < β) (m : ℕ) (t : ℝ) : Tick β :=
  let i := cellIndex β m t
  let w := endpoints hb i
  ⟨lo β i,⟨w.1,w.2.1.le.trans w.2.2⟩,⟨m,i.val⟩,rfl⟩

theorem lower_interior (hb : 0 < β) (m : ℕ) (t : ℝ) : (lowerTick hb m t).val < β :=
  let w := endpoints hb (cellIndex β m t)
  w.2.1.trans_le w.2.2

theorem lower_before (hb : 0 < β) (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 β) :
    (lowerTick hb m t).val ≤ t := (index_spec m ht).1

theorem lower_tendsto (hb : 0 < β) {t : ℝ} (ht : t ∈ Icc 0 β) :
    Tendsto (fun m => (lowerTick hb m t).val) atTop (𝓝 t) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (widthD_limit β) (fun _ => dist_nonneg) ?_
  intro m
  change dist (lowerTick hb m t).val t ≤ _
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (lower_before hb m ht))]
  exact (sub_le_sub (index_spec m ht).2 (le_refl (lowerTick hb m t).val)).trans_eq (by
    change hi β (cellIndex β m t)-lo β (cellIndex β m t) = _
    unfold hi lo node;push_cast;ring)

-- REPORTS
end SK
end
end
#check SK.node_refine
#print axioms SK.node_refine
#check SK.tick_sub
#print axioms SK.tick_sub
#check SK.lower_interior
#print axioms SK.lower_interior
#check SK.lower_before
#print axioms SK.lower_before
#check SK.lower_tendsto
#print axioms SK.lower_tendsto
