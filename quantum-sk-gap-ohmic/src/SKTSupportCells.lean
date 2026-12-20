module
public import SKTClockBlocks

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


theorem slab_full [IsProbabilityMeasure α] (a : AdmissibleTop hb D α z)
    (ht : t < 1) {k i : ℕ} (v : (timeMap t z).val < level k (i+1)) :
    slabMass (rescaledLaw t α) k i = 1 := by
  have j : {y : ↥Band | (timeMap t y).val < level k (i+1)} =ᵐ[α] Set.univ := by
    filter_upwards [Measure.support_mem_ae] with y hy
    exact propext (iff_of_true ((time_mono ht (a.2.1 y hy).2).trans_lt v) (Set.mem_univ y))
  rw [rescaled_cell,Measure.real_def,measure_congr j,measure_univ,ENNReal.toReal_one]

theorem slab_open_gap (ht : t < z.val)
    (o : ∀ u ∈ Set.Ioo t z.val, u ∉ lawSupport α)
    {k i : ℕ} (v : level k (i+1) ≤ (timeMap t z).val) :
    slabMass (rescaledLaw t α) k i = lawMass α t := by
  have p := ht.trans_le z.property.2
  rw [rescaled_cell,lawMass,Measure.real_def,Measure.real_def]
  congr 1
  apply measure_congr
  filter_upwards [Measure.support_mem_ae] with y hy
  apply propext
  constructor
  · intro j
    by_contra! e
    have h : y.val < z.val := lt_of_not_ge
      (fun u => (not_lt_of_ge (v.trans (time_mono p u))) j)
    exact o y.val ⟨lt_of_not_ge e,h⟩ ⟨y,hy,rfl⟩
  intro j
  exact lt_of_le_of_lt (time_after p j) (by unfold level; positivity)

theorem tail_price_mesh [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (a : AdmissibleTop hb D α z) (X : Kern) (p : z.val ≤ t) (h : t ≤ 1) (k : ℕ) :
    heatTower (slabMass (rescaledLaw t α) k) (treeSite (flowScale β t) k) (k+1)
      (terminalLog Γ β X 1) = terminalLog Γ β X t := by
  rcases h.eq_or_lt with e|e
  · subst t
    have u (w : ℕ → ℝ) (l : ℕ) : heatTower w (fun _ => 0) l (terminalLog Γ β X 1) =
        terminalLog Γ β X 1 := by
      induction l with
      | zero => rfl
      | succ l ih =>
        change heatTower _ _ l (massStep _ 0 _) = _
        rw [step_zero];exact ih
    unfold treeSite
    simpa only [flowScale,sub_self,mul_zero,Real.sqrt_zero,zero_div] using
      u (slabMass (rescaledLaw 1 α) k) (k+1)
  have j := clock_two_steps (k:=k) (w:=slabMass (rescaledLaw t α) k) hg hb X h
    (d:=0) le_rfl (Nat.zero_le _) (by intros;omega) (fun i _ =>
      slab_full a e ((time_after e p).trans_lt (by unfold level;positivity)))
  simpa [level,step_zero] using j

theorem backward_tail [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (a : AdmissibleTop hb D α z) (X : Kern) (t : ℝ) (p : t ∈ Set.Icc z.val 1) :
    backwardHeat Γ β X α t = terminalLog Γ β X t := by
  funext x
  apply tendsto_nhds_unique (backward_mesh hg hb X α t x)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun k =>
    congrFun (tail_price_mesh hg hb a X p.1 p.2 k).symm x)

-- REPORTS
end SK
end
end
#check SK.slab_full
#print axioms SK.slab_full
#check SK.slab_open_gap
#print axioms SK.slab_open_gap
#check SK.tail_price_mesh
#print axioms SK.tail_price_mesh
#check SK.backward_tail
#print axioms SK.backward_tail
