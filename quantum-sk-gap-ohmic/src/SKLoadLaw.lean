module
public import SKCombinedLoad

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

def allWhite (s : Finset ℕ) (z : Combined n) : LoadIndex n s → ℝ :=
  Sum.elim z.1 (flatPower s z.2)

theorem all_white_law (n : ℕ) (s : Finset ℕ) :
    MeasurePreserving (allWhite (n:=n) s) (combinedLaw n) (white (LoadIndex n s)) :=
  (MeasurePreserving.symm (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : LoadIndex n s => ℝ)) (white_pair (Bond n) (CutIndex n s))).comp
      ((MeasurePreserving.id (disorder n)).prod (flat_law n s))

def bathBase (Γ β : ℝ) (X : Kern) (J : Sample n) :=
  Real.log (volumeZ Γ β (cavityAmp n) (-(cavityAmp n^2*β^2/4)) X J)

def cutLog (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (s : Finset ℕ) (z : Combined n) :=
  bathBase Γ β X z.1 + Real.log (expoZ (cavityBath Γ β X z.1) (pickedPart id β γ a s z.2))

theorem cut_load_eq (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (γ : ℝ) (X : Kern)
    (a : ℕ → ℝ) (s : Finset ℕ) (z : Combined n) :
    cutLog Γ β γ X a s z = gLog (freeLoops n Γ β) (localMark β X) (jointLoad n β γ a s)
      1 (jointWick n s) (allWhite s z) := by
  have := cavity_prob hg hb X z.1
  have p := expo_pos (μ:=cavityBath Γ β X z.1) (part_tame_pick id β γ a s z.2)
  rw [cutLog,bathBase,gLog,allWhite]
  rw [expoZ,cavityBath,bath_integral hg hb] at p ⊢
  rw [Real.log_div (div_ne_zero_iff.mp p.ne').1 (volume_pos hg hb ..).ne',add_sub_cancel,expoZ]
  simp_rw [split_load hn]

theorem cut_variance (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ≤ 1/2) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (X : Kern) (s : Finset ℕ) :
    let f := cutLog (n:=n) Γ β γ X a s
    MemLp f 2 (combinedLaw n) ∧
      (∫ z, (f z - ∫ y, f y ∂combinedLaw n)^2 ∂combinedLaw n) ≤ (n:ℝ)*(β^2+4) := by
  intro f
  have := free_prob hg hb n
  let g := gLog (freeLoops n Γ β) (localMark β X) (jointLoad n β γ a s) 1 (jointWick n s)
  have m : Measurable g := (g_z_m _ (local_tilt_tame ..) (load_tame n β γ a s) _ _).log
  have l : MemLp g 2 (white (LoadIndex n s)) :=
    score_ltwo (local_tilt_tame ..) (load_tame n β γ a s) _
  have v := all_white_law n s
  have e : f = g ∘ allWhite s := funext (cut_load_eq hg hb hn γ X a s)
  rw [e]
  refine ⟨l.comp_measurePreserving v,?_⟩
  have j (u : (LoadIndex n s → ℝ) → ℝ) (y : Measurable u) :
      (∫ z, (u ∘ allWhite s) z ∂combinedLaw n) = ∫ x, u x ∂white (LoadIndex n s) :=
    (integral_map v.measurable.aemeasurable y.aestronglyMeasurable).symm.trans (by rw [v.map_eq])
  rw [j g m]
  refine (j (fun x => (g x - ∫ z, g z ∂white (LoadIndex n s))^2)
    ((m.sub measurable_const).pow_const _)).le.trans ?_
  exact (loaded_variance (local_tilt_tame ..) (load_tame n β γ a s) _ (cost_covers ha β γ s)).trans
    (cost_squares hn h β s)

-- REPORTS
end SK
end
end
#check SK.all_white_law
#print axioms SK.all_white_law
#check SK.cut_load_eq
#print axioms SK.cut_load_eq
#check SK.cut_variance
#print axioms SK.cut_variance
