module
public import SKDScan

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {z : GramSample} {Y : GramPoint → ℝ}
def nearMarked (z : GramSample) :=
  ∀ j i n, z (localIndex j i n z) ∈ Metric.ball (z j) (shrinkPin n)

theorem choice_limit (h : decodedGram hb z) (v : nearMarked z) (j i : ℕ) :
    Tendsto (fun n => z (physicalChoice hb j i n (gramBlocks hb z))) atTop (𝓝 (z j)) := by
  simp_rw [exact_choice hb h]
  exact shrinkPin_limit (v j i)

theorem scan_panel (h : decodedGram hb z) (v : nearMarked z) (j d : ℕ) :
    Tendsto (fun n => panelRead (physicalSearch hb j d n (gramBlocks hb z)) (gramBlocks hb z)) atTop
      (𝓝 (physicalSplit hb (blockCompletion (gramBlocks hb z)) j d)) := by
  apply tendsto_pi_nhds.mpr
  rintro ⟨i,k⟩
  let r := fun n => physicalSearch hb j d n (gramBlocks hb z)
  have e (a : Fin d) : Tendsto (fun n => z (r n a)) atTop (𝓝 (z j)) := choice_limit h v j a.val
  change Tendsto (fun n => gramBlocks hb z (r n i,r n k)) atTop
    (𝓝 (if i = k then gramBlocks hb z (j,j) else
      cloneActualDualRadius hb (blockCompletion (gramBlocks hb z)) j • probeMark hb 0))
  by_cases a : i = k
  · subst k
    simpa only [gramBlocks,↓reduceIte] using (e i).snd_nhds
  rw [if_neg a,h j,gramRadius,← real_inner_self_eq_norm_sq]
  apply (((e i).fst_nhds.inner (e k).fst_nhds).smul
    (tendsto_const_nhds (x:=probeMark hb 0))).congr
  intro n
  simp only [gramBlocks,if_neg ((r n).injective.ne a)]

theorem scan_convergence (h : decodedGram hb z) (v : nearMarked z)
    (u : ∀ j i, Tendsto (fun n => Y (z (localIndex j i n z))) atTop (𝓝 (Y (z j)))) :
    scanGood hb (physicalSearch hb) (gramTape hb Y z) := by
  intro j d
  refine ⟨scan_panel h v j d,fun i => ?_⟩
  let r := fun n => physicalChoice hb j i.val n (gramBlocks hb z)
  have g : Tendsto (fun n => z (r n)) atTop (𝓝 (z j)) := choice_limit h v j i.val
  have b : Tendsto (fun n => Y (z (r n))) atTop (𝓝 (Y (z j))) := by
    simp only [r,exact_choice hb h];exact u _ _
  let Pt := fun k => pinnedBias hb k (gramTape hb Y z)
  have a (k : ℕ) : Pt k = ((z k).2,‖(z k).1‖^2,Y (z k)) := by
    unfold Pt pinnedBias gramTape
    dsimp only
    rw [h k]
    simp [gramBlocks,gramRadius]
  change Tendsto (fun n => Pt (r n)) atTop (𝓝 (Pt j))
  simp_rw [a]
  exact g.snd_nhds.prodMk_nhds ((g.fst_nhds.norm.pow 2).prodMk_nhds b)

-- REPORTS
end SK
end
end
#check SK.choice_limit
#print axioms SK.choice_limit
#check SK.scan_panel
#print axioms SK.scan_panel
#check SK.scan_convergence
#print axioms SK.scan_convergence
