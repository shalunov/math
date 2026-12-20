module
public import SKTNumStep

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


def maxDraw [NeZero b] (z : Fin b → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty z

def drawMean (b : ℕ) := if h : b = 0 then (0:ℝ) else
  letI : NeZero b := ⟨h⟩
  ∫ z, maxDraw z ∂white (Fin b)

theorem draw_mean (b : ℕ) [NeZero b] : drawMean b = ∫ z, maxDraw z ∂white (Fin b) := by
  simp only [drawMean,dif_neg (NeZero.ne b)]

theorem draw_attain [NeZero b] (z : Fin b → ℝ) : ∃ i, maxDraw z = z i := by
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
  exact ⟨_,e⟩

theorem draw_lower [NeZero b] (z : Fin b → ℝ) (i : Fin b) : z i ≤ maxDraw z :=
  Finset.le_sup' z (Finset.mem_univ i)

theorem draw_int (b : ℕ) [NeZero b] : Integrable maxDraw (white (Fin b)) := by
  have a : Measurable (@maxDraw b _) := by
    have e := Finset.measurable_sup' (s:=Finset.univ) Finset.univ_nonempty
      (f:=fun i : Fin b => fun z : Fin b → ℝ => z i) (fun i _ => measurable_pi_apply i)
    convert e using 1
    funext z
    simp [maxDraw,Finset.sup'_apply]
  refine (integrable_finsetSum Finset.univ (fun i _ => (white_int (ι:=Fin b) i).abs)).mono'
    a.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  obtain ⟨i,e⟩ := draw_attain z
  rw [Real.norm_eq_abs,e]
  exact Finset.single_le_sum (f:=fun i => |z i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)

-- REPORTS
end SK
end
end
#check SK.draw_mean
#print axioms SK.draw_mean
#check SK.draw_attain
#print axioms SK.draw_attain
#check SK.draw_lower
#print axioms SK.draw_lower
#check SK.draw_int
#print axioms SK.draw_int
