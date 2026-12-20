module
public import SKMWhiteStep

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

def gaussianMark (f : ℝ → ℝ) (w : ℝ) (y z : ℝ) := f (y+w*z)

theorem gaussian_branch (u : Measurable f) (w d : ℝ) :
    logBranch (gaussianReal 0 1) d (gaussianMark f w) = massStep d w f := by
  funext y
  have v : Measurable (fun z => gaussianMark f w y z) := by unfold gaussianMark;fun_prop
  have e := measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()
  rw [logBranch,massStep]
  split_ifs
  · exact (sampled_integral e v).symm
  rw [← sampled_integral (g:=fun z => Real.exp (d*gaussianMark f w y z)) e ((measurable_const (a:=d)).mul v).exp]
  rfl

theorem gaussian_cells (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support) (k l m : ℕ) (r : ℕ → ℝ)
    (u : Measurable f) (g : Wind m l → ℝ) :
    (∫ z, ∏ i, lossY (-f (field r g (keys k l m x i)+r l*z (keys k l m x i (Fin.last l))))
      ∂white (Finset (Fin m))) =
      blocks (keys k l m x) (plug r (lossMom (gaussianReal 0 1) (gaussianMark f (r l))) g) := by
  let c := keys k l m x
  let H := fun (a : Code m l) (z : ℝ) => lossY (-f (field r g a + r l*z)) ^ copies c a
  have v (a) : Measurable (H a) := by unfold H lossY;fun_prop
  have w := white_distinct (used c) (last_distinct hg hb s hx k l m) H v
  refine Eq.trans ?_ w
  apply integral_congr_ae
  filter_upwards with z
  exact (block_powers c (fun a => lossY (-f (field r g a + r l*z (a (Fin.last l)))))).symm

theorem gaussian_link (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support) (k l m : ℕ) (r : ℕ → ℝ)
    (u : Measurable f) (b : ∀ y, -f y ∈ Set.Icc 0 L) :
    bundle (keys k (l+1) m x) r (fixedMom f) =
    bundle (keys k l m x) r (lossMom (gaussianReal 0 1) (gaussianMark f (r l))) := by
  let c := keys k l m x
  let Y := fun (z : (Wind m l → ℝ) × (Finset (Fin m) → ℝ)) (i : Fin m) =>
    field r z.1 (c i)+r l*z.2 (c i (Fin.last l))
  let W := fun z => ∏ i, lossY (-f (Y z i))
  have z : Tame W := by
    have g : Tame (fun y => lossY (-f y)) := by simpa using (loss_tame u b 1).1
    refine prod_tame _ fun i => pair_tame (r:=fun z => Y z i) g ?_
    unfold Y field
    fun_prop
  have w := sampled_integral (white_level m l) z.1
  rw [integral_prod _ (tame_int z)] at w
  rw [bundle_power]
  refine Eq.trans ?_ (w.trans ?_)
  · apply integral_congr_ae
    filter_upwards with p
    unfold W Y
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [field,Fin.sum_univ_castSucc]
    rfl
  apply integral_congr_ae
  filter_upwards with g
  exact gaussian_cells hg hb s hx k l m r u g

-- REPORTS
end SK
end
end
#check SK.gaussian_branch
#print axioms SK.gaussian_branch
#check SK.gaussian_cells
#print axioms SK.gaussian_cells
#check SK.gaussian_link
#print axioms SK.gaussian_link
