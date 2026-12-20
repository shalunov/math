module
public import SKMSelectedTag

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

def tween (M B : BTable) (t : ℝ) : BTable := fun j y => (1-t)*M j y + t*B j y

def primitiveCell (d : ℝ) (M B A : BTable) : Prop :=
  niceCell M ∧ niceCell B ∧ niceCell A ∧ (∀ y, A 0 y = 0) ∧
  ∀ j : ℕ, 0 < j → ∀ y, B j y - M j y = j * (lowerT A j y - payT d A j y)

theorem tween_nice (a : niceCell M) (b : niceCell B) (t : ℝ) : niceCell (tween M B t) :=
  fun j => tame_add (tame_mul (tame_const _) (a j)) (tame_mul (tame_const _) (b j))

theorem plug_cap (a : niceCell M) (b : niceCell B) (r : ℕ → ℝ) (y : Code m l) (j : ℕ) :
    LocalCap (fun t g => plug r (tween M B t) g y j) :=
  window_add (window_mul (scalar_window (a:=fun t => 1-t) (by fun_prop))
    (fixed_window (pair_tame (a j) (field_meas r y))))
    (window_mul (scalar_window continuous_id) (fixed_window (pair_tame (b j) (field_meas r y))))

theorem tagged_cap (a : niceCell M) (b : niceCell B) (w : niceCell A) (r : ℕ → ℝ)
    (c : Pattern m l) (i : Fin m) :
    LocalCap (fun t g => pinBlock c (plug r (tween M B t) g) (plug r A g) i) := by
  unfold pinBlock blocks
  refine prod_cap _ fun y => ?_
  dsimp only
  split_ifs
  · exact fixed_window (pair_tame (w _) (field_meas r y))
  exact plug_cap a b r y _

theorem window_difference {P : Type} [MeasurableSpace P] {f g : ℝ → P → ℝ}
    (a : LocalCap f) (b : LocalCap g) : LocalCap (fun t p => f t p - g t p) := by
  simp only [sub_eq_add_neg]
  simpa only [neg_one_mul] using window_add a (window_mul (fixed_window (tame_const (-1))) b)

theorem bundle_deriv (h : primitiveCell d M B A) (r : ℕ → ℝ) (c : Pattern m l) (t : ℝ) :
    HasDerivAt (fun u => bundle c r (tween M B u))
      (∑ i, (tagged c r (tween M B t) (lowerT A) i -
        tagged c r (tween M B t) (payT d A) i)) t := by
  obtain ⟨a,b,w,_,z⟩ := h
  have x : niceCell (lowerT A) := fun _ => w _
  let F := fun i u g => pinBlock c (plug r (tween M B u) g) (plug r (lowerT A) g) i
  let G := fun i u g => pinBlock c (plug r (tween M B u) g) (plug r (payT d A) g) i
  have f (i) : LocalCap (F i) := tagged_cap a b x r c i
  have v (i) : LocalCap (G i) := tagged_cap a b (pay_nice w d) r c i
  have e : LocalCap (fun u g => blocks c (plug r (tween M B u) g)) :=
    prod_cap _ (fun y => plug_cap a b r y _)
  have j := window_diff (μ:=white (Wind m l)) e
    (window_sum (F:=fun i u g => F i u g - G i u g) (fun i => window_difference (f i) (v i)))
  have iF (i) := tame_int (μ:=white _) (local_tame (f i) t)
  have iG (i) := tame_int (μ:=white _) (local_tame (v i) t)
  have g := j (fun u g => block_derivative c (fun s => plug r (tween M B s) g)
    (plug r (lowerT A) g) (plug r (payT d A) g) (t:=u) (fun y n hn => by
      unfold plug tween
      rw [← z n hn]
      refine ((((hasDerivAt_id' u).const_sub 1).mul_const (M n (field r g y))).add
        ((hasDerivAt_id' u).mul_const (B n (field r g y)))).congr_deriv ?_
      ring)) t
  rw [integral_finsetSum _ (f:=fun i p => F i t p - G i t p) (fun i _ => (iF i).sub (iG i))] at g
  simp only [integral_sub (iF _) (iG _)] at g
  exact g

-- REPORTS
end SK
end
end
#check SK.tween_nice
#print axioms SK.tween_nice
#check SK.plug_cap
#print axioms SK.plug_cap
#check SK.tagged_cap
#print axioms SK.tagged_cap
#check SK.window_difference
#print axioms SK.window_difference
#check SK.bundle_deriv
#print axioms SK.bundle_deriv
