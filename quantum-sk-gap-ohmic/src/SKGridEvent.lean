module
public import SKBilinear

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

theorem path_right (x : Cube n) (k : ℕ) (w : Tape n k) (t : ℝ) :
    ∀ᶠ u in 𝓝[≥] t, pathAt u x k w = pathAt t x k w := by
  induction k generalizing x with
  | zero => exact Eventually.of_forall (fun _ => rfl)
  | succ k ih =>
    change Fin n × ℝ × Tape n k at w
    by_cases h : t < w.2.1
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with u hu
      simp only [pathAt,if_pos h,if_pos (show u < w.2.1 from hu)]
    filter_upwards [self_mem_nhdsWithin, ih (Micro.flip w.1 x) w.2.2] with u hu he
    have g := (le_of_not_gt h).trans (show t ≤ u from hu)
    simp only [pathAt,if_neg (not_lt.mpr g),if_neg h,he]

theorem right_probe {a b t : ℝ} {P : ℝ → Prop} (ht : t ∈ Icc a b)
    (e : ∀ᶠ u in 𝓝[≥] t, P u) :
    ∃ r ∈ insert b (Set.range ((↑) : ℚ → ℝ)), r ∈ Icc a b ∧ P r := by
  obtain ⟨u,hu,g⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp e
  rcases ht.2.eq_or_lt with h|h
  · exact ⟨b,Set.mem_insert _ _,h ▸ ht,g ⟨h.le,h ▸ hu⟩⟩
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min h hu)
  exact ⟨q,.inr ⟨q,rfl⟩,⟨ht.1.trans hq.le,(lt_min_iff.mp hq').1.le⟩,
    g ⟨hq.le,(lt_min_iff.mp hq').2⟩⟩

variable {m : ℕ} (β ε : ℝ) (i j : Cell m)
def missCell (p : History n) (t v : ℝ) :=
  ε < |Q p t v - bilinear β i j p t v|

def badSquare (n : ℕ) : Set (History n) :=
  {p | ∃ t ∈ box β i, ∃ v ∈ box β j, missCell β ε i j p t v}

def badGrid (n m : ℕ) : Set (History n) :=
  ⋃ i : Cell m, ⋃ j : Cell m, badSquare β ε i j n

theorem bad_square_meas (n : ℕ) : MeasurableSet (badSquare β ε i j n) := by
  let T (i : Cell m) := insert (hi β i) (Set.range ((↑) : ℚ → ℝ)) ∩ box β i
  have c (i : Cell m) : (T i).Countable :=
    ((Set.countable_range _).insert _).mono Set.inter_subset_left
  have e : badSquare β ε i j n = ⋃ t ∈ T i, ⋃ v ∈ T j, {p | missCell β ε i j p t v} := by
    ext p
    simp only [badSquare,Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨t,ht,v,hv,h⟩
      have q : ∀ᶠ s in 𝓝[≥] t, missCell β ε i j p s v := by
        have hc : Continuous (fun s => |Q p t v - bilinear β i j p s v|) := by
          unfold bilinear along unitPos;fun_prop
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((hc.tendsto t).eventually (lt_mem_nhds h)),
          path_right p.start p.count p.tape t] with s hs he
        have f : spinPath p s = spinPath p t := he
        unfold missCell Q
        rw [f];exact hs
      obtain ⟨s,hs,hs',g⟩ := right_probe ht q
      have z : ∀ᶠ w in 𝓝[≥] v, missCell β ε i j p s w := by
        have hc : Continuous (fun w => |Q p s v - bilinear β i j p s w|) := by
          unfold bilinear along unitPos;fun_prop
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((hc.tendsto v).eventually (lt_mem_nhds g)),
          path_right p.start p.count p.tape v] with w hw he
        have f : spinPath p w = spinPath p v := he
        unfold missCell Q
        rw [f];exact hw
      obtain ⟨w,hw,hw',f⟩ := right_probe hv z
      exact ⟨s,⟨hs,hs'⟩,w,⟨hw,hw'⟩,f⟩
    · rintro ⟨s,hs,w,hw,h⟩;exact ⟨s,hs.2,w,hw.2,h⟩
  rw [e]
  refine MeasurableSet.biUnion (c i) (fun t _ => MeasurableSet.biUnion (c j) (fun v _ => ?_))
  unfold missCell bilinear along
  apply measurableSet_lt measurable_const
  apply (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable.comp
  repeat' first | exact Q_meas _ _ _ | exact measurable_const |
    apply Measurable.add | apply Measurable.mul | apply Measurable.neg

theorem bad_grid_meas (n m : ℕ) : MeasurableSet (badGrid β ε n m) :=
  MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun j => bad_square_meas β ε i j n))

-- REPORTS
end SK
end
end
#check SK.path_right
#print axioms SK.path_right
#check SK.right_probe
#print axioms SK.right_probe
#check SK.bad_square_meas
#print axioms SK.bad_square_meas
#check SK.bad_grid_meas
#print axioms SK.bad_grid_meas
