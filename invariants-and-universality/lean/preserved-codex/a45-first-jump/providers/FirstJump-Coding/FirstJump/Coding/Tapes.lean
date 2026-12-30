import FirstJump.Coding.Condition
import PrintedRawMissingFairSplit841

/-! Specialization to the monograph's interleaving and fair measure. -/
open MeasureTheory
open Filter (Tendsto atTop)
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass
  (join split join_continuous split_continuous split_join join_split split_measurePreserving)
open scoped Topology Classical
noncomputable section
namespace FirstJump.Coding

theorem split_law : MeasurePreserving split fairHaar ν := split_measurePreserving

def input (x R : Tape) : Tape × Tape :=
  (join (join (x, (split R).1), (split R).2), (split R).2)

def vd (S : Schedule) (d : ℕ) (x R : Tape) := stage S d (input x R)
def v (S : Schedule) (x R : Tape) := limit S (input x R)
def current (S : Schedule) (d : ℕ) (x R : Tape) := state S d (input x R)

theorem input_join (x r t : Tape) : input x (join (r,t)) = (join (join (x,r),t), t) := by
  simp only [input, split_join]

theorem continuous_input : Continuous (fun p : Tape × Tape => input p.1 p.2) := by
  have h := split_continuous.comp (continuous_snd (X := Tape) (Y := Tape))
  exact (join_continuous.comp ((join_continuous.comp
    (continuous_fst.prodMk h.fst)).prodMk h.snd)).prodMk h.snd

theorem continuous_vd (S : Schedule) (d : ℕ) :
    Continuous (fun p : Tape × Tape => vd S d p.1 p.2) :=
  (continuous_stage S d).comp continuous_input

theorem finite_vd (S : Schedule) (d : ℕ) :
    (Set.range (fun p : Tape × Tape => vd S d p.1 p.2)).Finite :=
  (stage_finite S d).subset (Set.range_subset_iff.mpr fun p => ⟨input p.1 p.2, rfl⟩)

theorem continuous_v (S : Schedule) : Continuous (fun p : Tape × Tape => v S p.1 p.2) :=
  (continuous_limit S).comp continuous_input

theorem tendsto_vd (S : Schedule) (x R : Tape) :
    Tendsto (fun d => vd S d x R) atTop (𝓝 (v S x R)) := stage_tendsto _ _

theorem current_mem (S : Schedule) (d : ℕ) (x R : Tape) :
    current S d x R ∈ states S d := state_mem _ _ _

theorem vd_next (S : Schedule) (d : ℕ) (x R : Tape) :
    vd S (d+1) x R = child d (current S d x R) ((S d).pick (draw S d (split R).2)) :=
  stage_next _ _ _

theorem vd_column (S : Schedule) (d : ℕ) (x R : Tape) (k a : ℕ) :
    vd S d x R (Nat.pair k a) = true ↔ k < d ∧ a = mark S k (input x R) :=
  stage_pair _ _ _ _ _

theorem join_agree {r t u : Tape} {m : ℕ} (a : Agree m t u) :
    Agree m (join (r,t)) (join (r,u)) := by
  intro k hk
  simp only [join, a (k / 2) (by omega)]

theorem coded_known (S : Schedule) (d : ℕ) (x r : Tape) :
    Known S d (fun t => join (join (x,r),t)) := by
  intro t u a k hk
  exact join_agree a k (hk.trans_le (pos_ge _ _))

theorem current_reads (S : Schedule) (d : ℕ) (x r : Tape) :
    Reads (pos S d) (fun t => current S d x (join (r,t))) := by
  simp only [current, input_join]
  exact (coded_known S d x r).state_reads

theorem prefix_reads (S : Schedule) {m d : ℕ} (hm : m ≤ d+1) (z r : Tape) :
    Reads (pos S d) (fun t => (PiNat.cylinder z m).indicator (fun _ => (1:ℝ)) (join (r,t))) := by
  intro t u a
  have he : join (r,t) ∈ PiNat.cylinder z m ↔ join (r,u) ∈ PiNat.cylinder z m := by
    rw [PiNat.mem_cylinder_iff, PiNat.mem_cylinder_iff]
    apply forall_congr'
    intro k
    apply forall_congr'
    intro hk
    rw [join_agree (r := r) a k (hk.trans_le (hm.trans (pos_ge S d)))]
  simp only [Set.indicator, he]

/-- The signed form, for any past-measurable weight. -/
theorem conditioned (S : Schedule) (d : ℕ) (x r : Tape)
    {W : Tape → ℝ} (hw : Reads (pos S d) W) (F : Tape → ℝ) :
    (∫ t, W t * (F (vd S (d+1) x (join (r,t))) - F (vd S d x (join (r,t)))) ∂fairHaar) =
    ∫ t, W t * changeAt S d F (current S d x (join (r,t))) ∂fairHaar := by
  simp only [vd, current, input_join]
  exact conditional_change (coded_known S d x r) hw F

theorem conditioned_le (S : Schedule) (d : ℕ) (x r : Tape)
    {W : Tape → ℝ} (hw : Reads (pos S d) W) (h1 : ∀ t, |W t| ≤ 1) (F : Tape → ℝ) :
    |∫ t, W t * (F (vd S (d+1) x (join (r,t))) - F (vd S d x (join (r,t)))) ∂fairHaar| ≤
      ∑ E ∈ states S d, |changeAt S d F E| := by
  simp only [vd, input_join]
  exact conditional_change_le (coded_known S d x r) hw h1 F

end FirstJump.Coding
