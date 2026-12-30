import FirstJump.Estimates.Interleaved
import FirstJump.Coding.Tapes

/-! Interface to the exact stopped schedule and L² majorants. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace FirstJump.Estimates

open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.MissingMass (join_continuous join_split)

def rep (H : Coding.Field) (n : ℕ) : Field := fun a p => H n a p

def codingLists (s : Coding.Schedule) (d : ℕ) : Lists where
  State := Coding.State
  states := Coding.states s d
  parent e := e.1
  size _ := Fintype.card (Coding.Word (s d).width)
  child e i := Coding.child d e ((s d).pick ((Fintype.equivFin _).symm i))

theorem coding_change (s : Coding.Schedule) (d : ℕ) (e : Coding.State) (F : Tape → ℝ) :
    (codingLists s d).change e F = Coding.changeAt s d F e := by
  let A (w : Coding.Word (s d).width) := F (Coding.child d e ((s d).pick w))
  rw [Coding.changeAt, Coding.avg_sub_const A]
  change ((∑ i, A ((Fintype.equivFin _).symm i)) /
    (Fintype.card (Coding.Word (s d).width) : ℝ)) - F e.1 = Coding.avg A - F e.1
  rw [Equiv.sum_comp, Coding.card_word, Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul]
  rfl

def level (s : Coding.Schedule) (d : ℕ) : Family :=
  fun x R => Coding.vd s d x (MissingMass.join R)

def point (s : Coding.Schedule) : Family :=
  fun x R => Coding.v s x (MissingMass.join R)

theorem coding_history (s : Coding.Schedule) (d : ℕ) (P : Set Pair)
    (hp : IsClopen P) (hd : Settled P d) :
    (codingLists s d).History P (level s d) (level s (d+1)) := by
  intro x r
  let W (t : Tape) := P.indicator (fun _ => (1:ℝ)) (r,t)
  let E (t : Tape) := Coding.current s d x (MissingMass.join (r,t))
  let C (e : Coding.State) : Set Tape := {t | (r,t) ∈ P ∧ E t = e}
  have read : Coding.Reads (Coding.pos s d) W := by
    intro t u ht
    have a := hd r t u (funext fun i => ht i.val
      (i.isLt.trans_le ((Nat.le_succ _).trans (Coding.pos_ge s d))))
    simp [W,indicator,a]
  have mE : Measurable E := (Coding.current_reads s d x r).continuous.measurable
  have mC (e) : MeasurableSet (C e) :=
    (hp.isClosed.measurableSet.preimage (measurable_const.prodMk measurable_id)).inter
      (measurableSet_eq_fun mE measurable_const)
  refine ⟨fun e => μ.real (C e),fun _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩,?_⟩
  intro F
  let J (e : Coding.State) := (C e).indicator (fun _ => Coding.changeAt s d F e)
  have hleft : (fun t => P.indicator
      (fun R => F (level s (d+1) x R) - F (level s d x R)) (r,t)) =
      fun t => W t * (F (Coding.vd s (d+1) x (MissingMass.join (r,t))) -
        F (Coding.vd s d x (MissingMass.join (r,t)))) := by
    funext t
    by_cases h : (r,t) ∈ P <;> simp [W,level,h]
  have hright : (fun t => W t * Coding.changeAt s d F (E t)) =
      fun t => ∑ e ∈ Coding.states s d, J e t := by
    funext t
    rw [Finset.sum_eq_single_of_mem (E t) (Coding.current_mem s d x (MissingMass.join (r,t)))]
    · by_cases h : (r,t) ∈ P <;> simp [W,J,C,h]
    · intro e _ he
      simp [J,C,Ne.symm he]
  rw [hleft, Coding.conditioned s d x r read F]
  change (∫ t, W t * Coding.changeAt s d F (E t) ∂μ) =
    ∑ e ∈ Coding.states s d, μ.real (C e) * (codingLists s d).change e F
  rw [hright,integral_finsetSum _ (fun e _ => (integrable_const _).indicator (mC e))]
  apply Finset.sum_congr rfl
  intro e _
  rw [coding_change]
  exact integral_indicator_const _ (mC _)

theorem join_input : Continuous (fun p : Tape × Pair => (p.1, MissingMass.join p.2)) :=
  continuous_fst.prodMk (join_continuous.comp continuous_snd)

theorem level_stage (s : Coding.Schedule) (d : ℕ) :
    Stage (level s d) (Coding.layer s d).parents := by
  constructor
  · change Continuous (fun p : Tape × Pair => Coding.vd s d p.1 (MissingMass.join p.2))
    exact (Coding.continuous_vd s d).comp join_input
  · intro x R
    exact Coding.stage_mem s d (Coding.input x (MissingMass.join R))

theorem point_cont (s : Coding.Schedule) : Continuous (Function.uncurry (point s)) := by
  change Continuous (fun p : Tape × Pair => Coding.v s p.1 (MissingMass.join p.2))
  exact (Coding.continuous_v s).comp join_input

def coded (s : Coding.Schedule) : Schedule where
  v := level s
  vertices d := (Coding.layer s d).parents
  stage := level_stage s
  actual := point s
  cont := point_cont s
  limit x R := Coding.tendsto_vd s x (MissingMass.join R)
  lists := codingLists s
  history := coding_history s

theorem coding_rows {H : Coding.Field} {s : Coding.Schedule}
    (h : Coding.Bounds H) (good : Coding.Good H s) : Rows (coded s) (rep H) := by
  constructor
  · intro n hn
    refine ⟨fun a => (Lp.memLp (H n a)).integrable (by norm_num),?_⟩
    intro d
    change (∑ e ∈ Coding.states s d, ∫ y,
      |(codingLists s d).change e (fun a => H n a y)| ∂ν) ≤ half d
    simp_rw [coding_change]
    exact good.changeAt_le d n hn
  · intro n hn a
    exact (h.unit n hn a).mono fun _ e => e.1
  · intro n hn a
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (h.small n hn a)
    exact (h.unit n hn a).mono fun _ e => abs_of_nonneg e.1

end FirstJump.Estimates
