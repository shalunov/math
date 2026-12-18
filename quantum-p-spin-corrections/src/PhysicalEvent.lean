module

public import PhysicalTrace
public import PhysicalCap
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
namespace Paper3.PhysicalGlue
open Paper3.Labels Paper3.Cut
variable {n : ℕ}

def rawSlots (q : Profile n) (ω : Paths n) : Slots q → ℝ :=
  fun j => (ω j.1).2.2 j.2

theorem rawSlots_meas (q : Profile n) : Measurable (rawSlots q) := by
  apply measurable_pi_lambda
  intro j
  exact (measurable_pi_apply _).comp ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply j.1))

theorem rawSlots_pack (q : Profile n) (x : Spin n) (w : Slots q → ℝ) :
    rawSlots q (pack x q (nest q w)) = w := by
  funext j
  rcases j with ⟨i,k⟩
  simp [rawSlots,pack,nest,encode,k.isLt]

theorem pack_cell_unique {q r : Profile n} {x y : Spin n} (w : Slots q → ℝ) :
    pack x q (nest q w) ∈ cell y r ↔ x = y ∧ q = r := by
  simp only [cell,Set.mem_univ_pi,strand,Set.mem_setOf_eq,pack,encode]
  constructor
  · intro h
    exact ⟨funext fun i => (h i).2,funext fun i => (h i).1⟩
  · rintro ⟨rfl,rfl⟩ i
    exact ⟨rfl,rfl⟩

def acceptPattern {q : Profile n} (p : ℕ) (L R α η : ℝ) (x : Spin n) (b : Pattern (Slots q)) :
    Set (Slots q → ℝ) :=
  let z := (patternFeasibleEquiv q).symm b
  (extractLeft z.2 ⁻¹' frozenMaskLeft p L α η x z.1.val) ∩
  (extractRight z.2 L ⁻¹' frozenMaskRight p R α η q x z.1.val)

theorem acceptPattern_meas {q : Profile n} (p : ℕ) (L R α η : ℝ) (x : Spin n) (b : Pattern (Slots q)) :
    MeasurableSet (acceptPattern p L R α η x b) := by
  let z := (patternFeasibleEquiv q).symm b
  have ha : Measurable (extractLeft z.2) := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hb : Measurable (extractRight z.2 L) :=
    measurable_pi_lambda _ fun _ => (measurable_pi_apply _).sub_const _
  exact ((frozenBlockMask_meas _ _ _ _ _ _ _).preimage ha).inter
    ((frozenBlockMask_meas _ _ _ _ _ _ _).preimage hb)

def acceptBox {q : Profile n} (p : ℕ) (L R α η : ℝ) (x : Spin n) : Set (Slots q → ℝ) :=
  {w | w ∈ acceptPattern p L R α η x (chosenPattern L w)}

theorem chosenPattern_meas (q : Profile n) (L : ℝ) :
    Measurable (chosenPattern L : (Slots q → ℝ) → Pattern (Slots q)) := by
  apply measurable_pi_lambda
  intro j
  have he : (fun w : Slots q → ℝ => chosenPattern L w j) =
      (fun w : Slots q → ℝ => if w j < L then true else false) := by
    funext w; by_cases h : w j < L <;> simp [chosenPattern,h]
  rw [he]
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply j) measurable_const)
    measurable_const measurable_const

theorem acceptBox_meas {q : Profile n} (p : ℕ) (L R α η : ℝ) (x : Spin n) :
    MeasurableSet (acceptBox (q:=q) p L R α η x) := by
  have he : acceptBox (q:=q) p L R α η x =
      ⋃ b : Pattern (Slots q), (chosenPattern L ⁻¹' {b}) ∩ acceptPattern p L R α η x b := by
    ext w
    simp [acceptBox]
  rw [he]
  exact MeasurableSet.iUnion fun b =>
    ((measurableSet_singleton b).preimage (chosenPattern_meas q L)).inter
      (acceptPattern_meas p L R α η x b)

def frozenTwoEvent (p : ℕ) (L R α η : ℝ) : Set (Paths n) :=
  ⋃ a : Spin n × Profile n, cell a.1 a.2 ∩ rawSlots a.2 ⁻¹' acceptBox p L R α η a.1

theorem frozenTwoEvent_meas (p : ℕ) (L R α η : ℝ) :
    MeasurableSet (frozenTwoEvent (n:=n) p L R α η) :=
  MeasurableSet.iUnion fun a => (cell_meas a.1 a.2).inter ((acceptBox_meas p L R α η a.1).preimage (rawSlots_meas a.2))

theorem pack_mem_frozenTwoEvent (q : Profile n) (x : Spin n) (w : Slots q → ℝ) (p : ℕ) (L R α η : ℝ) :
    pack x q (nest q w) ∈ frozenTwoEvent p L R α η ↔ w ∈ acceptBox p L R α η x := by
  unfold frozenTwoEvent
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨y,r⟩,ha,hb⟩
    obtain ⟨rfl,rfl⟩ := (pack_cell_unique (q:=q) (r:=r) (x:=x) (y:=y) w).mp ha
    simpa [rawSlots_pack] using hb
  · intro hw
    exact ⟨(x,q),(pack_cell_unique w).mpr ⟨rfl,rfl⟩,by simpa [rawSlots_pack] using hw⟩

/-- The physical event on the original packed loop equals precisely the canonical two-block
    test integrand, not merely a comparison on an auxiliary model. -/
theorem original_event_reward_eq (q : Profile n) (x : Spin n) (w : Slots q → ℝ)
    (p : ℕ) (L R α η : ℝ) (V : Spin n → ℝ) :
    loopMaskedReward (L+R) V (frozenTwoEvent p L R α η) (pack x q (nest q w)) =
    selectedProfileReward q L R V x (frozenMaskLeft p L α η x) (frozenMaskRight p R α η q x) w := by
  let z := (patternFeasibleEquiv q).symm (chosenPattern L w)
  let A := frozenMaskLeft p L α η x z.1.val
  let B := frozenMaskRight p R α η q x z.1.val
  have he : pack x q (nest q w) ∈ frozenTwoEvent p L R α η ↔
      extractLeft z.2 w ∈ A ∧ extractRight z.2 L w ∈ B :=
    (pack_mem_frozenTwoEvent q x w p L R α η).trans Iff.rfl
  by_cases ha : extractLeft z.2 w ∈ A <;> by_cases hb : extractRight z.2 L w ∈ B
  all_goals
    unfold loopMaskedReward selectedProfileReward profilePatternReward
    simp only [he,ha,hb,and_self,and_false,false_and,Set.indicator_of_mem,Set.indicator_of_notMem]
    simp [z,A,B,he,ha,hb]

#print axioms frozenTwoEvent_meas
#print axioms original_event_reward_eq
end Paper3.PhysicalGlue

