import IUChoiceTrees
import Mathlib.SetTheory.Ordinal.Rank

/-! Analytic comparison of well-founded relations. For fixed well-founded
source, the canonical simulation depends Borelly on the target, which
can itself be ill-founded. -/
namespace IUA11.Choice
open Set MeasureTheory GH
noncomputable section
variable {R S M : Reln} {i j : Node}

/-- A simulation from R to S with total domain. -/
def Compare (R S M : Reln) : Prop :=
  (∀ i, ∃ j, M i j) ∧ ∀ i j, M i j → ∀ i', R i' i → ∃ j', S j' j ∧ M i' j'

def Sim (R S : Reln) (i j : Node) : Prop :=
  ∀ h : Acc S j, ∃ g : Acc R i, g.rank ≤ h.rank

theorem sim_iff : Sim R S i j ↔ ∀ i', R i' i → ∃ j', S j' j ∧ Sim R S i' j' := by
  constructor
  · intro h i' hi'
    by_cases hs : Acc S j
    · obtain ⟨hr,le⟩ := h hs
      have hlt := (hr.rank_lt_of_rel hi').trans_le le
      rw [Acc.rank_eq hs, Ordinal.lt_iSup_iff] at hlt
      obtain ⟨⟨j',hj'⟩,hlt⟩ := hlt
      exact ⟨j',hj',fun _ => ⟨hr.inv hi',Order.lt_succ_iff.mp hlt⟩⟩
    have hn : ∃ y, S y j ∧ ¬Acc S y := by
      by_contra! q
      exact hs (.intro _ q)
    obtain ⟨j',hj',he⟩ := hn
    exact ⟨j',hj',fun a => False.elim (he a)⟩
  · intro h hs
    have child {k} (hk : R k i) : ∃ g : Acc R k, g.rank < hs.rank := by
      obtain ⟨j',hj',p⟩ := h k hk
      obtain ⟨g,le⟩ := p (hs.inv hj')
      exact ⟨g,le.trans_lt (hs.rank_lt_of_rel hj')⟩
    refine ⟨.intro i (fun _ a => (child a).choose), ?_⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun k => Order.succ_le_iff.mpr (child k.2).choose_spec

theorem Compare.sub (h : Compare R S M) (hm : M i j) : Sim R S i j := by
  intro hs
  revert hm
  induction hs generalizing i with
  | intro j _ ih =>
    intro hm
    suffices h : Sim R S i j from h _
    apply sim_iff.mpr
    intro i' hi'
    obtain ⟨j',hj',hm'⟩ := h.2 i j hm i' hi'
    exact ⟨j',hj',fun _ => ih j' hj' hm'⟩

theorem Compare.wf (h : Compare R S M) (hs : WellFounded S) : WellFounded R := by
  refine ⟨fun i => ?_⟩
  obtain ⟨j,hj⟩ := h.1 i
  exact (h.sub hj (hs.apply j)).choose

def height (h : WellFounded R) := ⨆ i, Order.succ (h.apply i).rank

theorem Compare.height_le (h : Compare R S M) (hr : WellFounded R) (hs : WellFounded S) :
    height hr ≤ height hs := by
  apply Ordinal.iSup_le
  intro i
  obtain ⟨j,hj⟩ := h.1 i
  obtain ⟨_,le⟩ := h.sub hj (hs.apply j)
  exact (Order.succ_le_succ le).trans (Ordinal.le_iSup _ j)

theorem compare_canonical (hr : WellFounded R)
    (hle : ∀ hs : WellFounded S, height hr ≤ height hs) : Compare R S (Sim R S) := by
  refine ⟨?_, fun _ _ h => sim_iff.mp h⟩
  intro i
  by_cases hs : WellFounded S
  · have lt : (hr.apply i).rank < height hs :=
      (Order.lt_succ _).trans_le ((Ordinal.le_iSup (fun i => Order.succ (hr.apply i).rank) i).trans
        (hle hs))
    rw [height,Ordinal.lt_iSup_iff] at lt
    obtain ⟨j,hj⟩ := lt
    exact ⟨j,fun _ => ⟨hr.apply i, Order.lt_succ_iff.mp hj⟩⟩
  have hn : ∃ j, ¬ Acc S j := by
    by_contra! q
    exact hs ⟨q⟩
  obtain ⟨j,hj⟩ := hn
  exact ⟨j,fun k => False.elim (hj k)⟩

theorem least_wf {Z : Type} {T : Z → Reln} (h : ∃ x, WellFounded (T x)) :
    ∃ x, ∃ hx : WellFounded (T x), ∀ y, ∀ hy : WellFounded (T y), height hx ≤ height hy := by
  let H : Set Ordinal := {o | ∃ y, ∃ p : WellFounded (T y), o = height p}
  have hn : H.Nonempty := by
    obtain ⟨x,hx⟩ := h
    exact ⟨height hx,x,hx,rfl⟩
  have hw : WellFounded ((· < ·) : Ordinal → Ordinal → Prop) := wellFounded_lt
  obtain ⟨x,hx,he⟩ := hw.min_mem H hn
  refine ⟨x,hx,fun y hy => ?_⟩
  rw [← he]
  exact le_of_not_gt (hw.not_lt_min H (show height hy ∈ H from ⟨y,hy,rfl⟩))

variable {Z : Type} [MeasurableSpace Z]

theorem compare_meas {r s m : Z → Reln}
    (hr : ∀ i j, MeasurableSet {z | r z i j}) (hs : ∀ i j, MeasurableSet {z | s z i j})
    (hm : ∀ i j, MeasurableSet {z | m z i j}) :
    MeasurableSet {z | Compare (r z) (s z) (m z)} := by
  unfold Compare
  simp only [imp_iff_not_or,ofPred_and,ofPred_forall,ofPred_exists,ofPred_or,← compl_ofPred]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iUnion (hm i)).inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => (hm i j).compl.union ?_
  refine MeasurableSet.iInter fun i' => (hr i' i).compl.union ?_
  exact MeasurableSet.iUnion fun j' => (hs j' j).inter (hm i' j')

theorem measurable_sim {s : Z → Reln} (hr : WellFounded R)
    (hs : ∀ i j, MeasurableSet {z | s z i j}) :
    Measurable (fun z => Sim R (s z)) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => measurableSet_setOfPred.mp ?_
  change MeasurableSet {z | Sim R (s z) i j}
  induction i using hr.induction generalizing j with
  | h i ih =>
    simp only [sim_iff (i := i) (j := j),ofPred_forall]
    refine MeasurableSet.iInter fun i' => ?_
    by_cases h : R i' i
    · simp only [h,ofPred_exists,ofPred_and]
      exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun j' => (hs j' j).inter (ih _ h j')
    · simp [h]

end
end IUA11.Choice
