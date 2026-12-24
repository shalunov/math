import Mathlib.Order.WellFounded
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace InvariantsUniversality.Chapter4.Interval.ErasureReflection
open Set Function MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

abbrev RelCode := ℕ→ℕ→Bool
abbrev TreeCode := List ℕ→Bool
abbrev DigitCode := List ℕ→ℕ

def decode (w : RelCode) (m n : ℕ) : Prop := w m n=true

def tape (x : ℕ→ℕ) : ℕ→List ℕ
  | 0 => []
  | n+1 => x n :: tape x n

@[simp] theorem tape_length (x : ℕ→ℕ) (n : ℕ) : (tape x n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tape,List.length_cons,ih]

def simPath (d : DigitCode) : List ℕ→List ℕ
  | [] => []
  | i::s => d (i::s) :: simPath d s

def HasBranch (T : TreeCode) : Prop := ∃ x : ℕ→ℕ, ∀ n,T (tape x n)=true

/-- Simulations use literal descending words built by prepending one
natural. Images use one target extension per source extension. -/
def Simulates (w : RelCode) (T : TreeCode) : Prop :=
  ∃ d : DigitCode,∀ s : List ℕ,List.IsChain (decode w) s→T (simPath d s)=true

theorem simPath_of_branch (x : ℕ→ℕ) (s : List ℕ) :
    simPath (fun t=>x (t.length-1)) s=tape x s.length := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [simPath,tape,ih]

theorem hasBranch_simulates (w : RelCode) (T : TreeCode) (h : HasBranch T) :
    Simulates w T := by
  obtain ⟨x,hx⟩ := h
  exact ⟨fun s=>x (s.length-1),fun s _=>by rw [simPath_of_branch]; exact hx _⟩

theorem tape_chain (w : RelCode) (x : ℕ→ℕ) (h : ∀ n,decode w (x (n+1)) (x n)) (n : ℕ) :
    List.IsChain (decode w) (tape x n) := by
  induction n with
  | zero => exact List.IsChain.nil
  | succ n ih =>
    cases n with
    | zero => exact List.IsChain.singleton _
    | succ n => exact List.IsChain.cons_cons (h n) ih

theorem simPath_tape (d : DigitCode) (x : ℕ→ℕ) (n : ℕ) :
    simPath d (tape x n)=tape (fun i=>d (tape x (i+1))) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tape,simPath,ih]

theorem simulates_nonWF_iff (w : RelCode) (hW : ¬WellFounded (decode w)) (T : TreeCode) :
    Simulates w T↔HasBranch T := by
  refine ⟨?_,hasBranch_simulates w T⟩
  rintro ⟨d,hd⟩
  have h : Nonempty { x : ℕ→ℕ // ∀ n,decode w (x (n+1)) (x n) } := by
    rw [wellFounded_iff_isEmpty_descending_chain] at hW
    by_contra H
    exact hW (not_nonempty_iff.mp H)
  obtain ⟨⟨x,hx⟩⟩ := h
  refine ⟨fun n=>d (tape x (n+1)),fun n=>?_⟩
  rw [←simPath_tape]
  exact hd _ (tape_chain w x hx n)

def canSimulateFrom (w : RelCode) (h : WellFounded (decode w))
    (T : TreeCode) (n : ℕ) (t : List ℕ) : Prop :=
  h.fix (C:=fun _=>List ℕ→Prop) (fun n rec t=>T t=true ∧ ∀ m (hm : decode w m n),∃ k,rec m hm (k::t)) n t

theorem canSimulateFrom_eq (w : RelCode) (h : WellFounded (decode w))
    (T : TreeCode) (n : ℕ) (t : List ℕ) :
    canSimulateFrom w h T n t ↔
      T t=true ∧ ∀ m,decode w m n→∃ k,canSimulateFrom w h T m (k::t) := by
  unfold canSimulateFrom
  rw [WellFounded.fix_eq]

private def step (w : RelCode) (h : WellFounded (decode w)) (T : TreeCode)
    (n : ℕ) (t : List ℕ) : ℕ :=
  if he : ∃ k,canSimulateFrom w h T n (k::t) then he.choose else 0

private theorem step_good (w : RelCode) (h : WellFounded (decode w)) (T : TreeCode)
    (n : ℕ) (t : List ℕ) (he : ∃ k,canSimulateFrom w h T n (k::t)) :
    canSimulateFrom w h T n (step w h T n t ::t) := by
  rw [step,dite_eq_left he]
  exact he.choose_spec

private def selectedPath (w : RelCode) (h : WellFounded (decode w)) (T : TreeCode) :
    List ℕ→List ℕ
  | [] => []
  | n::s => let t := selectedPath w h T s; step w h T n t :: t

private theorem selectedPath_head (w : RelCode) (h : WellFounded (decode w)) (T : TreeCode)
    (s : List ℕ) :
    simPath (fun t=>(selectedPath w h T t).headD 0) s=selectedPath w h T s := by
  induction s with
  | nil => rfl
  | cons n s ih => simp only [simPath,selectedPath,List.headD_cons,ih]

/-- Contrast with the non-well-founded case: for a single fixed
well-founded source comparison, the existential simulation is a
recursion using only countable Boolean operations. -/
theorem simulates_WF_iff (w : RelCode) (h : WellFounded (decode w)) (T : TreeCode) :
    Simulates w T ↔ T []=true ∧ ∀ n,∃ k,canSimulateFrom w h T n [k] := by
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨hd [] List.IsChain.nil,?_⟩
    have H (n : ℕ) : ∀ s : List ℕ,List.IsChain (decode w) (n::s) →
        canSimulateFrom w h T n (simPath d (n::s)) := by
      induction n using h.induction with
      | h n ih =>
        intro s hs
        apply (canSimulateFrom_eq w h T n _).2
        refine ⟨hd _ hs,?_⟩
        intro m hm
        exact ⟨d (m::n::s),ih m hm _ (List.IsChain.cons_cons hm hs)⟩
    intro n
    exact ⟨d [n],H n [] (List.IsChain.singleton _)⟩
  · rintro ⟨hT,hRoot⟩
    refine ⟨fun t=>(selectedPath w h T t).headD 0,?_⟩
    have H (s : List ℕ) : ∀ n,List.IsChain (decode w) (n::s) →
        canSimulateFrom w h T n (selectedPath w h T (n::s)) := by
      induction s with
      | nil =>
        intro n _
        exact step_good w h T n [] (hRoot n)
      | cons m s ih =>
        intro n hh
        obtain ⟨hm,hs⟩ := List.isChain_cons_cons.mp hh
        have e := ((canSimulateFrom_eq w h T m _).mp (ih m hs)).2 n hm
        exact step_good w h T n _ e
    intro s hs
    rw [selectedPath_head]
    cases s with
    | nil => exact hT
    | cons n s => exact ((canSimulateFrom_eq w h T n _).1 (H s n hs)).1

theorem canSimulateFrom_measurable (w : RelCode) (h : WellFounded (decode w)) (n : ℕ) :
    ∀ t : List ℕ,MeasurableSet {T : TreeCode | canSimulateFrom w h T n t} := by
  induction n using h.induction with
  | h n ih =>
    intro t
    have e : {T : TreeCode | canSimulateFrom w h T n t} =
        {T : TreeCode | T t=true} ∩ ⋂ m : ℕ,⋃ k : ℕ,
          {T : TreeCode | decode w m n→canSimulateFrom w h T m (k::t)} := by
      ext T
      simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_iUnion]
      rw [canSimulateFrom_eq]
      exact and_congr_right fun _=>forall_congr' fun m=>by
        by_cases hm : decode w m n <;> simp [hm]
    rw [e]
    refine ((measurableSet_singleton true).preimage (measurable_pi_apply t)).inter ?_
    apply MeasurableSet.iInter
    intro m
    apply MeasurableSet.iUnion
    intro k
    by_cases hm : decode w m n
    · simpa only [hm,true_implies] using ih m hm (k::t)
    · simp [hm]

theorem simulates_WF_measurable (w : RelCode) (h : WellFounded (decode w)) :
    MeasurableSet {T : TreeCode | Simulates w T} := by
  have e : {T : TreeCode | Simulates w T} =
      {T : TreeCode | T []=true} ∩ ⋂ n : ℕ,⋃ k : ℕ,
        {T : TreeCode | canSimulateFrom w h T n [k]} := by
    ext T
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_iUnion,simulates_WF_iff w h]
  rw [e]
  exact ((measurableSet_singleton true).preimage (measurable_pi_apply [])).inter
    (MeasurableSet.iInter fun n=> MeasurableSet.iUnion fun k=>canSimulateFrom_measurable w h n [k])

end
end InvariantsUniversality.Chapter4.Interval.ErasureReflection

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureReflection.simulates_nonWF_iff
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureReflection.simulates_WF_measurable
