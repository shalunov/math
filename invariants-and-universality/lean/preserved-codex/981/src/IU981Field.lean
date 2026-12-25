import IU981Analytic
import IU981Tail
import IU981Fusion
import IUPrintedCompactChoice9697Fused

/-! Theorem 9.8.1, printed pp. 150–151.
The parameter a sections the tree, s is the row sequence and y is the label.
At a fixed prefix the permitted continuations form a compact product of
finite alphabets. We use the public finite-box reader to express this test. -/

namespace InvariantsUniversality.DoubleLarge
open Set Function MeasureTheory
open CompactIncompatibility.TreeLower CompactRandomChoice
open scoped Classical
noncomputable section

def height (s : B) : B := fun n => (row s n).sup id

theorem height_continuous : Continuous height := by
  apply continuous_pi
  intro n
  exact (continuous_of_discreteTopology (f := fun k => (alphabet n k).val.sup id)).comp
    (continuous_apply n)

def BoundedBy (s z : B) := ∃ m : ℕ, ∀ n ≥ m, z n ≤ height s n

theorem caught_bounded {s z : B} (h : Catches s z) : BoundedBy s z := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m, fun n hn => Finset.le_sup (f := id) (hm n hn)⟩

theorem caught_tail {s t : B} (h : Tail s t) (y : B) (hy : Catches s y) : Catches t y := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨k,hk⟩ := hy
  refine ⟨max m k,fun n hn => ?_⟩
  rw [row, ← hm n (le_trans (le_max_left _ _) hn)]
  exact hk n (le_trans (le_max_right _ _) hn)

theorem bounded_tail {s t : B} (h : Tail s t) (z : B) (hz : BoundedBy s z) : BoundedBy t z := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨k,hk⟩ := hz
  refine ⟨max m k,fun n hn => ?_⟩
  simp only [height, row, ← hm n (le_trans (le_max_left _ _) hn)]
  exact hk n (le_trans (le_max_right _ _) hn)

abbrev Family := B × B → TreeCode

def obstruction (T : Family) (a s y : B) : Prop :=
  ∃ z, OnBranch (T (a,y)) z ∧ BoundedBy s z

def relation (T : Family) : Set (B × B × B) :=
  {p | ¬ Catches p.2.1 p.2.2 ∨ ¬ obstruction T p.1 p.2.1 p.2.2}

theorem relation_inv (T : Family) (a s t y : B) (h : Tail s t) :
    (a,s,y) ∈ relation T ↔ (a,t,y) ∈ relation T := by
  have back : Tail t s := eventual.symm h
  have hc : Catches s y ↔ Catches t y := ⟨caught_tail h y,caught_tail back y⟩
  have ho : obstruction T a s y ↔ obstruction T a t y := by
    constructor
    · rintro ⟨z,hz,hb⟩
      exact ⟨z,hz,bounded_tail h z hb⟩
    · rintro ⟨z,hz,hb⟩
      exact ⟨z,hz,bounded_tail back z hb⟩
  exact or_congr hc.not ho.not

def continuation {m : ℕ} (u : Fin m → ℕ) (s : B) (v : CapChoices) : B :=
  fun n => if h : n < m then u ⟨n,h⟩ else capRead (height s,v) n

theorem continuation_continuous {m : ℕ} (u : Fin m → ℕ) :
    Continuous (fun p : B × CapChoices => continuation u p.1 p.2) := by
  apply continuous_pi
  intro n
  by_cases h : n < m
  · simp only [continuation,dite_eq_left h]
    exact continuous_const
  · simp only [continuation,dite_eq_right h]
    exact (continuous_apply n).comp (capRead_continuous.comp
      ((height_continuous.comp continuous_fst).prodMk continuous_snd))

theorem bounded_iff (s z : B) :
    BoundedBy s z ↔ ∃ (m : ℕ) (u : Fin m → ℕ) (v : CapChoices), continuation u s v = z := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,fun i => z i,fun n j => decide (j < z n),?_⟩
    funext n
    unfold continuation
    split
    · rfl
    · rename_i hn
      exact capBitSum_exact _ _ (h n (le_of_not_gt hn))
  · rintro ⟨m,u,v,rfl⟩
    refine ⟨m,fun n hn => ?_⟩
    rw [continuation,dite_eq_right (not_lt.mpr hn)]
    exact capBitSum_le _ _

set_option maxHeartbeats 800000 in
theorem obstruction_closed (T : Family) (hT : Continuous T) {m : ℕ} (u : Fin m → ℕ) :
    IsClosed {p : B × B × B | ∃ v, OnBranch (T (p.1,p.2.2)) (continuation u p.2.1 v)} := by
  let F (q : (B × B × B) × CapChoices) :=
    (T (q.1.1,q.1.2.2),continuation u q.1.2.1 q.2)
  have hf : Continuous F :=
    (hT.comp (continuous_fst.fst.prodMk continuous_fst.snd.snd)).prodMk
      ((continuation_continuous u).comp (continuous_fst.snd.fst.prodMk continuous_snd))
  have hc := isClosedMap_fst_of_compactSpace _ (branch_joint_closed.preimage hf)
  convert hc using 1
  ext p
  simp [F,branches]

theorem not_obstruction_gdelta (T : Family) (hT : Continuous T) :
    IsGδ {p : B × B × B | ¬ obstruction T p.1 p.2.1 p.2.2} := by
  let C (m : ℕ) (u : Fin m → ℕ) :=
    {p : B × B × B | ∃ v, OnBranch (T (p.1,p.2.2)) (continuation u p.2.1 v)}
  have e : {p : B × B × B | ¬ obstruction T p.1 p.2.1 p.2.2} =
      ⋂ m, ⋂ u, (C m u)ᶜ := by
    ext p
    simp only [mem_ofPred_eq,mem_iInter,mem_compl_iff,C]
    constructor
    · rintro h m u ⟨v,hv⟩
      exact h ⟨_,hv,(bounded_iff _ _).mpr ⟨m,u,v,rfl⟩⟩
    · rintro h ⟨z,hz,hb⟩
      obtain ⟨m,u,v,rfl⟩ := (bounded_iff _ _).mp hb
      exact h m u ⟨v,hz⟩
  rw [e]
  exact IsGδ.iInter fun m => IsGδ.iInter_of_isOpen fun u => (obstruction_closed T hT u).isOpen_compl

theorem not_caught_gdelta : IsGδ {p : B × B × B | ¬ Catches p.2.1 p.2.2} := by
  let U (n : ℕ) := {p : B × B × B | p.2.2 n ∉ row p.2.1 n}
  have ho (n : ℕ) : IsOpen (U n) := by
    have hc : Continuous (fun p : B × B × B => (p.2.1 n,p.2.2 n)) :=
      ((continuous_apply n).comp continuous_snd.fst).prodMk
        ((continuous_apply n).comp continuous_snd.snd)
    exact (isOpen_discrete {q : ℕ × ℕ | q.2 ∉ (alphabet n q.1).val}).preimage hc
  rw [show {p : B × B × B | ¬ Catches p.2.1 p.2.2} = ⋂ m, ⋃ n ≥ m, U n by
    ext p; simp [Catches,U]]
  exact IsGδ.iInter_of_isOpen fun m => isOpen_iUnion fun n => isOpen_iUnion fun _ => ho n

theorem relation_gdelta (T : Family) (hT : Continuous T) : IsGδ (relation T) :=
  not_caught_gdelta.union (not_obstruction_gdelta T hT)

theorem choice_iff_empty (T : Family) (a : B) :
    HasInvariantStrictChoice eventual {q : B × B | (a,q) ∈ relation T} ↔
      ∃ y, NoBranch (T (a,y)) := by
  constructor
  · rintro ⟨f,hf,hi,hs⟩
    obtain ⟨y,hy⟩ := capture f hf hi
    refine ⟨y,?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨s,he,hys,hzs⟩ := hy z
    have h : (a,s,f s) ∈ relation T := hs s
    rw [he] at h
    exact (Or.resolve_left h (not_not.mpr hys)) ⟨z,hz,caught_bounded hzs⟩
  · rintro ⟨y,hy⟩
    exact ⟨fun _ => y,measurable_const,fun _ _ _ => rfl,
      fun _ => Or.inr (fun ⟨z,hz,_⟩ => hy ⟨z,hz⟩)⟩

open OracleArithmetic CompactEnvelope in
theorem tree_family {S : Set B} (hS : SigmaTwo S) :
    ∃ T : Family, Continuous T ∧ (∀ p, PrefixClosed (T p)) ∧
      ∀ a : B, a ∈ S ↔ ∃ y, NoBranch (T (a,y)) := by
  obtain ⟨C,hC,rfl⟩ := hS
  let A := (fun w : B => (evenTape w, oddTape w)) ⁻¹' C
  have hA : AnalyticSet Aᶜ := hC.preimage (evenTape_continuous.prodMk oddTape_continuous)
  obtain ⟨t,ht,he⟩ := noBranch_continuous_reduction hA
  refine ⟨fun p => (t (interleave p.1 p.2)).val,
    (continuous_subtype_val.comp ht).comp interleave_continuous, fun p => (t _).property, ?_⟩
  intro a
  simp only [← he, A, mem_preimage, evenTape_interleave, oddTape_interleave]
  simp

#print axioms relation_gdelta
#print axioms choice_iff_empty
#print axioms tree_family
end
end InvariantsUniversality.DoubleLarge
