import IU1853RejectionStep
import IU1853StrongOpen

open Set Function TopologicalSpace

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

attribute [local instance] approximationTopology

/-- A homogeneous refinement must preserve the given stem exactly. -/
def TreeRamsey (O : Set Tree) : Prop :=
  ∀ (n : ℕ) (T : Tree), ∃ W, Refines n W T ∧
    (∀ V, Refines n V W → V ∈ O) ∨
    Refines n W T ∧ (∀ V, Refines n V W → V ∉ O)

theorem depth_exists {V W : Tree} (h : Subtree V W) (m : ℕ) :
    ∃ d, AtDepth m d V W := by
  obtain ⟨R,he⟩ := factor_subtree h
  exact ⟨depth R m,h,R,he,rfl⟩

/-- Lemmas 4.35–4.36. In the second fusion, rejection propagates
along every longer initial segment of every refinement. -/
theorem open_rejected_stem {O : Set Tree} (ho : IsOpen O)
    {n : ℕ} {W : Tree} (hno : ¬ Accept O n (approx n W) W)
    (hdec : ∀ (m d : ℕ) (S : Tree), n ≤ d → AtDepth m d S W →
      StepDecision O m (approx m S) W) (V : Tree) (hv : Refines n V W) :
    V ∉ O := by
  have hneg (m : ℕ) (hm : n ≤ m) : ¬ Accept O m (approx m V) W := by
    induction m, hm using Nat.le_induction with
    | base => rwa [hv.2.approx_eq]
    | succ m hm ih =>
      obtain ⟨d,hd⟩ := depth_exists hv.1 m
      have h := hdec m d V (hm.trans (approx_at_depth hd).1) hd
      have hr := (h.resolve_left ih) V hv.1 rfl
      exact fun ha => hr V hv.1 rfl (accept_persistent O ha hv.1)
  intro hvO
  obtain ⟨k,hk⟩ := isOpen_approximation_iff.1 ho V hvO
  exact hneg (max n k) (le_max_left _ _) (fun X _ he =>
    hk X ((approx_eq_iff.1 he).mono (le_max_right _ _)))

/-- A counterexample to open homogeneity on a particular stem
produces a bad next-level coloring on an actual infinite tree. -/
theorem front_failure_of_open {O : Set Tree} (ho : IsOpen O) (hbad : ¬ TreeRamsey O) :
    FrontFailure := by
  unfold TreeRamsey at hbad
  push Not at hbad
  obtain ⟨n,T,h⟩ := hbad
  apply front_failure_of_unattainable (O := O) (n := n)
  intro hatt
  obtain ⟨W,hw,hdec⟩ := stem_fusion (P := StepDecision O) (n := n) (step_persistent O) hatt T
  by_cases ha : Accept O n (approx n W) W
  · obtain ⟨V,hv,hnot⟩ := (h W).1 hw
    exact hnot (ha V hv.1 hv.2.approx_eq)
  · obtain ⟨V,hv,hin⟩ := (h W).2 hw
    exact open_rejected_stem ho ha hdec V hv hin

theorem matrix_failure_of_open {O : Set Tree} (ho : IsOpen O) (hbad : ¬ TreeRamsey O) :
    MatrixFailure :=
  matrix_failure_of_front_failure (front_failure_of_open ho hbad)

#print axioms open_rejected_stem
#print axioms front_failure_of_open
#print axioms matrix_failure_of_open

end InvariantsUniversality.Return.CountableSeparation.Milliken
