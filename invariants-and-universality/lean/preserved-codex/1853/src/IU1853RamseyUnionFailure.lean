import IU1853SimultaneousUnion

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken

/-- In the rejection branch of the fusion for a countable union, each
longer stem rules out acceptance even in further refinements. -/
theorem reject_longer {O : Set Tree} {n : ℕ} {W : Tree}
    (hno : ¬ Accept O n (approx n W) W)
    (hdec : ∀ (m d : ℕ) (S : Tree), n ≤ d → AtDepth m d S W →
      StepDecision O m (approx m S) W) (V : Tree) (hv : Refines n V W)
    (m : ℕ) (hm : n < m) : Reject O m (approx m V) W := by
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨d,hd⟩ := depth_exists hv.1 n
    have h := hdec n d V (approx_at_depth hd).1 hd
    have hne : ¬ Accept O n (approx n V) W := by rwa [hv.2.approx_eq]
    exact (h.resolve_left hne) V hv.1 rfl
  | succ m hm ih =>
    obtain ⟨d,hd⟩ := depth_exists hv.1 m
    have h := hdec m d V ((Nat.le_of_lt hm).trans (approx_at_depth hd).1) hd
    have hne : ¬ Accept O m (approx m V) W := fun ha => ih V hv.1 rfl
      (accept_persistent O ha hv.1)
    exact (h.resolve_left hne) V hv.1 rfl

/-- Countable union, Todorcevic Lemma 4.37. The only possible
obstruction to the rejection fusion is a failed one-step partition.
The second fusion uses the actual Ramsey property of each summand. -/
theorem front_failure_of_union {X : ℕ → Set Tree}
    (hx : ∀ i, TreeRamsey (X i)) (hbad : ¬ TreeRamsey (⋃ i,X i)) : FrontFailure := by
  let O := ⋃ i,X i
  unfold TreeRamsey at hbad
  push Not at hbad
  obtain ⟨n,T,h⟩ := hbad
  apply front_failure_of_unattainable (O := O) (n := n)
  intro hatt
  obtain ⟨W,hw,hdec⟩ := stem_fusion (P := StepDecision O) (n := n) (step_persistent O) hatt T
  have hno : ¬ Accept O n (approx n W) W := by
    intro ha
    obtain ⟨V,hv,hnot⟩ := (h W).1 hw
    exact hnot (ha V hv.1 hv.2.approx_eq)
  obtain ⟨Y,hy,hdecY⟩ := union_decisions X hx n W
  obtain ⟨V,hv,hmem⟩ := (h Y).2 (hy.trans hw)
  obtain ⟨i,hi⟩ := mem_iUnion.1 hmem
  let m := max (n+1) i
  obtain ⟨d,hd⟩ := depth_exists hv.1 m
  have hm : n < m := Nat.lt_of_succ_le (le_max_left (n+1) i)
  have hchoice := hdecY m d V (hm.le.trans (approx_at_depth hd).1) hd i (le_max_right _ _)
  rcases hchoice with ha|ha
  · have hr := reject_longer hno hdec V (hv.trans hy) m hm
    apply hr V (hv.1.trans hy.1) rfl
    exact fun Z hz eq => mem_iUnion.2 ⟨i,ha Z (hz.trans hv.1) eq⟩
  · exact ha V hv.1 rfl hi

#print axioms reject_longer
#print axioms front_failure_of_union

end InvariantsUniversality.Return.CountableSeparation.Milliken
