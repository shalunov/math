import SharpActualEMFrontSelector
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A Y W i j n s t a b c p d v Q D E T γ σ L k : V.obj}
  {H : V.obj → Prop}

variable {G : SharpEMDecoder V} {l : V.obj}

/-- Every intermediate first name has the full lower type. For a
fixed disputed edge p → d the body agrees on every common trial
below that name, in both orientations of the disagreement. -/
def sharpEMFrontProfile (G : SharpEMDecoder V) (A Y W Q T i j n s t a b p d : V.obj) :=
  ∀ l, V.mem l Y → (i = l ∨ V.mem i l) → V.mem l j →
    ∃ u r, SharpEMFront V Y W l j n s u ∧
      (∀ h, V.mem h n → h ≠ V.empty → V.app u h = V.app t h) ∧
      sharpEMReadPair V A W l n s u a r ∧
      (∀ c, V.mem c G.C → (V.atPair T c b ↔ V.atPair T c r)) ∧
      (∀ x, V.mem x l → sharpEMInst V W T d a x ∧ sharpEMInst V W T d r x) ∧
      (¬ V.atPair T p b → ∃ y, sharpEMLeastFailure V W Q T d r y ∧ ¬ V.mem y l ∧
        y ≠ A ∧ ∀ h, V.mem h n → V.app u h ≠ y)

theorem SharpEMFrontMin.profile (mn : SharpEMFrontMin G A Y W T j p)
    (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (cut : sharpEMCutFrame V A v W Q D E T)
    (f : SharpEMFront V Y W i j n s t) (ab : sharpEMReadPair V A W i n s t a b)
    (diff : ¬ (V.atPair T p a ↔ V.atPair T p b))
    (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d) :
    sharpEMFrontProfile G A Y W Q T i j n s t a b p d := by
  intro l ly il lj
  obtain ⟨u,r,step,rest,ar,same⟩ := mn.slide q.facts.bound q.facts.mark q.low_ord (q.low_sub cut)
    f ab ly il lj
  have high := (sharp_actual_em_quantifier_clause G cut.2 mn.code dc pd ab.1).mp
  have low := (sharp_actual_em_quantifier_clause G cut.2 mn.code dc pd ar.2.1).mp
  have eq := same p mn.code
  have into (x) (xl : V.mem x l) : V.mem x W := by
    have vw := (sharp_actual_em_history_mark q.facts.mark cut.1.1 (q.tail.ord _ q.hv).2
      (sharp_actual_em_order_last cut.1.2)).2.2.1
    exact vw _ (cut.1.1.1 _ (q.ord ly).2.2.1 _ xl)
  have inside (x) (xl : V.mem x l) :
      sharpEMInst V W T d a x ∧ sharpEMInst V W T d r x := by
    have xw := into x xl
    have test := mn.instance step ar dc pd xw xw (.inl ⟨rfl,.inr xl⟩)
    by_cases yes : V.atPair T p a
    · exact ⟨high yes x xw,test.mp (high yes x xw)⟩
    have bp := Classical.byContradiction fun no => diff (iff_of_false yes no)
    have hit := low (eq.mp bp) x xw
    exact ⟨test.mpr hit,hit⟩
  refine ⟨u,r,step,rest,ar,same,inside,?_⟩
  intro no
  have yes := Classical.byContradiction fun miss => diff (iff_of_false miss no)
  obtain ⟨y,fail⟩ := (sharp_actual_em_negative_domain G cut mn.code dc pd ar.2.1).mpr
    (fun hit => no (eq.mpr hit))
  refine ⟨y,fail,fun yl => fail.2.1 (inside y yl).2,?_,?_⟩
  · intro ya
    exact fail.2.1 ((mn.instance step ar dc pd fail.1 fail.1 (.inl ⟨rfl,.inl ya⟩)).mp
      (high yes y fail.1))
  intro h hn hy
  have sw := (step.upper.1.2 _ hn).1
  exact fail.2.1 ((mn.instance step ar dc pd sw fail.1 (.inr ⟨h,hn,rfl,hy⟩)).mp
    (high yes _ sw))

end IU13B2.Dyadic.InternalTree.Loom
