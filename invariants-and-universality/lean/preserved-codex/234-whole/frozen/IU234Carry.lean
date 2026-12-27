import IU234Placement

/-! Transport the actually available class and avoidance conditions.
This theorem makes no assertion that a row must satisfy one of the two
category alternatives. No selector or ideal-extension theorem is used. -/
open Set Filter Topology
noncomputable section
namespace IU234.Placement
universe u v

def ClassAt (o : Row.{u} Ed SigmaProduct) (z : o.R.X) :=
  ∀ᶠ x in residual Tape, o.R.rel (o.f x) z

def Keep (o : Row.{u} Ed SigmaProduct) (x : Tape) : Prop :=
  (∀ z, ClassAt o z → o.R.rel (o.f x) z) ∧
  (∀ j, IsMeagre (o.A j) → ∀ y, ¬ o.R.rel (o.f x) (o.g j y))

/-- All residual class constraints on one row reduce to a single one,
even for an uncountable target. Only the competitors are enumerated. -/
theorem keep_residual (o : Row.{u} Ed SigmaProduct) :
    ∀ᶠ x in residual Tape, Keep o x := by
  have ca : ∀ᶠ x in residual Tape, ∀ z, ClassAt o z → o.R.rel (o.f x) z := by
    by_cases h : ∃ z, ClassAt o z
    · obtain ⟨z,hz⟩ := h
      filter_upwards [show ∀ᶠ x in residual Tape, o.R.rel (o.f x) z from hz] with x hx
      intro w hw
      obtain ⟨y,hy,hw'⟩ := (dense_of_mem_residual (inter_mem
        (show {y | o.R.rel (o.f y) z} ∈ residual Tape from hz)
        (show {y | o.R.rel (o.f y) w} ∈ residual Tape from hw))).nonempty
      exact o.R.eqv.trans hx (o.R.eqv.trans (o.R.eqv.symm hy) hw')
    · exact Eventually.of_forall fun _ z hz => (h ⟨z,hz⟩).elim
  have av : ∀ᶠ x in residual Tape, ∀ j, IsMeagre (o.A j) → x ∉ o.A j := by
    apply eventually_countable_forall.mpr
    intro j
    by_cases hm : IsMeagre (o.A j)
    · exact (show ∀ᶠ x in residual Tape, x ∉ o.A j from hm).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h => (hm h).elim
  exact (ca.and av).mono fun _ hx => ⟨hx.1,fun j hm y hy => hx.2 j hm ⟨y,hy⟩⟩

/-- A single named map transports every applicable condition,
including both when both apply. No nonemptiness condition on rows or lists. -/
theorem transport {I : Type v} [Countable I] (o : I → Row.{u} Ed SigmaProduct)
    (C : Set Tape) (hc : C ∈ residual Tape) :
    ∃ (U : ℕ → Set Tape) (s : Schedule U),
      (∀ k, IsOpen (U k) ∧ Dense (U k)) ∧ Copy Ed C s.map ∧
      (∀ i x, Keep (o i) (s.map x)) ∧
      (∀ i, ((∃ z, ClassAt (o i) z) ∨ (∀ j, IsMeagre ((o i).A j))) →
        (o i).result s.map) := by
  have a : ∀ᶠ x in residual Tape, ∀ i, Keep (o i) x :=
    eventually_countable_forall.mpr fun i => keep_residual (o i)
  obtain ⟨U,s,tests,_,cont,inj,red,ran⟩ := first_free_copy _ (inter_mem hc a)
  have all (i : I) (x : Tape) : Keep (o i) (s.map x) := (ran x).2 i
  refine ⟨U,s,tests,⟨cont,inj,red,fun x => (ran x).1⟩,all,fun i h => ?_⟩
  rcases h with ⟨z,hz⟩ | hm
  · exact Or.inl ⟨z,fun x => (all i x).1 z hz⟩
  · exact Or.inr fun x j => (all i x).2 j (hm j)

end IU234.Placement
