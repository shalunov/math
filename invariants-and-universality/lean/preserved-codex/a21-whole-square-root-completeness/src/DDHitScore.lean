import DDCellRun

/-! A fixed physical displacement and successful reads of one quarter of
the clock give a score with one target cell. The prediction used by the
counting lemma is the finite reader operating on the literal input row. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable (T : Trees) (e : Tolerances) {n t l : ℕ}

abbrev slots (n : ℕ) := radix n ^ digits (DualGauge.actual T e n).ranks

def child (j : Row T (n+1)) (c : (DualGauge.actual T e n).Cell)
    (i : Tick (DualGauge.actual T e n) l) :=
  older T e n j (finProdFinEquiv (c,atTick (DualGauge.actual T e n) i))

theorem child_index (j : Row T (n+1)) (c : (DualGauge.actual T e n).Cell)
    (i : Tick (DualGauge.actual T e n) l) :
    let B := DualGauge.actual T e n
    child T e j c i = finCongr (actual_size T e n)
      (B.atom (Dual.tagged T B (code T (n+1) j) c) c (atTick B i)) := by
  intro B
  rw [child,older,read_eq]
  erw [DualGauge.at_cell]
  rfl

set_option maxHeartbeats 1200000 in
theorem score_of_hits {δ : ℝ} {C : Code Letter} {K : ℤ}
    (h : t+1 ≤ Variable.rank T n) (i : Fin (t+1))
    (j k : Row T (n+1)) (c d : (DualGauge.actual T e n).Cell)
    {E : Finset (Tick (DualGauge.actual T e n) l)}
    (P : Sites T e n → Sites T e n → Prop)
    (hl : 0 < l) (he : 2*(slots T e n*l) < E.card*radix n)
    (hk : ∀ a ∈ E, a ∈ overlap (slots T e n*l) K)
    (hp : ∀ a ∈ E, P (finProdFinEquiv (c,atTick (DualGauge.actual T e n) a))
      (finProdFinEquiv (d,atTick (DualGauge.actual T e n) (reflectTick K a))))
    (hh : ∀ a ∈ E, predicted T e C δ h i (child T e j c a) =
      high T h i (child T e k d (reflectTick K a))) :
    Dual.localScore T (DualGauge.actual T e n) (code T (n+1) j) (code T (n+1) k)
      c (i.castLE (h.trans (Nat.le_succ _))) P := by
  let B := DualGauge.actual T e n
  let g (v : Fin (phaseAt T e n).s.val) := predicted T e C δ h i (finCongr (actual_size T e n) v)
  refine ⟨l,1,fun _ => d,fun _ => true,E,fun _ => 0,fun a => reflectTick K a.val,
    fun _ _ => g,?_,?_,?_⟩
  · rw [one_mul]
    exact he
  · intro a b _
    have ha := tick_sum (hk a.val a.property)
    have hb := tick_sum (hk b.val b.property)
    have hv : ∀ r : Fin (digits B.ranks), 0 < Mixed.place (radix n) l r :=
      fun _ => Nat.mul_pos hl (Nat.pow_pos (by have := big n; omega))
    have hs : (reflectTick K a.val).val+a.val.val = (reflectTick K b.val).val+b.val.val := by
      have eq : (a.val.val : ℤ)+(reflectTick K a.val).val =
          (b.val.val : ℤ)+(reflectTick K b.val).val := ha.trans hb.symm
      rw [add_comm,add_comm (reflectTick K b.val).val]
      exact_mod_cast eq
    simp only [Mixed.Close,ite_true,hs]
    exact ⟨Nat.lt_add_of_pos_right (hv _),Nat.lt_add_of_pos_right (hv _)⟩
  intro a
  refine ⟨hp a.val a.property,?_⟩
  have hz := hh a.val a.property
  rw [child_index] at hz
  exact (read_cell T e h i k d (atTick B (reflectTick K a.val))).symm.trans hz.symm

end ToralAbC.Nested.Descent.Shift.Paired
