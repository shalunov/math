import IU1643Nonprovability
import IU1643Domination

namespace InvariantsUniversality.FixedMoving.FOL
open Cardinal Order T F
noncomputable section
open scoped Classical

/-- Indices include the binder for the graph of the injection. -/
def injects (x y : T) : F := ex (both
  (all (imp (mem (v 0) (x.sub skip)) (mem (app (v 1) (v 0)) (y.sub skip))))
  (all (all (imp (mem (v 1) ((x.sub skip).sub skip))
    (imp (mem (v 0) ((x.sub skip).sub skip))
       (imp (eq (app (v 2) (v 0)) (app (v 2) (v 1))) (eq (v 0) (v 1))))))))

theorem injection_iff (x y : Z.{0}) :
    (∃ h, (∀ a ∈ x, valAt h a ∈ y) ∧ ∀ a b, a ∈ x → b ∈ x → valAt h b = valAt h a → b = a)
      ↔ x.card ≤ y.card := by
  rw [← Cardinal.lift_le.{1},← ZFSet.cardinalMk_coe_sort,← ZFSet.cardinalMk_coe_sort,
    Cardinal.le_def]
  constructor
  · rintro ⟨h,a,b⟩
    exact ⟨⟨fun z => ⟨_,a _ z.property⟩,fun i j e =>
      Subtype.ext (b _ _ j.property i.property (congrArg Subtype.val e))⟩⟩
  · rintro ⟨g⟩
    let f (a : ↥x) : Z := (g a).val
    let h := graph (Subtype.val : ↥x → Z) f
    have read (a : ↥x) : valAt h a.val = (g a).val :=
      read_graph Subtype.val_injective f a
    refine ⟨h, fun a ha => (read ⟨a,ha⟩).symm ▸ (g ⟨a,ha⟩).property,?_⟩
    intro a b ha hb e
    exact congrArg Subtype.val (g.injective (Subtype.ext
      ((read ⟨b,hb⟩).symm.trans (e.trans (read ⟨a,ha⟩)))))

theorem card_inf {x : Z.{0}} (h : Inf x) : ℵ₀ ≤ x.card := by
  rw [← Cardinal.lift_le.{1},Cardinal.lift_aleph0,← ZFSet.cardinalMk_coe_sort,
    aleph0_le_mk_iff,← not_finite_iff_infinite]
  intro fin
  obtain ⟨g,a,b,y,hy,e⟩ := h
  let f : ↥x → ↥x := fun i => ⟨_,a _ i.property⟩
  have inj : Function.Injective f := fun i j w =>
    Subtype.ext (b _ i.property _ j.property (congrArg Subtype.val w))
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj ⟨y,hy⟩
  exact e _ i.property (congrArg Subtype.val hi)

/-- No intermediate cardinal between an infinite set and its power set. -/
def gchSentence := all (imp (infiniteSet 0) (all (either
  (injects (v 1) (v 2)) (injects (pow (v 2)) (v 1)))))

theorem ground_truth (g : Iteration.GCH) (e : Env.{0}) : sat e gchSentence := by
  simp only [gchSentence,sat,sat_infinite,push,sat_either,injects,sat_ex,sat_both,
    T.sub,skip,ev]
  intro x hx y
  change Inf x at hx
  rw [injection_iff,injection_iff,ZFSet.card_powerset,g _ (card_inf hx)]
  exact (le_or_gt y.card x.card).imp_right succ_le_of_lt

def GroundTheory (p : F) := ZFC p ∨ p = gchSentence

theorem ground_satisfies (g : Iteration.GCH) (p : F) (h : GroundTheory p) (e : Env.{0}) :
    sat e p := by
  rcases h with h|rfl
  · exact sat_zfc p h e
  · exact ground_truth g e

theorem ground_consistent (g : Iteration.GCH) : ¬ Proof GroundTheory bot :=
  fun d => sound (ground_satisfies g) d (fun _ => ∅)

end
end InvariantsUniversality.FixedMoving.FOL
