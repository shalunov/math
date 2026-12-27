import IU13BEarlyAgreement

/-! The jointly Borel predicates used in the two possibility questions.
No test refers to the correctness of a name on uncountably many inputs. -/
noncomputable section
namespace IU13B.Guards
open Set
open scoped Classical

theorem tail_closed (j : ℕ) : IsClosed {p : Stream × C | p.2 ∈ K p.1 j} := by
  change IsClosed {p : Stream × C | ∀ n ≥ j, ∀ l ≥ n, ∀ i < n, bits (p.1 l p.2) i = bits (p.1 n p.2) i}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun l =>
    isClosed_iInter fun _ => isClosed_iInter fun i => isClosed_iInter fun _ => ?_
  exact isClosed_eq
    ((continuous_of_discreteTopology (f := fun v : Fin (2^l) => bits v i)).comp (eval_continuous l))
    ((continuous_of_discreteTopology (f := fun v : Fin (2^n) => bits v i)).comp (eval_continuous n))

def safe (r : Stream) := ∀ x, E x → g r x = fun _ => false

theorem safe_borel : MeasurableSet {r | safe r} := by
  have eq : {r | safe r} = ⋂ x : {x // E x}, {r | g r x = fun _ => false} := by
    ext r
    rw [mem_iInter]
    exact ⟨fun t x => t _ x.property,fun t x h => t ⟨x,h⟩⟩
  have : Countable {x // E x} := Line.E_countable.to_subtype
  rw [eq]
  exact MeasurableSet.iInter fun x =>
    (g_measurable.comp (measurable_id.prodMk (measurable_const (a := x.val))))
      (measurableSet_singleton _)

variable {X : Type} [MeasurableSpace X]

def ask (L : Set X) (first : X → Stream) (b : X → C) (U : Set (C × C)) :
    Set (X × C × C) :=
  {t | t.1 ∈ L ∧ g (first t.1) t.2.1 = t.2.2 ∧ (b t.1,t.2.1) ∈ U}

def guarded (L : Set X) (first : X → Stream) (b : X → C) (U : Set (C × C)) :
    Set (X × C × C) :=
  {t | t ∈ ask L first b U ∧ safe (first t.1) ∧ ∃ j, t.2.1 ∈ K (first t.1) j}

theorem test_borel {L : Set X} {first : X → Stream} {b : X → C} {U : Set (C × C)}
    (l : MeasurableSet L) (r : Measurable first) (m : Measurable b) (u : MeasurableSet U) :
    MeasurableSet (ask L first b U) ∧ MeasurableSet (guarded L first b U) := by
  have v : Measurable (fun t : X × C × C => (first t.1,t.2.1)) :=
    (r.comp measurable_fst).prodMk measurable_snd.fst
  have a : MeasurableSet (ask L first b U) :=
    (measurable_fst l).inter ((measurableSet_eq_fun (g_measurable.comp v)
      measurable_snd.snd).inter (((m.comp measurable_fst).prodMk measurable_snd.fst) u))
  have c : MeasurableSet {t : X × C × C | ∃ j, t.2.1 ∈ K (first t.1) j} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun j => v (tail_closed j).measurableSet
  exact ⟨a,a.inter (((r.comp measurable_fst) safe_borel).inter c)⟩

end IU13B.Guards
