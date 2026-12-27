import F323Exact
import CECanonical321

open IU16410 IU823FO CE321
noncomputable section
namespace Fiber323
universe u

/-- The internal reading of Corollary 3.2.3. The actual classifier
selects e once, before the map index and the arbitrary answer. -/
theorem printed_3_2_3_internal (M : Model.{u}) (ad : AD M)
    (T r : M.obj) (well : Well M T r) (arity O F : M.obj) :
    ∃ e, Copy M e ∧ Forward M T arity (mixedMaps M T arity O F) e ∧
      Converse M T arity e ∧ FiniteRules M T arity (mixedMaps M T arity O F) e ∧
      ∀ t, M.mem t T → ∀ y,
        IU323.Printed M (pullback M (ordered M O t) (ar M arity t).v e (read M F t) y) ∧
        IU323.Printed M (imageFiber M (ordered M O t) (ar M arity t).v e (read M F t) y) := by
  obtain ⟨e,copy,forward,converse,rules⟩ :=
    CE321.eqcanon_internal M ad T r well arity (mixedMaps M T arity O F)
  exact ⟨e,copy,forward,converse,rules,fun _ ht y =>
    Fiber323.fiber_sizes_3_2_3 copy forward ht y⟩

/-- The internal graph's nominal arity, with no normalization left in
either fiber and no external natural-number witness. -/
theorem nominalArity {M : Model.{u}} {arity t : M.obj}
    (hn : M.mem (read M arity t) M.omega) :
    (ar M arity t).v = read M arity t :=
  congrArg N.v (asN_v (M:=M) ⟨read M arity t,hn⟩)

/-- Both kinds of map inhabit one roster. Every member is evaluated at
the exact arity read from that roster. O designates the ordered members. -/
theorem nominal_fibers_3_2_3 (M : Model.{u}) (ad : AD M)
    (T r : M.obj) (well : Well M T r) (arity O F : M.obj)
    (natural : ∀ t, M.mem t T → M.mem (read M arity t) M.omega) :
    ∃ e, Copy M e ∧ Forward M T arity (mixedMaps M T arity O F) e ∧
      Converse M T arity e ∧ FiniteRules M T arity (mixedMaps M T arity O F) e ∧
      ∀ t, M.mem t T → ∀ y,
        (M.mem t O →
          IU323.Printed M (pullback M true (read M arity t) e (read M F t) y) ∧
          IU323.Printed M (imageFiber M true (read M arity t) e (read M F t) y)) ∧
        (¬ M.mem t O →
          IU323.Printed M (pullback M false (read M arity t) e (read M F t) y) ∧
          IU323.Printed M (imageFiber M false (read M arity t) e (read M F t) y)) := by
  obtain ⟨e,copy,forward,converse,rules,h⟩ :=
    printed_3_2_3_internal M ad T r well arity O F
  refine ⟨e,copy,forward,converse,rules,?_⟩
  intro t ht y
  have p := h t ht y
  rw [nominalArity (natural t ht)] at p
  constructor
  · intro hO
    simpa only [ordered,hO,decide_true] using p
  · intro hO
    simpa only [ordered,hO,decide_false] using p

/-- A single membership formula states all the fiber conclusions at
that very e, with parameters independent of the chosen copy. -/
theorem realized_fibers_3_2_3 (M : Model.{u}) (ad : AD M)
    (T r : M.obj) (well : Well M T r) (arity O F : M.obj) :
    ∃ (φ : Formula) (s : Nat → M.obj),
      (∀ e, φ.holds M.mem (push e s) ↔ AllFibers M T arity O F e) ∧
      ∃ e, Copy M e ∧ Forward M T arity (mixedMaps M T arity O F) e ∧
        φ.holds M.mem (push e s) := by
  obtain ⟨φ,s,spec⟩ := formulaAll (M:=M) T arity O F
  obtain ⟨e,copy,forward,_,_,h⟩ := printed_3_2_3_internal M ad T r well arity O F
  exact ⟨φ,s,spec,e,copy,forward,(spec e).mpr h⟩

end Fiber323
