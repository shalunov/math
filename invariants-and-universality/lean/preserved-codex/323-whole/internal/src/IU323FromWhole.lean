import IU323Classified
import IU311Whole

open IU16410 IU823FO CE321
noncomputable section
namespace Fiber323
universe u

/-- The full printed §3.1.1 also supplies the exact §3.2.1 projection.
The graph for an answer set Y need not choose bijections simultaneously.
Both level graphs and all their cardinal conclusions use one e. -/
theorem fiber_graphs_via_whole_311 (M : Model.{u}) (ad : AD M)
    (T r : M.obj) (well : Well M T r) (arity O F : M.obj) :
    ∃ e, Copy M e ∧ Forward M T arity (mixedMaps M T arity O F) e ∧
      Converse M T arity e ∧ FiniteRules M T arity (mixedMaps M T arity O F) e ∧
      AllFibers M T arity O F e ∧
      ∀ t, M.mem t T → ∀ Y, ∃ p q,
        IU323.GraphOn M Y (pullback M (ordered M O t) (ar M arity t).v e (read M F t)) p ∧
        IU323.GraphOn M Y (imageFiber M (ordered M O t) (ar M arity t).v e (read M F t)) q ∧
        ∀ y, M.mem y Y → IU323.Printed M (read M p y) ∧ IU323.Printed M (read M q y) := by
  have projection := CE321.Bridge.of_owner IU311Internal.ordinal_via_printed M ad
  obtain ⟨e,copy,forward,converse,rules,h⟩ := fromProjection projection well arity O F
  refine ⟨e,copy,forward,converse,rules,h,?_⟩
  intro t ht Y
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ :=
    levelGraphs (M:=M) Y (ar M arity t).v e (read M F t) (ordered M O t)
  refine ⟨p,q,hp,hq,?_⟩
  intro y hy
  rw [hp.rd hy,hq.rd hy]
  exact h t ht y

end Fiber323
