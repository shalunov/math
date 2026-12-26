import HostStructures
import IURelationalModelPermutationStock

open InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.MarkedFreeze

namespace InvariantsUniversality

/-- Symbol (n,k) reads bit k of the diagram at the given n-tuple, in order. -/
def scottDiagramCode (D : Scott.Diagram) :
    TailTurbulence.RelModel (Prod.fst : ℕ × ℕ → ℕ) :=
  fun p => D (List.ofFn p.2) p.1.2

theorem scottDiagramCode_apply (D : Scott.Diagram) (n k : ℕ) (t : Fin n → ℕ) :
    scottDiagramCode D ⟨(n, k), t⟩ = D (List.ofFn t) k := rfl

theorem measurable_scottDiagramCode : Measurable scottDiagramCode := by
  apply measurable_pi_iff.mpr
  rintro ⟨⟨n, k⟩, t⟩
  have h : Measurable (fun D : Scott.Diagram => D (List.ofFn t)) :=
    measurable_pi_apply (List.ofFn t)
  exact (measurable_pi_apply k).comp h

/-- List and tuple presentations give the same test for each fixed permutation. -/
theorem scottDiagramCode_perm_iff (D E : Scott.Diagram) (e : Equiv.Perm ℕ) :
    (∀ w : List ℕ, D w = E (w.map e)) ↔
      ∀ (i : ℕ × ℕ) (t : Fin i.1 → ℕ),
        scottDiagramCode D ⟨i, t⟩ = scottDiagramCode E ⟨i, e ∘ t⟩ := by
  constructor
  · rintro h ⟨n, k⟩ t
    rw [scottDiagramCode_apply, scottDiagramCode_apply, ← List.map_ofFn]
    exact congrFun (h (List.ofFn t)) k
  · intro h w
    funext k
    have hw := h (w.length, k) (fun i => w[i.val])
    rw [scottDiagramCode_apply, scottDiagramCode_apply, ← List.map_ofFn, List.ofFn_getElem] at hw
    exact hw

theorem scottDiagram_to_relModel :
    ∃ c : Scott.Diagram →
        TailTurbulence.RelModel (Prod.fst : ℕ × ℕ → ℕ),
      Measurable c ∧ ∀ D E,
        Scott.Isomorphic D E ↔
          TailTurbulence.RelIso (Prod.fst : ℕ × ℕ → ℕ)
            (c D) (c E) := by
  refine ⟨scottDiagramCode, measurable_scottDiagramCode, ?_⟩
  intro D E
  exact exists_congr (scottDiagramCode_perm_iff D E)

end InvariantsUniversality
