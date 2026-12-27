import IU13BModelTopology

/-! The universally tested product Borel predicate is membership in a
specific internally generated sigma-algebra, for every internal square. -/
namespace IU13B.ModelBT
open IU16410 IU16410.ZFCModel
universe u

variable (M : ZFCModel.{u})

theorem square_topology (P t : M.obj) :
    ∃ r, ∀ U, M.mem U r ↔ OpenSquare M P t U := by
  obtain ⟨r,h⟩ := M.cut (M.power P) (M.env t)
    (fun s => ∀ x y, M.atPair (s 0) x y →
      ∃ V W, M.mem V (s 1) ∧ M.mem W (s 1) ∧ M.mem x V ∧ M.mem y W ∧
        ∀ a b, M.mem a V → M.mem b W → M.atPair (s 0) a b)
    (by int16410)
  exact ⟨r,fun U => (h U).trans (and_congr (M.laws.power_spec P U) Iff.rfl)⟩

theorem square_events (P t : M.obj) :
    ∃ r s, (∀ U, M.mem U r ↔ OpenSquare M P t U) ∧ Generated M P r s ∧
      ∀ A, M.mem A s ↔ BorelSquare M P t A := by
  obtain ⟨r,hr⟩ := square_topology M P t
  obtain ⟨s,hs⟩ := generated M fun U h => ((hr U).mp h).1
  refine ⟨r,s,hr,hs,fun A => ⟨fun ha => ⟨hs.sigma.sets _ ha,?_⟩,?_⟩⟩
  · intro d hd k
    exact hs.least d hd (fun U m => k U ((hr _).mp m)) _ ha
  · intro a
    exact a.2 _ hs.sigma (fun U o => hs.opens U ((hr _).mpr o))

end IU13B.ModelBT
