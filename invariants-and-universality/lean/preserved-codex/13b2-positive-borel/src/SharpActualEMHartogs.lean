import SharpActualEMBoundedInput

set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Well-order the internal power set of D. An injection of its ordinal
representative into D would give an injection of the power set into D,
contradicted by separation on the graph of that very injection. -/
theorem sharp_actual_em_hartogs (V : ZFCModel.{0}) (D : V.obj) :
    ∃ k, V.Ordinal k ∧ ¬ V.AtMost k D := by
  obtain ⟨k,ok,g,gm,gi,_⟩ := V.laws.choice (V.power D)
  refine ⟨k,ok,fun kd => ?_⟩
  obtain ⟨f,fm,fi⟩ := IU16410.ZFCModel.trans
    (show V.AtMost (V.power D) k from ⟨g,gm,gi⟩) kd
  obtain ⟨A,read⟩ := V.cut D (V.env f)
    (fun s => ∃ Y, V.atPair (s 1) Y (s 0) ∧ ¬ V.mem (s 0) Y) (by int16410)
  change ∀ x, V.mem x A ↔ V.mem x D ∧ ∃ Y, V.atPair f Y x ∧ ¬ V.mem x Y at read
  have ap : V.mem A (V.power D) :=
    (V.laws.power_spec _ _).mpr (fun x h => ((read x).mp h).1)
  obtain ⟨fd,fa⟩ := fm.2 A ap
  have no : ¬ V.mem (V.app f A) A := by
    intro yes
    obtain ⟨_,Y,e,n⟩ := (read _).mp yes
    have eq := fi Y A (pair_domain fm e).1 ap (map_at fm e)
    exact n (eq.symm ▸ yes)
  exact no ((read _).mpr ⟨fd,A,fa,no⟩)

end IU13B2.Dyadic.InternalTree.Loom
