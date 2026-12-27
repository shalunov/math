import IU862SectionBridge
import IU862RecursiveReverse
import IU862CountableJoin

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

/-- The prescribed-law diagonal has the exact native conclusion with a
single cone base, simultaneously for every representative of each good degree. -/
theorem uniform_sections_of_representation {μ W L : M.obj} (ad : AD M)
    (l : Ultra M (Deg M) L) (m : Martin M L)
    (prob : BorelProbability M μ) (w : RowRepresentsDegreeLaw M μ W) :
    UniformSections M W L :=
  represented_uniform ad l m prob w native_turing_equivalence

theorem represented_absorption_iff {μ L W T : M.obj} (ad : AD M)
    (l : Ultra M (Deg M) L) (m : Martin M L)
    (w : Ultra M (Deg M) W) (t : TensorLaw M (Deg M) (Deg M) W L T)
    (prob : BorelProbability M μ) (r : RowRepresentsDegreeLaw M μ W) :
    Strict M (Deg M) L (Deg M) W ↔
      Projects M (ProdObj M (Deg M) (Deg M)) T (Deg M) L ∧
      Projects M (Deg M) L (ProdObj M (Deg M) (Deg M)) T :=
  absorption_iff_of_sections ad l m w t (fun _ => uniform_sections_of_representation ad l m prob r)

theorem represented_factors {F L W laws : M.obj} (ad : AD M)
    (l : Ultra M (Deg M) L) (m : Martin M L)
    (r : GenuineRepresentingRows M laws W)
    (p : ∀ n : N M, Pushes M (Deg M) L (Deg M) (read M W n.v) (read M F n.v)) :
    FactorBank M F L W := by
  refine ⟨r.2.1,fun n => ?_⟩
  obtain ⟨pm,u,w⟩ := r.2.2 n
  exact ⟨u,p n,uniform_sections_of_representation ad l m pm w⟩

theorem represented_countable_absorption {F L W laws : M.obj} (ad : AD M)
    (l : Ultra M (Deg M) L) (m : Martin M L) (f : WitnessBank M F)
    (r : GenuineRepresentingRows M laws W)
    (p : ∀ n : N M, Pushes M (Deg M) L (Deg M) (read M W n.v) (read M F n.v)) :
    Ultra M (Arrays M M.omega) (ActualDegreeFull M laws) ∧
    Maps M (Deg M) (Arrays M M.omega) (FullOutcomeGraph M F) ∧
    Pushes M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) (FullOutcomeGraph M F) :=
  countable_iteration_identification ad f l m (represented_factors ad l m r p) r

end IU862.Native.Bridge
end
