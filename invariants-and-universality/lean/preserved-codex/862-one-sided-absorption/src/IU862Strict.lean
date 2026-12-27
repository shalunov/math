import IU862SwapCylinder
import IU862CommuteCross
import IU862ClopenTransfer
import IU862Choice
import IU862LawCode
import IU862PowerShift

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

theorem swapped_mass {laws laws' W W' : M.obj} (ad : AD M)
    (p : GenuineRepresentingRows M laws W) (q : GenuineRepresentingRows M laws' W')
    (s : Swapped M laws' laws) : SwapClopenMass M laws laws' :=
  swap_clopen_mass_of_cylinders p q (swapped_cylinder ad p q s)

theorem represented_cross {μ ν U V : M.obj} (ad : AD M)
    (au : BorelProbability M μ ∧ Ultra M (Deg M) U ∧ RowRepresentsDegreeLaw M μ U)
    (bv : BorelProbability M ν ∧ Ultra M (Deg M) V ∧ RowRepresentsDegreeLaw M ν V) :
    Cross M U V :=
  represented_cross_of_swap ad au bv
    (swapped_mass ad (front_rows au bv au) (front_rows bv au au) (front_swapped μ ν μ))

theorem represented_commutes {laws W : M.obj} (ad : AD M)
    (r : GenuineRepresentingRows M laws W) : Commutes M (ActualDegreeFull M laws) :=
  represented_commutes_of_pairwise ad r (fun i j => represented_cross ad (r.2.2 i) (r.2.2 j))

/-- The actual countable family is chosen by countable real choice on the
cylinder codes. Degree representatives are not among the choices. -/
theorem choose_probabilities (ad : AD M) {W : M.obj}
    (w : Maps M M.omega (M.power (M.power (Deg M))) W)
    (u : ∀ i : N M, Ultra M (Deg M) (read M W i.v))
    (r : ∀ i : N M, ∃ μ, BorelProbability M μ ∧ RowRepresentsDegreeLaw M μ (read M W i.v)) :
    ∃ laws, GenuineRepresentingRows M laws W :=
  choose_graphs ad w u r (lawReal M) (fun d => rvLawReal d)
    (fun m v h => lawCode_inj m v (congrArg Real.v h))

/-- Full ordered absorption and strictness with pointwise representability.
The same graph works for every choice of the representing probabilities. -/
theorem countable_strict {F L W : M.obj} (ad : AD M)
    (l : Ultra M (Deg M) L) (m : Martin M L) (f : WitnessBank M F)
    (w : Maps M M.omega (M.power (M.power (Deg M))) W)
    (u : ∀ i : N M, Ultra M (Deg M) (read M W i.v))
    (p : ∀ n : N M, Pushes M (Deg M) L (Deg M) (read M W n.v) (read M F n.v))
    (r : ∀ i : N M, ∃ μ, BorelProbability M μ ∧ RowRepresentsDegreeLaw M μ (read M W i.v)) :
    ∃ laws, GenuineRepresentingRows M laws W ∧
      Strict M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) ∧
      Maps M (Deg M) (Arrays M M.omega) (FullOutcomeGraph M F) ∧
      Pushes M (Deg M) L (Arrays M M.omega) (ActualDegreeFull M laws) (FullOutcomeGraph M F) ∧
      ∀ laws', GenuineRepresentingRows M laws' W → ActualDegreeFull M laws = ActualDegreeFull M laws' := by
  obtain ⟨laws,rr⟩ := choose_probabilities ad w u r
  obtain ⟨_,g,h⟩ := represented_countable_absorption ad l m f rr p
  exact ⟨laws,rr,countable_iteration_strict_of_commutes ad f l m
    (represented_factors ad l m rr p) rr (represented_commutes ad rr),g,h,
    fun _ s => actual_degree_full_roster_independent ad rr s⟩

end IU862.Native.Bridge
end
