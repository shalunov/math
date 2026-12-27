import IU851FairTransport
import IU862FairUnique
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge

theorem bit_match (x y : Real M) (i : N M) :
    bit x i = bit y i ↔ (M.mem i.v y.v ↔ M.mem i.v x.v) := by
  unfold bit
  by_cases a : M.mem i.v x.v <;> by_cases b : M.mem i.v y.v <;>
    simp [a,b,IU823FO.nz,Ne.symm IU823FO.nz]

theorem tape_cyl (n : N M) (r : Real M) :
    Cylinder M n r.v (TapeCylinder M n r) := by
  intro t
  rw [tapeCylinder_spec]
  apply and_congr_right
  intro h
  obtain ⟨y,rfl⟩ := (IU882.C_spec _).mp h
  rw [view_eq]
  exact forall_congr' fun i => imp_congr_right fun _ => bit_match r y i

theorem concrete_cyl {n : N M} {s A : M.obj} (hs : M.sub s n.v)
    (c : Cylinder M n s A) : ∃ r : Real M, A = TapeCylinder M n r := by
  have h : M.mem s (IU882.C M) := (M.power_spec _ _).mpr (fun i a => subomega n _ (hs i a))
  obtain ⟨r,rfl⟩ := (IU882.C_spec _).mp h
  exact ⟨r,M.ext _ _ fun x => (c x).trans (tape_cyl n r x).symm⟩

theorem tape_event (n : N M) (x : Real M) : Borel M (TapeCylinder M n x) := by
  have c := tape_cyl n x
  exact ⟨fun t h => ((c t).mp h).1,fun D d => ((sigma D).mp d).2 _ _ _ n.ok
    ((IU882.C_spec _).mpr ⟨x,rfl⟩) ((cylinder _ _ _).mpr c)⟩

theorem complement_eq (A : M.obj) :
    ClopenDiff M (IU882.C M) A = compl M (C M) A :=
  M.ext _ _ fun x => (clopenDiff_spec _ _ x).trans (mem_compl _ _ x).symm

theorem roster_unites {D s : M.obj} (g : IU882.Maps M M.omega D s)
    (d : M.sub D (M.power (C M))) : Unites M s (RosterUnion M s) := by
  intro x
  exact (rosterUnion_spec _ x).trans (and_iff_right_of_imp
    (fun ⟨i,h⟩ => (M.power_spec _ _).mp (d _ (g.2 _ i.ok)) _ h))

theorem cyl_sigma_native {D : M.obj} (d : CylSigma M D) : ModelSigma M D := by
  refine ⟨d.typed,(borel_space M).2 D d,fun A a => ?_,fun G g => ?_⟩
  · rw [complement_eq]
    exact d.neg _ a
  exact d.union _ _ ⟨g.1,fun n => g.2 _ n.ok⟩ (roster_unites g d.typed)

theorem native_sigma_cyl (M : Model.{u}) : CylSigma M (ActualBorel M) := by
  have d := actualBorel_sigma M
  refine ⟨d.1,?_,?_,?_⟩
  · intro n s A h c
    obtain ⟨r,rfl⟩ := concrete_cyl h c
    exact native_borel_cylinder n r
  · intro A a
    rw [←complement_eq]
    exact d.2.2.1 A a
  intro G A g e
  have t : IU882.Maps M M.omega (ActualBorel M) G := ⟨g.1,fun i h => g.2 ⟨i,h⟩⟩
  have q := M.ext A _ fun x => (e x).trans (roster_unites t d.1 x).symm
  rw [q]
  exact d.2.2.2 G t

theorem actual_borel (A : M.obj) : M.mem A (ActualBorel M) ↔ Borel M A := by
  refine ⟨fun a => ⟨((actualBorel_spec _).mp a).1,fun D d => ?_⟩,
    fun a => a.2 _ (native_sigma_cyl M)⟩
  exact (actualBorel_cyl_iff A).mp a D (cyl_sigma_native d) (fun n x => (tape_event n x).2 D d)

end IU851.Join
