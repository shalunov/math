import RelayInternalMostowskiNative
import RelayBranchCopyWFNative
import IU13BWordUpMaps

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
open IU13B.ModelBT.Wadge.Projective (map_image app_image)

namespace IU13B1.NativeProjection
variable {M E : ZFCModel.{0}} (e : Inclusion M E)

/-- Transport well-foundedness of any ground represented set relation,
not only countable or externally well-founded trees. The ground
recursion into membership need not be injective or extensional. -/
theorem well_founded_check_image {U R : M.obj} (wf : InternallyWellFounded M U R) :
    InternallyWellFounded E (e.j U) (e.j R) := by
  by_contra bad
  obtain ⟨D,s,sub,sm,sd⟩ := internal_descending_sequence bad
  obtain ⟨C,G,cp,_⟩ := actual_internal_collapse_total wf
  have gm := cp.2.1.map
  have gm' := map_image e gm
  have down {u v : E.obj} (hu : E.mem u (e.j U)) (hv : E.mem v (e.j U))
      (r : E.atPair (e.j R) u v) :
      E.mem (E.app (e.j G) u) (E.app (e.j G) v) := by
    obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp hu
    obtain ⟨b,hb,rfl⟩ := (e.members _ _).mp hv
    rw [app_image e gm ha,app_image e gm hb,e.mem]
    exact (cp.2.2.2 _ _ (gm.2 _ hb).2 _).mpr ⟨a,ha,(e.graph _ _ _).mp r,(gm.2 _ ha).2⟩
  obtain ⟨H,hr⟩ := E.relate E.omega (e.j C) (push s (E.env (e.j G)))
    (fun r => ∃ u, E.atPair (r 2) (r 0) u ∧ E.atPair (r 3) u (r 1)) (by sets16410)
  change E.Rel E.omega (e.j C) H (fun n a => ∃ u, E.atPair s n u ∧ E.atPair (e.j G) u a) at hr
  have ev n y (hn : E.mem n E.omega) (h : ∃ u, E.atPair s n u ∧ E.atPair (e.j G) u y) :
      y = E.app (e.j G) (E.app s n) := by
    obtain ⟨u,su,ug⟩ := h
    rw [←map_at sm su] at ug
    exact (map_at gm' ug).symm
  obtain ⟨hm,h⟩ := hr.map (by
    intro n hn
    have g := gm'.2 _ (sub _ (sm.2 _ hn).1)
    exact ⟨_,g.1,⟨_,(sm.2 _ hn).2,g.2⟩,fun y _ p => ev n y hn p⟩)
  apply model_no_membership_descent hm
  intro n hn
  have ns := E.laws.infinity.1.2 _ hn
  rw [ev _ _ ns (h _ ns),ev _ _ hn (h _ hn)]
  exact down (sub _ (sm.2 _ ns).1) (sub _ (sm.2 _ hn).1) (sd _ hn)

end IU13B1.NativeProjection

