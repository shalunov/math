import IU13B1Generate
import IU13B1Sizes

/-! The checked image of a ground ultrafilter is a filter base. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}} {k U d A B I R : M.obj}

variable {E : ZFCModel.{u}} (e : Inclusion M E)

theorem sub_image (h : M.sub A B) : E.sub (e.j A) (e.j B) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp hz
  exact (e.mem _ _).mpr (h _ hx)

theorem trans_image (h : M.isTrans A) : E.isTrans (e.j A) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp hz
  exact sub_image e (h _ hx)

theorem ord_image (h : M.Ordinal k) : E.Ordinal (e.j k) := by
  refine ⟨trans_image e h.1,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp hz
    exact trans_image e (h.2.1 _ hx)
  · intro x y hx hy
    obtain ⟨s,hs,rfl⟩ := (e.members _ _).mp hx
    obtain ⟨t,ht,rfl⟩ := (e.members _ _).mp hy
    exact (h.2.2 _ _ hs ht).imp (congrArg e.j) (Or.imp (e.mem _ _).mpr (e.mem _ _).mpr)

theorem base_image (h : Base M k U) : Base E (e.j k) (e.j U) := by
  obtain ⟨X,hX⟩ := h.nonempty
  refine ⟨⟨_,(e.mem _ _).mpr hX⟩,?_,?_,?_⟩
  · intro Z hz
    obtain ⟨Y,hy,rfl⟩ := (e.members _ _).mp hz
    exact sub_image e (h.sets _ hy)
  · intro Z hz z
    obtain ⟨Y,hy,rfl⟩ := (e.members _ _).mp hz
    obtain ⟨v,hv,_⟩ := h.free Y hy M.empty
    rcases Classical.em (e.j v = z) with p|p
    · obtain ⟨t,ht,n⟩ := h.free Y hy v
      exact ⟨_,(e.mem _ _).mpr ht,fun q => n (e.inj _ _ (q.trans p.symm))⟩
    · exact ⟨_,(e.mem _ _).mpr hv,p⟩
  · intro Y Z hy hz
    obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp hy
    obtain ⟨b,hb,rfl⟩ := (e.members _ _).mp hz
    obtain ⟨T,ht,p,q⟩ := h.inter a b ha hb
    exact ⟨_,(e.mem _ _).mpr ht,sub_image e p,sub_image e q⟩

end IU13B1.Large
