import IU13BNativeLiftedOrdinalProjection
import IU13BRankUp

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
open IU13B.ModelBT.Wadge.Projective (map_image)
open IU13B1.Large (sub_image)

namespace IU13B1.NativeProjection
variable {M E : ZFCModel.{0}} (e : Inclusion M E)

theorem branch_check_up {d x : M.obj} (h : branch M M.omega d x) :
    branch E E.omega (e.j d) (e.j x) := by
  obtain ⟨b,bm,h⟩ := h
  refine ⟨e.j b,e.natural ▸ map_image e bm,?_⟩
  intro n hn
  obtain ⟨m,hm,rfl⟩ := (e.members M.omega _).mp (e.natural.symm ▸ hn)
  obtain ⟨s,i,sm,sb,di,ix⟩ := h _ hm
  exact ⟨e.j s,e.j i,e.natural ▸ map_image e sm,sub_image e sb,
    (e.graph _ _ _).mpr di,(e.mem _ _).mpr ix⟩

/-- The exact tree code, and not a replacement tree on old reals,
has the same existential Baire-branch truth after inclusion. -/
theorem branch_check_iff {F d x : M.obj} (w : words M F) (m : M.Map d F M.omega)
    (i : M.InjOn d F) (xr : real M x) (v : valid M F d x) :
    branch E E.omega (e.j d) (e.j x) ↔ branch M M.omega d x := by
  refine ⟨?_,branch_check_up e⟩
  intro h
  apply Classical.byContradiction
  intro no
  obtain ⟨W,wf⟩ := tree_set M F d
  exact no_new_branch e w m i wf ((wf _).mpr ⟨xr,v,no⟩) (words_check e w) h

end IU13B1.NativeProjection
