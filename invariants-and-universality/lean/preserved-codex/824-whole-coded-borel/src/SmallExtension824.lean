import OrderType824
import IU11121Model

/-! Discard the extra constants in the given ZFC model, or supply them
using the given internal choice law. The extension embedding is exactly
the interpretation of checked names. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4200
open IU16410 IU16410.CohenRealization IU11121.Forcing IU11121.Extension
namespace Brief824.Degree
universe u

theorem zf_of_zfc {M : Sets.{u}} (h : M.ZFC) : ZF M :=
  ⟨h.ext,h.empty_spec,h.pair_spec,h.union_spec,h.power_spec,h.infinity,
    h.foundation,h.separation,h.replacement,h.application⟩

theorem basic_of_zf_choice {M : Sets.{0}} (h : ZF M) (z : Relative.choice M) : Basic M := by
  have f : Weak.Fragment M :=
    ⟨⟨h.ext,h.pair_spec,h.application⟩,h.empty_spec,h.union_spec,h.foundation,
      h.separation,h.replacement⟩
  exact ⟨f,h.power_spec,h.infinity,Weak.weak_omega_card f h.omega_ord h.infinity,z⟩

theorem expand_zf {M : Sets.{0}} (h : ZF M) (z : Relative.choice M) :
    ∃ a b k, (expand M a b k).ZFC :=
  zfc_expansion (basic_of_zf_choice h z)

noncomputable def forcing_inner {V : ZFCModel.{0}} {R : IU11121.Forcing.Order V.toSets}
    (A : Presentation R) {G : Set V.obj} (g : Generic R G) :
    Inner V.toSets (extension A g).toSets where
  inside := zf_of_zfc V.laws
  outside := zf_of_zfc (extension A g).laws
  i := check A g
  mem := old_iff A g
  back := by
    intro a t u
    obtain ⟨x,_,i⟩ := (old_members A g a t).mp u
    exact ⟨x,i⟩

end Brief824.Degree
