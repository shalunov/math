import IU13BNativeMSCandidateLimit

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Skipped
variable {M E : ZFCModel.{0}}

theorem game_address_is_check (e : Inclusion M E) {π i j b : M.obj} :
    Address E (e.j π) (e.j i) (e.j j) (e.j b) ↔ Address M π i j b := by
  rw [address_iff,address_iff,←e.ordered]
  exact e.graph _ _ _

theorem game_observed_inputs_is_check (e : Inclusion M E)
    {π l r z a n : M.obj} :
    ObservedGameInputs E (e.j π) (e.j l) (e.j r) (e.j z) (e.j a) (e.j n) ↔
    ObservedGameInputs M π l r z a n := by
  have ze : e.j M.empty = E.empty := e.zero
  have on : e.j M.one = E.one := by
    change e.j (M.succ M.empty) = E.succ E.empty
    rw [e.succ,e.zero]
  have tw : e.j M.two = E.two := by
    change e.j (M.succ M.one) = E.succ E.one
    rw [e.succ,on]
  have checks {k b i x : M.obj} :
      (Address E (e.j π) (e.j i) (e.j k) (e.j b) →
        (E.mem (e.j k) (e.j x) ↔ E.mem (e.j b) (e.j a))) ↔
      (Address M π i k b → (M.mem k x ↔ M.mem b a)) :=
    imp_congr (game_address_is_check e) (iff_congr (e.mem _ _) (e.mem _ _))
  constructor
  · intro h k b kn bn
    have cs := h _ _ ((e.mem _ _).mpr kn) ((e.mem _ _).mpr bn)
    rw [←ze,←on,←tw] at cs
    exact ⟨checks.mp cs.1,checks.mp cs.2.1,checks.mp cs.2.2⟩
  · intro h k b kn bn
    obtain ⟨k,ko,rfl⟩ := (e.members _ _).mp kn
    obtain ⟨b,bo,rfl⟩ := (e.members _ _).mp bn
    have cs := h _ _ ko bo
    rw [←ze,←on,←tw]
    exact ⟨checks.mpr cs.1,checks.mpr cs.2.1,checks.mpr cs.2.2⟩

end IU13B1.NativeProjection
