import IU13BWordUpMaps
import RelayGStarTypedNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom

namespace IU13B1.NativeGstar
variable {M E : ZFCModel.{0}}

def GroundLowerOffer (M : ZFCModel.{0})
    (H ρ Word TypeRow R i w b v α : M.obj) : Prop :=
  M.atPair H v α ∧ ∃ u t s,
    M.atPair ρ v u ∧ M.atPair Word u w ∧ M.atPair TypeRow u t ∧
    s = M.ordered i t ∧ M.atPair R s b

/-- A single ground promise is cut from actual cofinal old offers.
Its rank/word conditions refer to the literal ρ-move, not other
witnesses picked later in the collapse. -/
theorem actual_ground_lower_offer_cut (δ H ρ Word TypeRow R i w b : M.obj)
    (cofinal : ∀ β, M.mem β δ → ∃ v α, M.mem v δ ∧ M.mem α δ ∧ M.mem β α ∧
      GroundLowerOffer M H ρ Word TypeRow R i w b v α) :
    ∃ C, M.Rel δ δ C (GroundLowerOffer M H ρ Word TypeRow R i w b) ∧
      ∀ β, M.mem β δ → ∃ α v, M.mem α δ ∧ M.mem β α ∧ M.mem v δ ∧ M.atPair C v α := by
  obtain ⟨C,cr⟩ := M.relate δ δ
    (push H (push ρ (push Word (push TypeRow (push R (push i (push w (M.env b))))))))
    (fun e => GroundLowerOffer M (e 2) (e 3) (e 4) (e 5) (e 6) (e 7)
      (e 8) (e 9) (e 0) (e 1))
    (by unfold GroundLowerOffer; sets16410)
  refine ⟨C,cr,?_⟩
  intro β hb
  obtain ⟨v,α,vd,αd,lt,h⟩ := cofinal β hb
  exact ⟨α,v,αd,lt,vd,(cr.2 _ _ vd αd).mpr h⟩

/-- For offers used by the first-crossing receiver, the typed payload
is forced by the same actual chosen ρ-move. This does not claim that
this move passes the original history-dependent legality test. -/
theorem actual_ground_lower_offer_typed
    (e : Inclusion M E) {δ H ρ D Word W TypeRow Types R i w b C : M.obj}
    (rho : M.Map ρ δ D) (word : M.Map Word D W) (row : M.Map TypeRow D Types)
    (read : M.Rel δ δ C (GroundLowerOffer M H ρ Word TypeRow R i w b))
    {v α u : E.obj} (vc : E.atPair (e.j C) v α)
    (vu : E.atPair (e.j ρ) v u) :
    E.app (e.j Word) u = e.j w ∧
    E.atPair (e.j R) (E.ordered (e.j i) (E.app (e.j TypeRow) u)) (e.j b) := by
  obtain ⟨c,cc,ce⟩ := (e.members _ _).mp vc
  obtain ⟨r,s,rd,sd,re⟩ := read.1 _ cc
  rw [re,e.ordered] at ce
  obtain ⟨rv,sa⟩ := ordered_inj (M := E) ce
  have rs : M.atPair C r s := by change M.mem (M.ordered r s) C; rw [← re]; exact cc
  obtain ⟨_,t,k,_,rt,tw,tk,rfl,kr⟩ := (read.2 _ _ rd sd).mp rs
  have rho' := IU13B.ModelBT.Wadge.Projective.map_image e rho
  have word' := IU13B.ModelBT.Wadge.Projective.map_image e word
  have row' := IU13B.ModelBT.Wadge.Projective.map_image e row
  have uEq : e.j t = u :=
    (map_at rho' (rv ▸ (e.graph _ _ _).mpr rt)).symm.trans (map_at rho' vu)
  have wt := map_at word' ((e.graph _ _ _).mpr tw)
  have kt := (map_at row' ((e.graph _ _ _).mpr tk)).symm
  have rr := (e.graph _ _ _).mpr kr
  rw [e.ordered,kt,uEq] at rr
  exact ⟨uEq ▸ wt,rr⟩

end IU13B1.NativeGstar
