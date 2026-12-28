import IU13BNativeMSObservedGameInputs
import IU13BNativeMSLegalRankArray

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_nested_real_prefix_limit {J P V : M.obj}
    (jm : M.Map J M.omega M.omega) (pm : M.Map P M.omega V)
    (sc : ∀ i, M.mem i M.omega → M.sub (M.app P i) (M.app J i))
    (agree : ∀ j, M.mem j M.omega → ∀ i, M.mem i j →
      same M (M.app J i) (M.app P i) (M.app P j)) :
    ∃ a, real M a ∧ ∀ i, M.mem i M.omega →
      same M (M.app J i) a (M.app P i) := by
  obtain ⟨a,h⟩ := M.cut M.omega (M.env P)
    (fun s => ∃ i p, M.atPair (s 1) i p ∧ M.mem (s 0) p) (by sets16410)
  change ∀ j, M.mem j a ↔ M.mem j M.omega ∧
    ∃ i p, M.atPair P i p ∧ M.mem j p at h
  refine ⟨a,(M.laws.power_spec _ _).mpr (fun j ja => ((h j).mp ja).1),fun i iw j ji => ?_⟩
  have jw := M.omega_ord.1 _ (jm.2 _ iw).1 _ ji
  constructor
  · intro ja
    obtain ⟨_,k,p,kp,jp⟩ := (h _).mp ja
    have kw := (pair_domain pm kp).1
    have jp' : M.mem j (M.app P k) := (map_at pm kp).symm ▸ jp
    rcases M.omega_ord.2.2 _ _ iw kw with rfl | ik | ki
    · exact jp'
    · exact (agree _ kw _ ik _ ji).mpr jp'
    · exact (agree _ iw _ ki _ (sc _ kw _ jp')).mp jp'
  · intro jp
    exact (h _).mpr ⟨jw,_,_,(pm.2 _ iw).2,jp⟩

theorem actual_visible_input_candidate_limit {π l r J U V X Y : M.obj}
    (grid : Grid M π) (jm : M.Map J M.omega M.omega)
    (ji : M.InjOn J M.omega)
    (um : M.Map U M.omega X) (vm : M.Map V M.omega Y)
    (us : ∀ i, M.mem i M.omega → M.sub (M.app U i) (M.app J i))
    (vs : ∀ i, M.mem i M.omega → M.sub (M.app V i) (M.app J i))
    (ua : ∀ j, M.mem j M.omega → ∀ i, M.mem i j →
      same M (M.app J i) (M.app U i) (M.app U j))
    (va : ∀ j, M.mem j M.omega → ∀ i, M.mem i j →
      same M (M.app J i) (M.app V i) (M.app V j))
    (ok : ∀ i, M.mem i M.omega →
      ObservedGameInputs M π l r (M.app U i) (M.app V i) (M.app J i)) :
    ∃ z a, real M z ∧ real M a ∧ Inputs M π l r z a ∧
      ∀ i, M.mem i M.omega →
        same M (M.app J i) z (M.app U i) ∧ same M (M.app J i) a (M.app V i) := by
  obtain ⟨z,zr,zh⟩ := actual_nested_real_prefix_limit jm um us ua
  obtain ⟨a,ar,ah⟩ := actual_nested_real_prefix_limit jm vm vs va
  refine ⟨z,a,zr,ar,(actual_inputs_iff_all_observed grid).mpr (fun n nw => ?_),
    fun i iw => ⟨zh _ iw,ah _ iw⟩⟩
  obtain ⟨i,iw,e⟩ := internal_natural_injection_cofinal jm ji nw
  have h := (observed_game_inputs_is_prefix_local (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (zh _ iw) (ah _ iw)).mpr (ok _ iw)
  exact fun k b kn bn => h _ _ (M.omega_ord.2.1 _ (jm.2 _ iw).1 _ e _ kn)
    (M.omega_ord.2.1 _ (jm.2 _ iw).1 _ e _ bn)

end IU13B1.NativeProjection
