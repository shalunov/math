import RelayBoundedSeedPullNaturalityNative
import RelayScalarCopyMapRosterNative
import RelaySeedFactorCodeNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets

variable {M : ZFCModel.{0}}

/-- Naturality uses the actual canonical scalar copies and factor arrows,
read from their internal graphs. It needs no ambient function-space stock. -/
theorem actual_scalar_code_square
    {X Y p P P' H K H' K' T U T' U' qi qk qi' qk' ni nk a a' : M.obj}
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (pX : M.mem P X) (img : M.app p P = P')
    (hX : M.sub H X) (kX : M.sub K X)
    (imH : ∀ f, M.mem f H → M.mem (M.app p f) H')
    (imK : ∀ g, M.mem g K → M.mem (M.app p g) K')
    (qm : M.Map qi H T) (qkM : M.Map qk K U)
    (qm' : M.Map qi' H' T') (qkM' : M.Map qk' K' U')
    (qo : M.Onto qi H T)
    (pulls : ∀ f, M.mem f H → ∃ g, M.mem g K ∧ SeedPullFunc M P f g)
    (am : M.Map a T U) (am' : M.Map a' T' U')
    (niM : M.Map ni T T') (nkM : M.Map nk U U')
    (old : SeedFactorCode M P qi qk a) (new : SeedFactorCode M P' qi' qk' a')
    (low : ScalarCopyGraphCode M qi qi' p ni)
    (high : ScalarCopyGraphCode M qk qk' p nk) :
    ∀ x, M.mem x T → M.app nk (M.app a x) = M.app a' (M.app ni x) := by
  refine actual_local_scalar_copy_natural (qk := qk) (qi' := qi') (qk' := qk')
    el tx ty pX img hX kX qo pulls ?_ ?_ ?_ ?_
  · intro f g fH gK pull
    exact map_at am ((old _ _).mpr ⟨f,g,(qm.2 _ fH).2,(qkM.2 _ gK).2,pull⟩)
  · intro f g fH gK pull
    exact map_at am' ((new _ _).mpr ⟨_,_,(qm'.2 _ (imH _ fH)).2,
      (qkM'.2 _ (imK _ gK)).2,pull⟩)
  · intro f fH
    exact map_at niM ((low _ _).mpr ⟨f,_,(qm.2 _ fH).2,
      (el.1.2 _ (hX _ fH)).2,(qm'.2 _ (imH _ fH)).2⟩)
  · intro g gK
    exact map_at nkM ((high _ _).mpr ⟨g,_,(qkM.2 _ gK).2,
      (el.1.2 _ (kX _ gK)).2,(qkM'.2 _ (imK _ gK)).2⟩)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
