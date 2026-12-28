import IU13BNativeActualOrdinalPair

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B2.Dyadic IU13B2.Dyadic.InternalTree.Rise

namespace IU13B1.NativeProjection

theorem retained_ordinal_alphabet {E : ZFCModel.{0}} {δ κ : E.obj}
    (h : E.mem E.omegaTwo δ) (dk : E.mem δ κ) (k : IU13B1.Large.Measurable E κ) :
    E.sub E.omegaOne κ := by
  have two : E.mem E.omegaTwo κ := k.1.1.1 _ dk _ h
  have one : E.mem E.omegaOne κ := k.1.1.1 _ two _ E.laws.omegaTwo_spec.2.1
  exact k.1.1.1 _ one

end IU13B1.NativeProjection
