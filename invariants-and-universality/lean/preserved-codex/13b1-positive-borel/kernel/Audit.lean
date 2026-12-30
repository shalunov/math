import IU13BMountPolicyCodePositiveBorel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410 IU13B1.Large IU13B.ModelBT
#check (IU13B1.positive_borel : IU13B1.Large.Printed)
#check (IU13B1.positive_borel :
    (∃ M : ZFCModel.{0}, ∃ δ κ, Woodin M δ ∧ M.mem δ κ ∧ IU13B1.Large.Measurable M κ) →
      ∃ E : ZFCModel.{0}, CantorBT E ∧ ∃ L : Line E, L.Valid ∧
        ∃ t b, (∀ U, E.mem U t ↔ L.Open U) ∧ Generated E L.X t b ∧
          BT E L.X t b ∧ L.KernelBT t b ∧ L.TotalBT b)
#print IU13B1.Large.Premise
#print IU13B1.Large.Printed
#print IU16410.Consistent
#print IU13B.ModelBT.Conclusion
#print IU13B.ModelBT.CantorBT
#print IU13B.ModelBT.BT
#print IU13B.ModelBT.Sections
#print IU13B.ModelBT.Tests
#print IU13B.ModelBT.Line.RealBT
#print IU13B.ModelBT.Line.KernelBT
#print IU13B.ModelBT.Line.TotalBT
#print axioms IU13B1.positive_borel
