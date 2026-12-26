import IU1636NamedTensor
open IU.Model1636 IU.Model1636.Steps EastonGround IU1645
section
variable {g : IU1635.Gates theta nu} (F : Table g.Full) (e : Roster)
local notation "A" => PosetRO (Pair F e)
#check (∃ H : TensorName A (Fin 2) lam, H.Laws ⊤ ∧
  ∀ p : A, ⊥ < p → ∀ T : TensorName A (Fin 2) lam, T.Laws p →
    ∃ q : A, ⊥ < q ∧ q ≤ p ∧ T.embeds H q)
end
