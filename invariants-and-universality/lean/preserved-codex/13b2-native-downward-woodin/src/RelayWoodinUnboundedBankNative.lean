import RelayWoodinTypeBankMountNative
import IU13BWStrong

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Reflection

namespace IU13B2.Dyadic.InternalTree.Loom

/-- The single actual rank-indexed type bank admits arbitrarily high
critical points, in any genuine internal club. This is the
unbounded-strength ingredient of Neeman 3.22 for the given coded language
and truth stock, not the yet-separate realization of stretched types. -/
theorem woodin_unbounded_strength_for_type_bank
    {V : ZFCModel.{0}} {δ : V.obj} (wood : Woodin V δ) :
    ∃ W, levels V δ W ∧
      ∀ I Codes L S a P, V.sub I δ → V.sub Codes (V.app W δ) →
        V.Map L I (V.power Codes) → V.Product Codes I P →
        ∃ B H, V.Map B I (V.power Codes) ∧ V.sub H (V.app W δ) ∧
          (∀ i, V.mem i I → typeTruth V (V.app L i) S a (V.app B i)) ∧
          (∀ c i, V.mem (V.ordered c i) H ↔
            V.mem i I ∧ V.mem c (V.app L i) ∧ V.mem (V.ordered c a) S) ∧
          ∀ C, clubAt V δ C → ∀ β, V.mem β δ →
            ∃ κ, V.mem κ δ ∧ V.Card κ ∧ V.mem V.omega κ ∧
              V.mem β κ ∧ V.mem κ C ∧ StrongBelow V δ H κ := by
  obtain ⟨W,h,j⟩ := woodin_type_bank_at_ordinal_indices wood
  refine ⟨W,h,?_⟩
  intro I Codes L S a P subI subCodes m prod
  obtain ⟨B,H,_,mB,hH,typ,read,_,_,_,_⟩ :=
    j I Codes L S a P subI subCodes m prod
  refine ⟨B,H,mB,hH,typ,read,?_⟩
  intro C c β hb
  exact wood.on_club h hH c hb

end IU13B2.Dyadic.InternalTree.Loom
