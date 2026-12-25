import IU211SmallGroup

/-! Joint actions in the pointwise topology of Least-Supports.tex §2.1.1. -/
open Set Function Filter Topology TopologicalSpace
open InvariantsUniversality.RowPermutation
noncomputable section
namespace InvariantsUniversality.RowCore
variable {κ : Type*}

theorem continuous_act (part : ℕ → κ) :
    Continuous (fun p : G part × Ω => act (permOf p.1) p.2) :=
  continuous_pi fun i => continuous_at_index (f := fun p : G part × Ω => p.2) (g := fun p => p.1.val.1 i) continuous_snd
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst).fst)

end InvariantsUniversality.RowCore
