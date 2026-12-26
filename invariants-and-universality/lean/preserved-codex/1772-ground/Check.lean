import IU1772Genuine
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1350000
noncomputable section
universe u
namespace MixedBV.Ground
open IUActualGroundForcing
variable {P : Type u} [Preorder P]

open Cardinal Order EastonGround EastonBV EastonBV.Name
open SparseSpectrum MixedSupport MixedSupport.Gate Internal
open scoped Classical
variable {κ : Cardinal.{u}}
example
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (hκ : κ.IsSingular) (ν : Index κ → Cardinal.{u})
    (reg : ∀ i, (ν i).IsRegular) (below : ∀ i, ν i < κ)
    (cof : ∀ b < κ, ∃ i, b < ν i)
    (first : ∀ i, (∀ j, i ≤ j) → κ.ord.cof < ν i)
    (space : Spacing ν) (S : Set (Index κ)) :
    ∃ A : GroundScale κ 0, A.ν = ν ∧ ∃ d, OnSites A S gch d ∧
      PrintedDisplays A S d ∧ Details A S d ∧ GateConclusions A S gch d ∧
      Simultaneous A S gch d ∧ OriginalSources A S gch d ∧ InternalDisplays A S d ∧
      ∀ (M : ZFSet.{u}) (h : Contains (ProductOrder d) M), ModelsGround M →
        ∀ (G : Set (stage h).forcing.Conditions) (hG : Generic (stage h).forcing G),
          Actual (stage h) hG ∧ NamedAt A S (stage h) hG ∧
            ∀ i, Gap (ProductOrder d) (stage h) hG (A.ν i) :=
  uni_val_mixed_ground gch hκ ν reg below cof first space S
end MixedBV.Ground
end
#check MixedBV.Ground.uni_val_mixed_ground
#print MixedBV.Ground.Coding
#print MixedBV.Ground.Stage
#print MixedBV.Ground.Contains
#print MixedBV.Ground.Actual
#print MixedBV.Ground.NamedAt
#print MixedBV.Ground.Gap
#print MixedBV.Ground.HasPowerLower
#print MixedBV.Ground.PowerObject
#print MixedBV.Ground.Injects
#print MixedBV.Ground.Stage.Represents
#print MixedBV.Ground.Stage.LocalName
#print MixedBV.Ground.Stage.Domain
#print MixedBV.Ground.Stage.sat
#print MixedBV.Internal.Model
#print IUActualGroundForcing.Generic
#print IUActualGroundForcing.extension
#print axioms MixedBV.uni_val_mixed_internal
#print axioms IUActualGroundForcing.ground_atomic_eq
#print axioms IUActualGroundForcing.ground_atomic_mem
#print axioms IUActualGroundForcing.extension_transitive
#print axioms IUActualGroundForcing.ground_subset_extension
#print axioms IUActualGroundForcing.filterSet_mem_extension
#print axioms MixedBV.Ground.Coding.tag_mem
#print axioms MixedBV.Ground.Coding.pair_iff
#print axioms MixedBV.Ground.Stage.le
#print axioms MixedBV.Ground.Stage.mem_groundSet
#print axioms MixedBV.Ground.Stage.meets
#print axioms MixedBV.Ground.Stage.dense_le
#print axioms MixedBV.Ground.Stage.below_two
#print axioms MixedBV.Ground.Stage.mem_decode
#print axioms MixedBV.Ground.Stage.sub_decode
#print axioms MixedBV.Ground.Stage.mem_step
#print axioms MixedBV.Ground.Stage.sub_step
#print axioms MixedBV.Ground.Stage.eq_step
#print axioms MixedBV.Ground.Stage.mem_step_iff
#print axioms MixedBV.Ground.Stage.true_eq
#print axioms MixedBV.Ground.Stage.true_mem
#print axioms MixedBV.Ground.Stage.hereditary
#print axioms MixedBV.Ground.Stage.entry_encode
#print axioms MixedBV.Ground.Stage.decode_encode
#print axioms MixedBV.Ground.Stage.mk_mem
#print axioms MixedBV.Ground.Stage.encode_check
#print axioms MixedBV.Ground.Stage.decode_check
#print axioms MixedBV.Ground.Stage.eval_encode
#print axioms MixedBV.Ground.Stage.rep_of_code
#print axioms MixedBV.Ground.Stage.rep_iff
#print axioms MixedBV.Ground.Stage.Represents.inside
#print axioms MixedBV.Ground.Stage.rep_check
#print axioms MixedBV.Ground.Stage.point_congr
#print axioms MixedBV.Ground.Stage.rep_eq
#print axioms MixedBV.Ground.Stage.rep_mem
#print axioms MixedBV.Ground.Stage.rep_subset
#print axioms MixedBV.Ground.Stage.rep_congr
#print axioms MixedBV.Ground.Stage.power_members
#print axioms MixedBV.Ground.Stage.power_sound
#print axioms MixedBV.Ground.Stage.ordinal_elements
#print axioms MixedBV.Ground.Stage.bits_inj
#print axioms MixedBV.Ground.Stage.separated_bound
#print axioms MixedBV.Ground.Stage.missing_at_site
#print axioms MixedBV.Ground.Stage.no_small_model
#print axioms MixedBV.Ground.Stage.no_extension_model
#print axioms MixedBV.Ground.Stage.read_rep
#print axioms MixedBV.Ground.Stage.read_in
#print axioms MixedBV.Ground.Stage.read_eq
#print axioms MixedBV.Ground.Stage.read_mem
#print axioms MixedBV.Ground.Stage.read_surj
#print axioms MixedBV.Ground.Stage.read_unordered
#print axioms MixedBV.Ground.Stage.read_ordered
#print axioms MixedBV.Ground.Stage.read_term
#print axioms MixedBV.Ground.Stage.read_formula
#print axioms MixedBV.Ground.Stage.twins_entry
#print axioms MixedBV.Ground.Stage.twins_hereditary
#print axioms MixedBV.Ground.Stage.twins_val
#print axioms MixedBV.Ground.Stage.twins_eq
#print axioms MixedBV.Ground.Stage.rep_double
#print axioms MixedBV.Ground.Stage.rep_pair
#print axioms MixedBV.Ground.Stage.edge_iff
#print axioms MixedBV.Ground.listed
#print axioms MixedBV.Ground.listed_inj
#print axioms MixedBV.Ground.listed_lt
#print axioms MixedBV.Ground.list_function
#print axioms MixedBV.Ground.cardinal_bound
#print axioms MixedBV.Ground.cof_bound
#print axioms MixedBV.Ground.power_bound
#print axioms MixedBV.Ground.no_checked_jump
#print axioms MixedBV.Ground.standard_carrier
#print axioms MixedBV.Ground.Contains.ordinal
#print axioms MixedBV.Ground.product_order
#print axioms MixedBV.Ground.site_small
#print axioms MixedBV.Ground.product_separated
#print axioms MixedBV.Ground.product_gap
#print axioms MixedBV.Ground.actual
#print axioms MixedBV.Ground.namedAt
#print axioms MixedBV.Ground.uni_val_mixed_ground
