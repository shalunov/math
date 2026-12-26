import IU1772Relative
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


open Cardinal Order EastonGround EastonBV SparseSpectrum MixedSupport MixedSupport.Gate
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
      ∀ (M : ZFSet.{u}) (h : Contains (ProductOrder d) M) (b : GroundZF M),
        (∀ D L (a : Hyp M D L), Program (stage h) b D L a) ∧
        ∀ (G : Set (stage h).forcing.Conditions) (g : Generic (stage h).forcing G),
          Actual (stage h) g ∧ NamedAt A S (stage h) g ∧
          (∀ i, Gap (ProductOrder d) (stage h) g (A.ν i)) ∧ Semantics (stage h) b g ∧
          ∀ i, ¬ PowerSize (extension (stage h).forcing G) (ord (A.ν i).ord)
            (ord (succ (succ (A.ν i))).ord) :=
  uni_val_mixed_interpretation gch hκ ν reg below cof first space S
#check uni_val_mixed_interpretation
#print GroundZF
#print Separation
#print Hyp
#print Program
#print Match
#print Semantics
#print Display
#print InfinitePart
#print SingularPart
#print CodedMinimum
#print Minimum
#print Covers
#print Hosts
#print Answered
#print Guest
#print Host
#print Embedding
#print Initial
#print Cof
#print PowerSize
#print Scale
#print Gapped
#print Ground.Gap
#check Ground.no_checked_jump
#check Ground.product_gap
#check Ground.uni_val_mixed_ground
#check Stage.read_formula
#check forcing_truth
#check separate_name
#check power_names
#check generic_space
#check Code.all_families
#check initial_preserved
#check cofinality_preserved
#print Height
#print Forbidden
#print Preserves
#check target_iff
#check forced_display
#check incompatible_power
#check display_matches
#check coded_minimum
#print axioms display_matches
#print axioms uni_val_mixed_interpretation
end MixedBV.Ground.Relative
end
