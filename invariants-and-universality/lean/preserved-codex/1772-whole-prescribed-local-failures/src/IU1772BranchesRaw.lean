import IU1772BranchesCheck
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Branches
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def total (W : Space M) (cm : C ∈ M) : InternalForcing M :=
  ⟨W.down,C,prod C C,cm,W.prod cm cm,fun _ h => h,
    fun p => pair_mem_prod.mpr ⟨p.property,p.property⟩,
    fun {p _ r} _ _ => pair_mem_prod.mpr ⟨p.property,r.property⟩⟩

open Classical in
def check (W : Space M) (C x : ZFSet.{u}) :=
  if h : C ∈ M then checkName (total W h) x else ∅

open Classical in
def genName (W : Space M) (C : ZFSet.{u}) :=
  if h : C ∈ M then genericName (total W h) else ∅

theorem check_mem (W : Space M) (B : GroundZF M) (cm : C ∈ M) (xm : x ∈ M) :
    check W C x ∈ M := by
  rw [check,dite_eq_left cm]
  exact checkName_mem (total W cm) (B.basic.checkFragment (total W cm)) xm

theorem gen_mem (W : Space M) (B : GroundZF M) (cm : C ∈ M) : genName W C ∈ M := by
  rw [genName,dite_eq_left cm]
  exact genericName_mem (total W cm) (B.basic.checkFragment (total W cm))

theorem check_eq (W : Space M) (B : GroundZF M) (P : InternalForcing M) (xm : x ∈ M) :
    check W P.carrier x = checkName P x := by
  rw [check,dite_eq_left P.carrier_mem]
  exact (checked P B xm).mp ((checked (total W P.carrier_mem) B xm).mpr rfl)

theorem gen_eq (W : Space M) (B : GroundZF M) (P : InternalForcing M) :
    genName W P.carrier = genericName P := by
  have k := gen_mem W B P.carrier_mem
  refine (filter P B k).mp ((filter (total W P.carrier_mem) B k).mpr ?_)
  exact dite_eq_left P.carrier_mem
end MixedBV.Ground.Relative.Native.Signed.Fusion.Branches
end
