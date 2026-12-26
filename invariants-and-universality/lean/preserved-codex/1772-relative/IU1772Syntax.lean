import IU1772Family
/-! The same finite syntax works before and after forcing. The change-of-model equations are judgmental equalities on syntax, with no satisfaction or absoluteness premise. -/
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


def vars (N : ZFSet.{u}) : Env N (Nat → ZFSet.{u}) := ⟨Params N,id⟩

def arg (N : ZFSet.{u}) (i : Nat) : Slot (vars N) (fun v => v i) :=
  ⟨i,fun _ h => ⟨rfl,h i⟩⟩

variable {N : ZFSet.{u}} (U : Space N) {N' : ZFSet.{u}} (W : Space N')
def productCode := (Test.prod U (arg N 1) (arg N 2) (arg N 0)).code
def funcCode := (Test.func U (arg N 1) (arg N 2) (arg N 0)).code
def hostsCode (k : Kind) := (Test.Hosts U k (arg N 1) (arg N 2) (arg N 0)).code
def coversCode (k : Kind) := (Test.Covers U k (arg N 1) (arg N 2) (arg N 0)).code
def minCode (k : Kind) := (Test.Minimum U k (arg N 0) (arg N 1)).code

theorem product_code : productCode U = productCode W := rfl
theorem func_code : funcCode U = funcCode W := rfl
theorem hosts_code (k : Kind) : hostsCode U k = hostsCode W k := by cases k <;> rfl
theorem covers_code (k : Kind) : coversCode U k = coversCode W k := by cases k <;> rfl
theorem min_code (k : Kind) : minCode U k = minCode W k := by cases k <;> rfl

variable {v : Nat → ZFSet.{u}}
include W
theorem product_spec (hv : Params N' v) :
    Holds N' v (productCode U) ↔ v 0 ∈ prod (v 1) (v 2) := by
  rw [product_code U W]
  exact (Test.prod W (arg N' 1) (arg N' 2) (arg N' 0)).sound v hv

theorem func_spec (hv : Params N' v) :
    Holds N' v (funcCode U) ↔ IsFunc (v 1) (v 2) (v 0) := by
  rw [func_code U W]
  exact (Test.func W (arg N' 1) (arg N' 2) (arg N' 0)).sound v hv

theorem hosts_spec (k : Kind) (hv : Params N' v) :
    Holds N' v (hostsCode U k) ↔ Hosts N' k (v 1) (v 2) (v 0) := by
  rw [hosts_code U W]
  exact (Test.Hosts W k (arg N' 1) (arg N' 2) (arg N' 0)).sound v hv

theorem covers_spec (k : Kind) (hv : Params N' v) :
    Holds N' v (coversCode U k) ↔ Covers N' k (v 1) (v 2) (v 0) := by
  rw [covers_code U W]
  exact (Test.Covers W k (arg N' 1) (arg N' 2) (arg N' 0)).sound v hv

theorem min_spec (k : Kind) (hv : Params N' v) :
    Holds N' v (minCode U k) ↔ Minimum N' k (v 0) (v 1) := by
  rw [min_code U W]
  exact (Test.Minimum W k (arg N' 0) (arg N' 1)).sound v hv

end MixedBV.Ground.Relative
end
