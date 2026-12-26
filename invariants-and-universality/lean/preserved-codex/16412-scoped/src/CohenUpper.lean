import CohenHosts
import CohenTables

/-! Upper bound and attainment for groups in any guest class. -/

set_option autoImplicit false
set_option warningAsError true

universe u
namespace InvariantsUniversality.CohenSpectrum
open Cardinal

variable {K a : Cardinal.{u}} {C : GuestClass.{u}}

/-- Enumerate the published multiplication-table representatives, then
pad each representative once. Every host has the requested cardinal K. -/
theorem table_upper (ha : ℵ₀ ≤ a) (hak : a ≤ K) :
    ∃ q ≤ 2 ^ a, HostCount C a K q := by
  obtain ⟨I,H,g,hI,hH,hcov⟩ := tableCover ha
  let _ := g
  exact ⟨#I, hI, padHosts H (ha.trans hak) (fun i => (hH i).trans hak) hcov⟩

/-- No default value of an empty infimum can enter the spectrum. -/
theorem least_groupNumber (ha : ℵ₀ ≤ a) (hak : a ≤ K) :
    IsLeast {q | HostCount C a K q} (groupNumber C a K) := by
  obtain ⟨q,_,hq⟩ := table_upper (C := C) ha hak
  exact ⟨csInf_mem (show {r | HostCount C a K r}.Nonempty from ⟨q,hq⟩),
    fun _ h => csInf_le (OrderBot.bddBelow _) h⟩

end InvariantsUniversality.CohenSpectrum
