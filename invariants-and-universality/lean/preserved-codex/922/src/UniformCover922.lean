import RelativeCover922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922


namespace RealTests
open JPCube.Effective (Ar Fn RealVar)
open Computable
open IU923 (tape_fn tape_surj)
open Encodable (encode)
open TypicalConstantSelection (decodeD decodeD_encode pr_decodeD)

noncomputable section

open Compact (paths represents)
open TypicalConstantSelection (Tree Duo Rules Allowed Viable InTree RankIndex)

def compactCode (x : X) (U : Set X) :=
  (∃ B, RelTree x B ∧ Trim B ∧ Bounded B ∧ (paths B).Nonempty ∧ paths B ⊆ U) ∧
  ∀ y ∈ U, roof x U y

theorem field_compact_code {P : Set (W × X)} (h : TypicalConstantSelection.LightfaceDelta11 P)
    (w : W) : compactCode (flat w) (Prod.mk w ⁻¹' P) ↔ compactGood P w := by
  have d : delta (fun x y => (array x,y) ∈ P) := ⟨field_read h.1,field_read h.2⟩
  have f := (relative_compact_test d (flat w)).symm
  rw [array_flat] at f
  exact f

theorem relative_compact_analytic {P : Set (W × X)}
    (h : TypicalConstantSelection.LightfaceDelta11 P) :
    analytic {w | ¬compactCode (flat w) (Prod.mk w ⁻¹' P)} := by
  simp only [field_compact_code h]
  exact compact_analytic h

theorem uniform_compact_code :
    ∃ t, coIndex {e | Valid e ∧
      ∀ w, compactCode (flat w) (Prod.mk w ⁻¹' field e)} t := by
  obtain ⟨t,h,g⟩ := compact_code
  refine ⟨t,h,fun e => Iff.trans (not_congr ?_) (g e)⟩
  exact and_congr_right fun v => forall_congr' fun _ => field_compact_code (field_light_of_valid v) _

end
end RealTests
end IU922
