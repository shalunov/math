import J821Paste
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

/-- §8.2.1, InvariantChoice.tex, inv:l:select. Both graphs and their
bit-open banks, including the exceptional covers and dense requirements,
are objects of this same arbitrary model. -/
theorem printed_local_selection_821 (M : Model.{u}) (ad : AD M)
    (R : M.obj) (typed : Typed M R) (total : Total M R) :
    MeasurePart M R ∧ CategoryPart M R :=
  ⟨printed_local_selection_measure_821 M ad R typed total,
   printed_local_selection_category_821 M ad R typed total⟩

end IU821FO

#check (IU821FO.printed_local_selection_821 : ∀ M : IU823FO.Model, IU821FO.Printed M)
#print axioms IU821FO.printed_local_selection_821
