import I8111Read

/-! One inner ZFC model decides the entire coded family. The two strategy transfers are applied to those very rows. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2200000
set_option maxRecDepth 4700


theorem decide_borel_sections (M : Model.{u}) (dc : DC M) (F : M.obj)
    (b : BorelIncidence M F) (t : Sections M F) : ∀ k a, Decided M F k a := by
  obtain ⟨p,G,H,s,A,u,K,J,h,_,_,f⟩ := IU8111DC.board_family_in_relative_model M dc F b t
  intro k a
  obtain ⟨W,w⟩ := board_exists M F k a
  obtain ⟨n,U,_,_,_,r,_,transfer⟩ := f k a W w
  have d := IU8111DC.TreeGame.Challenge.coded_board_determined h.zfc.2 r
  exact board_decided w (d.imp (transfer True) (transfer False))

/-- A blocking strategy would put the whole union above its own code under
the enlarged cap, by the finite ban count. The escape player therefore wins
at each grid point having the required slack. -/
theorem escape_below (M : Model.{u}) (dc : DC M) (F : M.obj)
    (b : BorelIncidence M F) (t : Sections M F) (k a : N M)
    (excess : ¬ OuterCap M F k (S a)) : ∃ s, Inside s ∧ Escapes M F k a s := by
  rcases decide_borel_sections M dc F b t k a with ⟨s,h,g⟩|e
  · exact (excess (block_gives_cover h g)).elim
  exact e

/-- The strategy bank refutes admissible exhaustions simultaneously. The
strict upper-cut implication needs no positivity hypothesis on the infimum. -/
theorem cone_content_internal_dc_lower (M : Model.{u}) (dc : DC M) (F : M.obj)
    (b : BorelIncidence M F) (t : Sections M F) :
    ∃ c : Real M, ∀ d, TLe c d → ∀ k a, Content M F d k a → Delta M F k a := by
  obtain ⟨c,h⟩ := lower_cut (dc_choice dc) F (decide_borel_sections M dc F b t)
  exact ⟨c,fun d l k a v => h d l k a ((content_iff F d k a).mp v)⟩

theorem cone_content_dc (M : Model.{u}) (dc : DC M) (F : M.obj)
    (b : BorelIncidence M F) (t : Sections M F) : Equality M F :=
  cone_content_dc_of_decided M dc F (decide_borel_sections M dc F b t)

theorem cone_content_internal_dc (M : Model.{u}) (dc : DC M) (F : M.obj)
    (b : BorelIncidence M F) (t : Sections M F) :
    ∃ r : Real M, HasCut r (Delta M F) ∧
      ∃ c : Real M, ∀ d, TLe c d → HasCut r (Content M F d) :=
  common_value (cone_content_dc M dc F b t)

end IU8111
