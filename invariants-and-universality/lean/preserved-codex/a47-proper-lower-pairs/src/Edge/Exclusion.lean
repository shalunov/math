import Edge.Rigid.Eliminate
import Directed.ActualExperiment

open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
open Directed Directed.Product Directed.Design

noncomputable section
namespace Edge
universe u
variable {M : Model.{u}} {J : Real M → M.obj} {P C B R O V : Real M}
variable {L₀ L₁ E₀ : Real M → Prop}

/-- No independent-input exception, at any internal pair of indices. -/
theorem no_obstructions (ad : AD M) (O B P : Real M) :
    ¬ ∃ i j, obstruction (design M) O B P i j := by
  rintro ⟨i,j,h⟩
  exact Rigid.no_obstruction ad O B P i j h

theorem actual_clear (ad : AD M) (h : High J P C) (p : TLe C O) (g : TLe B O)
    (r : Root J P O R) :
    AE (fun Z => converted (design M) B R Z → ∀ i j, ¬raised (design M) O B P R i j Z) :=
  (all_rows ad h p g r (actual_samplers _)).resolve_right (no_obstructions ad O B P)

/-- The original and raised decoders agree on the prescribed record at
every position, simultaneously over one chart at the actual fixed root. -/
theorem exact_records (ad : AD M) (u : DegreeMap J) (d : High J P C)
    (p : TLe C B) (q : Root J P B R) (w : StableLabel J B)
    (b : TLe B O) (o : StableLabel J O) (e : J O = J B) :
    AE (RecordsAt (design M) J P C B O R) :=
  (actual_records ad u d p q w b o e).resolve_right (no_obstructions ad O B P)

/-- Removes the last independent-input alternative from the scheduler's
experiment while keeping its extension and persistence hypotheses. -/
theorem exact_experiment (ad : AD M) (g : DegreeMap J) (h : High J P C)
    (p : TLe C V) (st : ∀ X, TLe C X → StableLabel J X)
    (l : Saturated L₀) (z : Saturated L₁) (u : Region M L₀) (v : Region M L₁)
    (f : extensionLaw V L₀) (t : extensionLaw V L₁)
    (e : Region M E₀) (q : (design M).persistent J P C V E₀) :
    AE (fun Y => ∀ B, TLe B (join V Y) → TLe C B → J B = J V →
      ∀ R, Root J P B R →
        AE (fun Z => RecordsAt (design M) J P C B (join V Y) R Z ∧
          ∀ i j, Events (design M) B R (join V Y) L₀ L₁ E₀ Z i j)) := by
  apply (actual_experiment ad g h p st l z u v f t e q).mono
  intro Y a B b c s R r
  exact (a B b c s R r).resolve_right (no_obstructions ad (join V Y) B P)

end Edge
