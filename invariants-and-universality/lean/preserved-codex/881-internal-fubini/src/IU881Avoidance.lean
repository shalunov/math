import IU881Checker
/-! Positive-probability computation of a fixed real collapses to
a total computation from the fixed oracle.  This rules out both
parameter and collision obstructions. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO Computes
variable {p c y : Real M} {o G L B F' f' g' h' : Fn M}


theorem recover_piece {U : Real M} (a : Computes (bit p) G) (s : soundPiece U G c)
    (b : ¬ Fair M (OpenAt U 0)) : TLe c p := by
  obtain ⟨k,t,m,h⟩ := majority_bank a.1 s b
  have ex (i) : ∃ v, proposal G k t m i v := by
    obtain ⟨n,u⟩ := (h i _).mpr rfl
    obtain ⟨w,d⟩ := (checks_iff a.1 _ _ _ _ _ _).mpr u
    exact ⟨cp (bit c i) (cp n w),by simpa only [proposal,lo_cp,hi_cp]⟩
  obtain ⟨L,u,e⟩ := read_search (P:=proposal G k t m) (proposal_test a k t m) ex
  exact u.left.cong fun i => (h i _).mp ⟨_,(checks_iff a.1 _ _ _ _ _ _).mp ⟨_,e i⟩⟩

theorem no_program (ad : AD M) : ¬ fixedProgram M := by
  intro h
  obtain ⟨p,c,U,G,b,g,d,t⟩ := program_piece ad h
  exact b (recover_piece g t d)

theorem cone_avoidance (ad : AD M) (h : ¬ TLe c p) :
    Fair M (fun y => ¬ TLe c (join p y)) :=
  avoid_computation ad (no_program ad) p c h

theorem no_new_constant (ad : AD M) : ¬newConstant M :=
  fun h => no_program ad (constant_program ad h)

theorem no_common_lower (ad : AD M) : ¬commonLower M :=
  fun h => no_program ad (common_program ad h)

theorem matching_conflict (ad : AD M) (h : missing M) : failsSlice M :=
  lost_to_slice ad ((analyze_missing ad h).resolve_right
    (fun b => b.elim (no_new_constant ad) (no_common_lower ad)))

theorem slice_required (M : Model.{u}) (h : ¬ IU881.Printed M) :
    AD M ∧ failsSlice M := by
  obtain ⟨ad,d⟩ := slice_or_program M h
  exact ⟨ad,d.resolve_right (no_program ad)⟩

end IU881.Freeze
