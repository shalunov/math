import IU881Schedule
/-! The limiting rowwise finite edit and the independent input both
belong to the selected piece with positive probability.  Disagreement
at every name index is then impossible. -/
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

open IU821FO
variable {T : N M → N M → N M} {U C : Real M}

theorem initial_agree (d : Step T) (l : N M) (z : Real M) :
    Agree (selectBits (patch (times T l)) z) (backTape z) l := by
  intro i h
  rw [select_bit (patch_in (times_inside d l)),backTape,select_bit (odd_in M),
    patch,ite_eq_left (tll h (times_initial d l _))]

theorem preview_agree (d : Step T) (l n : N M) (z : Real M) :
    Agree (preview n (past T l n) z) (selectBits (patch (times T l)) z)
      (T n (past T l n)) := by
  intro i h
  rw [preview,select_bit (partial_in _ _),select_bit (patch_in (times_inside d l)),
    partialPatch]
  split
  next e => rw [patch,past_at d l e]; rfl
  next e =>
    have u := times_mono d l ((split_lt _ _).resolve_left e)
    have v : i < times T l n := by
      rw [times_eq d]; exact tll h (leQ _ _)
    rw [patch,ite_eq_left (tll v u)]

theorem all_separated (ad : AD M) (h : splitLaw (M:=M) a H) (t : charts a H U C)
    (k l : N M) :
    estimate k fun z => ∀ n, separated U C n (frontTape z)
      (selectBits (patch (times (lengthAt U C k) l)) z) := by
  let T := lengthAt U C k
  have d : Step T := lengthStep _ _ _
  let F := fun n => safe U C n (past T l n) (T n (past T l n))
  have f : dataD F := by
    intro Γ A i r u v
    have w := (stateN d l u).hi
    exact safeD U C u w (d u w) v
  have e (n) : estimate (S (plus k n)) (F n) := length_fits h t _ _ _
  exact (estimate.all ad f e).mono fun z hz n => hz n _ (preview_agree d l n z)

theorem limit_error (U : Real M) (k : N M) :
    ∃ l, ∀ T : N M → N M → N M, Step T →
      estimate k fun z =>
        OpenAt U 0 (selectBits (patch (times T l)) z) → OpenAt U 0 (backTape z) := by
  obtain ⟨l,E,b,t⟩ := truncate_open U k
  refine ⟨l,fun T d => ?_⟩
  obtain ⟨O,c,w⟩ := small_pull (patch_in (times_inside d l)) (patch_inj _) E b
  refine ⟨O,c,fun z e => ?_⟩
  apply w
  apply Classical.byContradiction
  intro no
  exact e (fun u => stage_open _
    (stageL _ _ _ _ _ (initial_agree d l z) ((t _ u).resolve_right no)))

theorem limit_collision (ad : AD M) (h : splitLaw (M:=M) a H) (t : charts a H U C) :
    joint (fun x y => OpenAt U 0 x ∨ OpenAt U 0 y) := by
  intro k
  obtain ⟨l,d⟩ := limit_error U (S k)
  have g : Step (lengthAt U C (S k)) := lengthStep U C (S k)
  apply ((all_separated ad h t (S k) l).inter (d _ g)).mono
  intro z e
  exact (sep_blocked t (patch_value M.omega a H (times_inside g l) z).symm e.1).imp id e.2

theorem no_escape (ad : AD M) : ¬ escapes M := by
  rintro ⟨a,H,_,hh,h⟩
  obtain ⟨U,C,b,t⟩ := chart_exists ad hh a
  have g := sections ad (p:=fun x y => OpenAt U 0 x ∨ OpenAt U 0 y)
    (fun x y => (openR _ _ x).or (openR _ _ y)) (limit_collision ad h t)
  exact b (g.mono fun x hx => Classical.byContradiction fun u =>
    b (hx.mono fun _ e => e.resolve_left u))

theorem lost_to_slice (ad : AD M) (h : lostRow M) : failsSlice M :=
  (slice_or_escape ad h).resolve_right (no_escape ad)

theorem slice_or_program (M : Model.{u}) (h : ¬ IU881.Printed M) :
    AD M ∧ (failsSlice M ∨ fixedProgram M) := by
  obtain ⟨ad,e⟩ := two_tests M h
  exact ⟨ad,e.imp (lost_to_slice ad) id⟩

end IU881.Freeze
