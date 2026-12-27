import SWCenter

/-! The center reads the first r+1 digits. Either margin reads the terminal
digit, even when the width grows by one. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Scheduled
open Graded

namespace Stage
variable {n : ℕ} {a : Angle} {s : Pos} (S : Stage n a s)

variable (w : Word Bits (n+1))

def terminalEq (j k : S.Row) : Prop :=
  S.nextRows.code j (Fin.last S.u) = S.nextRows.code k (Fin.last S.u)

theorem margin_recovery (j k : S.Row) (v : S.Block) (hv : ¬ S.middle v)
    (g : Fin S.J) (x y : Fin s.val) :
    (∀ l, S.old.code (S.read w j (S.place g v l x y)) (Fin.last S.r) =
      S.old.code (S.read w k (S.place g v l x y)) (Fin.last S.r)) ↔ S.terminalEq j k := by
  rw [S.recover_at,S.margin_visible v hv]
  rfl

theorem recover_row (j k : S.Row) :
    S.centralEq w j k ∧ S.terminalEq j k ↔ j = k := by
  rw [S.center_prefix,S.nextRows.project_eq]
  constructor
  · rintro ⟨hc,he⟩
    apply S.nextRows.code.injective
    funext i
    by_cases hi : i.val < S.r+1
    · exact congrFun hc (⟨i.val,hi⟩ : Fin (S.r+1))
    · have hh : i = Fin.last S.u := by
        apply Fin.ext
        rw [Fin.val_last]
        have := S.step
        omega
      rw [hh]
      exact he
  · rintro rfl
    exact ⟨rfl,rfl⟩

theorem column_injective : Injective (S.columnList w) := by
  intro j k h
  have hz := (S.column_eq w j k).mp h
  apply (S.recover_row w j k).mp
  refine ⟨fun z _ => hz z,?_⟩
  let o : Fin s.val := ⟨0,s.property⟩
  apply (S.margin_recovery w j k S.firstBlock S.first_out ⟨0,S.groups_pos⟩ o o).mp
  intro l
  rw [hz]

theorem full_comparison (j k : S.Row) :
    S.columnList w j = S.columnList w k ↔
    S.centerList w j = S.centerList w k ∧ S.terminalEq j k := by
  rw [S.column_injective w |>.eq_iff,S.center_list_eq,S.recover_row]

theorem stay_center (h : S.u = S.r) : Injective (S.centerList w) := by
  intro j k he
  have hc := (S.center_list_eq w j k).mp he
  apply (S.recover_row w j k).mp
  refine ⟨hc,?_⟩
  have heq : (Fin.last S.r).castLE S.wide = Fin.last S.u := Fin.ext h.symm
  have hh : S.nextRows.code j ((Fin.last S.r).castLE S.wide) =
      S.nextRows.code k ((Fin.last S.r).castLE S.wide) :=
    congrFun ((S.center_digits w j k).mp he) (Fin.last S.r)
  rw [heq] at hh
  exact hh

end Stage
end ToralAbC.Nested.Scheduled
