import SWWords

/-! Pull back equality at each old coordinate to the corresponding selected
new coordinate. All positions are compared at the very same flat column. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Scheduled
open Graded

namespace Stage
variable {n : ℕ} {a : Angle} {s : Pos} (S : Stage n a s)

variable (w : Word Bits (n+1))

def columnList (j : S.Row) : List (Fin s.val) := List.ofFn (S.read w j)

theorem column_length (j : S.Row) : (S.columnList w j).length = S.k :=
  List.length_ofFn

theorem column_eq (j k : S.Row) :
    S.columnList w j = S.columnList w k ↔ ∀ i, S.read w j i = S.read w k i :=
  List.ofFn_inj.trans funext_iff

theorem instruction_list (j : S.Row) :
    List.ofFn (fun i : Fin S.k => rowLabel (k := S.k) (s := s.val) (d := S.ratio.val)
      (S.words.instruction.perm w (i,j))) = S.columnList w j :=
  congrArg List.ofFn (funext fun i => S.receiver w i j)

theorem read_digit (j : S.Row) (g : Fin S.J) (v : S.Block) (l : S.Slot)
    (x y : Fin s.val) (i : Fin (S.r+1)) :
    S.old.code (S.read w j (S.place g v l x y)) i =
      S.old.code x i + S.digit (S.nextRows.code j (S.visible v i)) l := by
  rw [S.read_place,S.translate_digit]
  rfl

theorem recover_at (j k : S.Row) (g : Fin S.J) (v : S.Block)
    (x y : Fin s.val) (i : Fin (S.r+1)) :
    (∀ l, S.old.code (S.read w j (S.place g v l x y)) i =
      S.old.code (S.read w k (S.place g v l x y)) i) ↔
      S.nextRows.code j (S.visible v i) = S.nextRows.code k (S.visible v i) := by
  simp only [S.read_place]
  exact S.recover j k v x i

theorem visible_iff (j k : S.Row) (v : S.Block) (i : Fin (S.r+1)) :
    (∀ g l x y, S.old.code (S.read w j (S.place g v l x y)) i =
      S.old.code (S.read w k (S.place g v l x y)) i) ↔
      S.nextRows.code j (S.visible v i) = S.nextRows.code k (S.visible v i) := by
  let o : Fin s.val := ⟨0,s.property⟩
  let f : Fin S.J := ⟨0,S.groups_pos⟩
  exact ⟨fun h => (S.recover_at w j k f v o o i).mp (fun l => h f l o o),
    fun h g l x y => (S.recover_at w j k g v x y i).mpr h l⟩

theorem coordinate_eq (j k : S.Row) (i : Fin (S.r+1)) :
    (∀ z, S.old.code (S.read w j z) i = S.old.code (S.read w k z) i) ↔
      ∀ v, S.nextRows.code j (S.visible v i) = S.nextRows.code k (S.visible v i) := by
  constructor
  · exact fun h v => (S.visible_iff w j k v i).mp fun _ _ _ _ => h _
  · intro h z
    obtain ⟨g,v,l,x,y,rfl⟩ := S.exhaust z
    exact (S.visible_iff w j k v i).mpr (h v) g l x y

end Stage
end ToralAbC.Nested.Scheduled
