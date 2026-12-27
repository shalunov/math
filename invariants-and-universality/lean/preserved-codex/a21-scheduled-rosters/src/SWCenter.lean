import SWProduct

/-! Exact comparison on the physical central positions, retaining the
original order. A birth has one additional digit outside this comparison. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Scheduled
open Graded

namespace Stage
variable {n : ℕ} {a : Angle} {s : Pos} (S : Stage n a s)

variable (w : Word Bits (n+1))

def centralEq (j k : S.Row) : Prop :=
  ∀ z : Fin S.k, Window.central S.p S.J S.k z.val → S.read w j z = S.read w k z

open scoped Classical in
def centerList (j : S.Row) : List (Fin s.val) :=
  ((List.finRange S.k).filter (fun z => decide (Window.central S.p S.J S.k z.val))).map
    (S.read w j)

theorem center_list_eq (j k : S.Row) :
    S.centerList w j = S.centerList w k ↔ S.centralEq w j k := by
  simp only [centerList,List.map_inj_left,List.mem_filter,List.mem_finRange,
    true_and,decide_eq_true_eq,centralEq]

theorem middle_digit (j : S.Row) (g : Fin S.J) (v : S.Block) (l : S.Slot)
    (x y : Fin s.val) (h : Window.central S.p S.J S.k (S.place g v l x y).val)
    (i : Fin (S.r+1)) :
    S.old.code (S.read w j (S.place g v l x y)) i =
      S.old.code x i + S.digit (S.nextRows.code j (i.castLE S.wide)) l := by
  rw [S.read_digit,S.central_visible v ((S.central_at g v (l,x,y)).mp h)]

theorem edge_digit (j : S.Row) (g : Fin S.J) (v : S.Block) (l : S.Slot)
    (x y : Fin s.val) (h : S.leftMargin (S.place g v l x y) ∨
      S.rightMargin (S.place g v l x y)) :
    S.old.code (S.read w j (S.place g v l x y)) (Fin.last S.r) =
      S.old.code x (Fin.last S.r) + S.digit (S.nextRows.code j (Fin.last S.u)) l := by
  have hv : ¬S.middle v := by
    intro hm
    rcases h with h|h
    · exact not_lt.mpr hm.1 ((S.cuts g v (l,x,y)).1.mp h)
    · exact not_le.mpr hm.2 ((S.cuts g v (l,x,y)).2.mp h)
  rw [S.read_digit,S.margin_visible v hv]

theorem stay_digit (hu : S.u = S.r) (j : S.Row) (g : Fin S.J) (v : S.Block) (l : S.Slot)
    (x y : Fin s.val) :
    S.old.code (S.read w j (S.place g v l x y)) (Fin.last S.r) =
      S.old.code x (Fin.last S.r) + S.digit (S.nextRows.code j (Fin.last S.u)) l := by
  have he : (Fin.last S.r).castLE S.wide = Fin.last S.u := Fin.ext hu.symm
  rw [S.read_digit,S.stay_visible hu,he]

theorem center_prefix (j k : S.Row) :
    S.centralEq w j k ↔ S.nextRows.project S.wide j = S.nextRows.project S.wide k := by
  rw [S.nextRows.project_eq]
  constructor
  · intro h
    funext i
    have hi := (S.visible_iff w j k S.centerBlock i).mp (by
      intro g l x y
      rw [h _ (S.slots_present g l x y).2.1])
    rw [S.central_visible _ S.central_block] at hi
    exact hi
  · intro h z hz
    obtain ⟨g,v,l,x,y,rfl⟩ := S.exhaust z
    have hv := (S.central_at g v (l,x,y)).mp hz
    apply S.old.code.injective
    funext i
    apply (S.visible_iff w j k v i).mpr _ g l x y
    rw [S.central_visible v hv]
    exact congrFun h i

theorem center_digits (j k : S.Row) :
    S.centerList w j = S.centerList w k ↔
      takeDigits S.wide (S.nextRows.code j) = takeDigits S.wide (S.nextRows.code k) :=
  (S.center_list_eq w j k).trans ((S.center_prefix w j k).trans (S.nextRows.project_eq _ j k))

end Stage
end ToralAbC.Nested.Scheduled
