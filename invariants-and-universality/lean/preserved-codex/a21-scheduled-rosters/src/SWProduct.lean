import SWAligned

/-! Prefix observations are lists of actual quotient classes. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Scheduled
open Graded

namespace Stage
variable {n : ℕ} {a : Angle} {s : Pos} (S : Stage n a s)

variable (w : Word Bits (n+1)) {t : ℕ}

def projected (h : t ≤ S.r+1) (j : S.Row) : List (S.old.Level h) :=
  (S.columnList w j).map (S.old.project h)

theorem projected_at (h : t ≤ S.r+1) (j k : S.Row) :
    S.projected w h j = S.projected w h k ↔
      ∀ z, S.old.classify h (S.read w j z) = S.old.classify h (S.read w k z) := by
  unfold projected columnList
  simp only [List.map_ofFn,List.ofFn_inj,funext_iff (f := S.old.project h ∘ S.read w j),
    Function.comp_apply,S.old.project_eq]

theorem projected_digits (h : t ≤ S.r+1) (j k : S.Row) :
    S.projected w h j = S.projected w h k ↔
      ∀ (i : Fin t) (v : S.Block),
        S.nextRows.code j (S.visible v (i.castLE h)) =
        S.nextRows.code k (S.visible v (i.castLE h)) := by
  rw [S.projected_at]
  constructor
  · intro he i
    exact (S.coordinate_eq w j k (i.castLE h)).mp fun z => congrFun (he z) i
  · intro he z
    funext i
    exact (S.coordinate_eq w j k (i.castLE h)).mpr (he i) z

theorem projected_prefix (h : t ≤ S.r+1)
    (hv : ∀ (i : Fin t) v, S.visible v (i.castLE h) = i.castLE (h.trans S.wide))
    (j k : S.Row) :
    S.projected w h j = S.projected w h k ↔
      S.nextRows.project (h.trans S.wide) j = S.nextRows.project (h.trans S.wide) k := by
  rw [S.projected_digits,S.nextRows.project_eq]
  constructor
  · intro he
    funext i
    have hi := he i S.centerBlock
    rw [hv] at hi
    exact hi
  · intro he i v
    rw [hv]
    exact congrFun he i

theorem inherited_product (ht : t ≤ S.r) (j k : S.Row) :
    S.projected w (ht.trans (Nat.le_succ S.r)) j =
      S.projected w (ht.trans (Nat.le_succ S.r)) k ↔
    S.nextRows.project ((ht.trans (Nat.le_succ S.r)).trans S.wide) j =
      S.nextRows.project ((ht.trans (Nat.le_succ S.r)).trans S.wide) k :=
  S.projected_prefix w (ht.trans (Nat.le_succ S.r)) (fun i v =>
    S.inherited v (i.castLE _) (Nat.lt_of_lt_of_le i.isLt ht)) j k

theorem inherited_digits (ht : t ≤ S.r) (j k : S.Row) :
    S.projected w (ht.trans (Nat.le_succ S.r)) j =
      S.projected w (ht.trans (Nat.le_succ S.r)) k ↔
    takeDigits ((ht.trans (Nat.le_succ S.r)).trans S.wide) (S.nextRows.code j) =
      takeDigits ((ht.trans (Nat.le_succ S.r)).trans S.wide) (S.nextRows.code k) :=
  (S.inherited_product w ht j k).trans (S.nextRows.project_eq _ j k)

theorem stay_product (h : S.u = S.r) (ht : t ≤ S.r+1) (j k : S.Row) :
    S.projected w ht j = S.projected w ht k ↔
    S.nextRows.project (ht.trans S.wide) j = S.nextRows.project (ht.trans S.wide) k :=
  S.projected_prefix w ht (fun i v => S.stay_visible h v (i.castLE ht)) j k

end Stage
end ToralAbC.Nested.Scheduled
