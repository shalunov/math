import VSkew

/-! Exact kernel of the central and inherited tests on the marked columns. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

namespace Frame
variable {n : ℕ} {a : Angle} {s : Pos} (F : Frame n a s)

def central (z : F.Col) := Window.central F.grid.p F.grid.J F.grid.k z.val

theorem middle_iff (d : Fin (Twist.blocks n a.q)) (h : Fin F.groups.val)
    (v : F.Block) (l : Fin (slotsN n)) (x y : Fin s.val) :
    F.central (F.whereAt d h v l x y) ↔ F.grid.middle v :=
  F.grid.central_at (finProdFinEquiv (d,h)) v (l,x,y)

theorem letter_eq (j k : F.New) (z : F.Col) :
    F.letter j z = F.letter k z ↔ F.read j z = F.read k z :=
  (F.stamp _).injective.eq_iff

theorem center (j k : F.New) :
    (∀ z, F.central z → F.letter j z = F.letter k z) ↔
      trim F.grid.wide (F.newCode j) = trim F.grid.wide (F.newCode k) := by
  constructor
  · intro he
    funext i
    have hi := F.detect j k F.grid.centerBlock i (by
      intro d h l x y
      have hz := he _ ((F.middle_iff d h _ l x y).mpr F.grid.central_block)
      rw [(F.letter_eq j k _).mp hz])
    rw [F.grid.central_visible _ F.grid.central_block] at hi
    exact hi
  · intro he z hz
    obtain ⟨d,h,v,l,x,y,rfl⟩ := F.exhaust z
    have hv := (F.middle_iff _ _ _ _ _ _).mp hz
    apply (F.letter_eq _ _ _).mpr
    apply F.oldCode.injective
    funext i
    have hi : F.newCode j (i.castLE F.grid.wide) = F.newCode k (i.castLE F.grid.wide) :=
      congrFun he i
    rw [F.read_code,F.read_code]
    erw [F.grid.central_visible v hv,hi]
    rfl

theorem product {t : ℕ} (ht : t ≤ F.r) (j k : F.New) :
    (∀ z, trim (ht.trans (Nat.le_succ F.r)) (F.oldCode (F.letter j z)) =
      trim (ht.trans (Nat.le_succ F.r)) (F.oldCode (F.letter k z))) ↔
    trim ((ht.trans (Nat.le_succ F.r)).trans F.grid.wide) (F.newCode j) =
      trim ((ht.trans (Nat.le_succ F.r)).trans F.grid.wide) (F.newCode k) := by
  constructor
  · intro he
    funext i
    let a' := i.castLE (ht.trans (Nat.le_succ F.r))
    have hi : a'.val < F.r := Nat.lt_of_lt_of_le i.isLt ht
    have hh := F.detect j k F.grid.centerBlock a' (by
      intro d h l x y
      rw [← F.inherited_read _ _ _ hi,← F.inherited_read _ _ _ hi]
      exact congrFun (he _) i)
    erw [F.grid.central_visible _ F.grid.central_block] at hh
    exact hh
  · intro he z
    obtain ⟨d,h,v,l,x,y,rfl⟩ := F.exhaust z
    funext i
    let a' := i.castLE (ht.trans (Nat.le_succ F.r))
    have hi : a'.val < F.r := Nat.lt_of_lt_of_le i.isLt ht
    have hh : F.newCode j (a'.castLE F.grid.wide) = F.newCode k (a'.castLE F.grid.wide) :=
      congrFun he i
    unfold trim
    exact (F.inherited_code j d h v l x y a' hi).trans
      ((congrArg (fun X => F.oldCode (F.base d v x y) a' + encodeSlot (F.slot v l) X) hh).trans
        (F.inherited_code k d h v l x y a' hi).symm)

theorem letter_inj : Injective F.letter := by
  intro j k he
  have hc := (F.center j k).mp fun z _ => congrFun he z
  have hm := F.detect j k F.grid.firstBlock (Fin.last F.r) (by
    intro d h l x y
    rw [(F.letter_eq j k _).mp (congrFun he _)])
  erw [F.grid.margin_visible _ F.grid.first_out] at hm
  apply F.newCode.injective
  funext i
  by_cases hi : i.val < F.r+1
  · exact congrFun hc (⟨i.val,hi⟩ : Fin (F.r+1))
  · have heq : i = Fin.last F.u := by
      apply Fin.ext
      rw [Fin.val_last]
      have := F.step
      omega
    rw [heq]
    exact hm

end Frame

end ToralAbC.Nested.Variable
