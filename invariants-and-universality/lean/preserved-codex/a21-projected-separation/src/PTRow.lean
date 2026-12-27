import PTSeen
import PTWindow

/-! The realized rows at the second transition, with their own orientations and pushes. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthTwo
open Rule Spacer Replacement Feldman Finset DepthOne
open scoped Classical

open Branch
variable (e : Tolerances)

def rowLink (j : Row e 2) : Fin (height e 1 * 2) :=
  finCongr ((height_next 1 e).trans (congrArg (height e 1 * ·) (two 1 e))) j

def coords (j : Row e 2) :=
  Saturation.code (s := (phase e 1).s) (realized 1 e) (rowLink e j)

def key (w : Word Bits 2) (j : Row e 2) : Fin (tags e) :=
  Saturation.anchor (s := (phase e 1).s) (realized 1 e) w (coords e j).1 (coords e j).2

def direction (j : Row e 2) := flip (coords e j).1

theorem key_data (w v : Word Bits 2) (j k : Row e 2) (h : key e w j = key e v k) :
    w = v ∧ Saturation.origin w (coords e j).1 = Saturation.origin v (coords e k).1 ∧
      (coords e j).2 = (coords e k).2 := by
  unfold key Saturation.anchor Rows.tag at h
  obtain ⟨hw,hs⟩ := Prod.mk.inj ((Fintype.equivFin (Rows.Tags 1 (height e 1))).injective h)
  exact ⟨hw,Prod.mk.inj
    ((Saturation.code (s := (phase e 1).s) (realized 1 e)).symm.injective hs)⟩

theorem distinguish (w v : Word Bits 2) (j k : Row e 2) (hn : (w,j) ≠ (v,k)) :
    key e w j ≠ key e v k ∨ direction e j ≠ direction e k := by
  by_cases he : key e w j = key e v k
  · obtain ⟨rfl,ho,hz⟩ := key_data e w v j k he
    right
    apply opposite w _ _ ho
    intro hc
    have hl : rowLink e j = rowLink e k :=
      (Saturation.code (s := (phase e 1).s) (realized 1 e)).injective
        (show coords e j = coords e k from Prod.ext hc hz)
    exact hn (Prod.ext rfl ((finCongr ((height_next 1 e).trans
      (congrArg (height e 1 * ·) (two 1 e)))).injective hl))
  exact Or.inl he

def signal (w : Word Bits 2) (j : Row e 2) :=
  Expansion.lookup (Expansion.translate (shape 1) (D := bands e) (key e w j)
    (direction e j) (push (coords e j).1))

theorem signal_cells (w : Word Bits 2) (j : Row e 2) :
    Cells 8 scaleOne (key e w j) (direction e j) (signal e w j) (slabs e) :=
  Expansion.translate_cells (shape 1) _ _ _

theorem signal_at (w : Word Bits 2) (j : Row e 2) (i : Position e 1) :
    signal e w j i.val = some ((finCongr (realized 1 e)).symm (old e 1 w j i)) := by
  have hi := i.isLt.trans_eq (slot_eq e)
  unfold signal Expansion.lookup
  rw [dite_eq_left hi]
  have hh := transport (realized_rule 1 e) w i (finCongr (height_next 1 e) j)
    (finCongr (slot_eq e) i) (rowLink e j) (by simp only [finCongr_apply, Fin.val_cast])
      (by simp only [rowLink, finCongr_apply, Fin.val_cast])
  have he : old e 1 w j i = finCongr (realized 1 e)
      (Expansion.translate (shape 1) (D := bands e) (key e w j)
        (direction e j) (push (coords e j).1) (finCongr (slot_eq e) i)) :=
    hh
  rw [he, Equiv.symm_apply_apply]
  rfl
end ToralAbC.Symbolic.DepthTwo
