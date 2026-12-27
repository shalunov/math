import VMetric

/-! Each test row changes one spare bit. At any fixed flat column at most
one trial can affect the readout. No statement about other substitutions
is made. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

theorem dim_big (n : ℕ) : 2*n+1 < dim (n+1) := by
  have h : n+1 < Scale.E (n+1) := by
    have he : ∀ k, k < Scale.E k := by
      intro k
      induction k with
      | zero => exact (by decide : 0 < (3:ℕ))
      | succ k ih => exact Nat.lt_of_le_of_lt ih (Scale.E_mono (Nat.lt_succ_self k))
    exact he _
  unfold dim
  omega

def spare (n : ℕ) (i : Fin (n+1)) : Fin (dim (n+1)) :=
  ⟨n+1+i.val,by have := dim_big n; omega⟩

def trial (n d : ℕ) (i : Fin (n+1)) : Code (n+1) d :=
  fun _ p => if p = spare n i then 1 else 0

theorem missed {n : ℕ} (i : Fin (n+1)) (l : Fin (slotsN n))
    (hm : max n (l.val % dim (n+1)) ≠ n+1+i.val) {d : ℕ} (k : Fin d) :
    encodeSlot l (trial n d i k) = encodeSlot l (0 : Vec (n+1)) := by
  funext p
  have hh : pick l p ≠ spare n i := by
    intro he
    have hv := congrArg Fin.val he
    unfold pick spare at hv
    split at hv <;> dsimp only at hv <;> omega
  exact ite_eq_right hh

namespace Frame
variable {n : ℕ} {a : Angle} {s : Pos} (F : Frame n a s)

theorem sparse_slot (j : F.New) (hh : F.newCode j = 0)
    (f : Fin (n+1) → F.New) (hf : ∀ i, F.newCode (f i) = trial n (F.u+1) i)
    (z : F.Col) (i k : Fin (n+1))
    (hi : F.letter (f i) z ≠ F.letter j z)
    (hk : F.letter (f k) z ≠ F.letter j z) : i = k := by
  obtain ⟨d,g,v,l,x,y,rfl⟩ := F.exhaust z
  have aux (b : Fin (n+1)) (hb : F.letter (f b) (F.whereAt d g v l x y) ≠
      F.letter j (F.whereAt d g v l x y)) :
      max n ((F.slot v l).val % dim (n+1)) = n+1+b.val := by
    by_contra h
    apply hb
    apply (F.letter_eq _ _ _).mpr
    apply F.oldCode.injective
    funext p
    rw [F.read_code,F.read_code,hf,hh]
    exact congrArg (F.oldCode (F.base d v x y) p + ·)
      (missed b (F.slot v l) h (F.grid.visible v p))
  exact Fin.ext (Nat.add_left_cancel ((aux i hi).symm.trans (aux k hk)))

end Frame

variable (T : Trees) (e : Tolerances) (n : ℕ)

def origin := (code T (n+1)).symm 0
def probe (i : Fin (n+1)) := (code T (n+1)).symm (trial n _ i)

theorem distinct_level (h : 1 ≤ rank T (n+1)) (i : Fin (n+1)) :
    π T h (origin T n) ≠ π T h (probe T n i) := by
  intro he
  have hh := congrArg (expose T h) he
  rw [expose_row,expose_row,origin,probe,apply_symm_apply,apply_symm_apply] at hh
  have hn := congrFun (congrFun hh ⟨0,by decide⟩) (spare n i)
  simp [trim,trial] at hn

theorem old_sparse (z : Column T e n) (i k : Fin (n+1))
    (hi : old T e n (probe T n i) z ≠ old T e n (origin T n) z)
    (hk : old T e n (probe T n k) z ≠ old T e n (origin T n) z) : i = k := by
  have h₀ : (frame T e n).newCode (toNext T e n (origin T n)) = 0 :=
    (new_code _ _ _ _).trans (apply_symm_apply _ _)
  have h₁ (l : Fin (n+1)) :
      (frame T e n).newCode (toNext T e n (probe T n l)) = trial n _ l :=
    (new_code _ _ _ _).trans (apply_symm_apply _ _)
  exact (frame T e n).sparse_slot _ h₀ (fun i => toNext T e n (probe T n i)) h₁ z i k
    (fun he => hi (congrArg (fromOld T e n) he)) (fun he => hk (congrArg (fromOld T e n) he))

end ToralAbC.Nested.Variable
