import VHistory

/-! Each radix digit contains independent bits indexed by positive nodes already
seen, plus spare bits. The slot code carries every old group translation. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

def dim (n : ℕ) := 4*Scale.E n
abbrev Vec (n : ℕ) := Fin (dim n) → ZMod 2
abbrev Code (n d : ℕ) := Fin d → Vec n

theorem room (n : ℕ) : n < dim n := by
  have h : n < Scale.E n := by
    induction n with
    | zero => exact (by decide : 0 < (3:ℕ))
    | succ n ih => exact Nat.lt_of_le_of_lt ih (Scale.E_mono (Nat.lt_succ_self n))
  unfold dim
  omega

def vector (n : ℕ) : Fin (Scale.size n) ≃ Vec n :=
  Fintype.equivOfCardEq (by unfold Vec; rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,ZMod.card]; rfl)

def vecCode (n d : ℕ) : Digits (Scale.size n) d ≃ Code n d :=
  piCongrRight (fun _ => vector n)

abbrev slotsN (n : ℕ) := Scale.size (n+1)
def total (n : ℕ) : Pos := ⟨slotsN n,pow_pos (by decide) _⟩

theorem capacity (n : ℕ) : dim (n+1) ≤ slotsN n := Nat.lt_two_pow_self.le

def pick {n : ℕ} (l : Fin (slotsN n)) (i : Fin (dim n)) : Fin (dim (n+1)) :=
  if hi : i.val < n then ⟨i.val,by have := room (n+1); omega⟩
  else ⟨max n (l.val % dim (n+1)),max_lt (by have := room (n+1); omega)
    (Nat.mod_lt _ (by have := room (n+1); omega))⟩

def encodeSlot {n : ℕ} (l : Fin (slotsN n)) (x : Vec (n+1)) : Vec n :=
  fun i => x (pick l i)

theorem slot_complete {n : ℕ} (x y : Vec (n+1))
    (h : ∀ l : Fin (slotsN n), encodeSlot l x = encodeSlot l y) : x = y := by
  funext j
  let l := j.castLE (capacity n)
  by_cases hj : j.val < n
  · let i : Fin (dim n) := ⟨j.val,hj.trans (room n)⟩
    have he : pick l i = j := by unfold pick; rw [dite_eq_left (show i.val < n from hj)]
    exact (congrArg x he).symm.trans ((congrFun (h l) i).trans (congrArg y he))
  · let i : Fin (dim n) := ⟨n,room n⟩
    have he : pick l i = j := by
      apply Fin.ext
      simp [pick,i,l,Nat.mod_eq_of_lt j.isLt,max_eq_right (le_of_not_gt hj)]
    exact (congrArg x he).symm.trans ((congrFun (h l) i).trans (congrArg y he))

def sample (T : Trees) (n : ℕ) (g : Branch.Vector) : Vec n :=
  fun i => if i.val < n then g (label T i.val) else 0

def present (T : Trees) (n t : ℕ) (g : Branch.Vector) :=
  Visible (cut (bits T) (active T n+1)) t g

theorem unseen {T : Trees} {n t : ℕ} {g : Branch.Vector} (h : present T n t g)
    {i : ℕ} (hi : n ≤ i) : g (label T i) = 0 := by
  apply Finsupp.notMem_support_iff.mp
  intro he
  obtain ⟨_,j,hj,hj'⟩ := (observed_at T n t _).mp (h he)
  have := (active_increasing T).injective (node_injective hj')
  omega

theorem slot_shift {T : Trees} {n t : ℕ} {g : Branch.Vector} (h : present T n t g)
    (l : Fin (slotsN n)) (x : Vec (n+1)) :
    encodeSlot l (x + sample T (n+1) g) = encodeSlot l x + sample T n g := by
  funext i
  change x (pick l i) + sample T (n+1) g (pick l i) = x (pick l i) + sample T n g i
  apply congrArg
  unfold sample pick
  by_cases hi : i.val < n
  · simp [hi,show i.val < n+1 by omega]
  · rw [dite_eq_right hi,ite_eq_right hi]
    split
    · exact unseen h (le_max_left _ _)
    · rfl

end ToralAbC.Nested.Variable
