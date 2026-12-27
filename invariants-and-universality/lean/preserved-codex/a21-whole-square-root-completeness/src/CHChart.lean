import VHierarchy

/-! At a transition n, the first n bits index old positive nodes.
All remaining bits, including the newest one, form a Feldman index. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

abbrev Low (n : ℕ) := Fin n → ZMod 2
def width (n m : ℕ) := 2^(dim m - n)
abbrev radix (n : ℕ) := width n n
abbrev keys (n : ℕ) := width n (n+1)

theorem big (n : ℕ) : 4096 ≤ radix n := by
  have hn : n+3 ≤ Scale.E n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (Scale.E_mono (Nat.lt_succ_self n)))
  exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 12 ≤ dim n-n by unfold dim; omega)

variable {n m : ℕ}

def split (h : n ≤ dim m) : Vec m ≃ Low n × Fin (width n m) :=
  let e := (finSumFinEquiv (m:=n) (n:=dim m-n)).trans (finCongr (Nat.add_sub_of_le h))
  let k : (Fin (dim m-n) → ZMod 2) ≃ Fin (width n m) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,Fintype.card_fin]; rfl)
  ((e.symm.arrowCongr (Equiv.refl (ZMod 2))).trans
    (sumArrowEquivProdArrow _ _ _)).trans (prodCongr (Equiv.refl _) k)

theorem split_low (h : n ≤ dim m) (x : Vec m) (i : Fin n) :
    (split h x).1 i = x (i.castLE h) := rfl

theorem split_tail (h : n ≤ dim m) (x y : Vec m)
    (hh : ∀ i : Fin (dim m), n ≤ i.val → x i = y i) :
    (split h x).2 = (split h y).2 := by
  unfold split
  simp only [trans_apply,prodCongr_apply,Prod.map]
  apply congrArg
  funext i
  exact hh ⟨n+i.val,by omega⟩ (Nat.le_add_right _ _)

theorem prior (n : ℕ) : n ≤ dim n := (room n).le
theorem nextBound (n : ℕ) : n ≤ dim (n+1) := (Nat.le_succ _).trans (room (n+1)).le
def lo (x : Vec (n+1)) := (split (nextBound n) x).1
def key (x : Vec (n+1)) := (split (nextBound n) x).2
def sign (x : Vec (n+1)) := ∑ i, lo x i

theorem probe_key (i : Fin (n+1)) {d : ℕ} (k : Fin d) :
    key (trial n d i k) ≠ key (0 : Vec (n+1)) := by
  have he : lo (trial n d i k) = lo (0 : Vec (n+1)) := by
    funext j
    rw [lo,lo,split_low,split_low]
    have hn : j.castLE (nextBound n) ≠ spare n i := by
      intro h
      have hh := congrArg Fin.val h
      change j.val = n+1+i.val at hh
      omega
    exact ite_eq_right hn
  intro h
  have ht : trial n d i k = 0 := (split (nextBound n)).injective (Prod.ext he h)
  have h1 := congrFun ht (spare n i)
  simp [trial] at h1

theorem probe_sign (i : Fin (n+1)) {d : ℕ} (k : Fin d) : sign (trial n d i k) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [lo,split_low]
  have hn : j.castLE (nextBound n) ≠ spare n i := by
    intro h
    have hh := congrArg Fin.val h
    change j.val = n+1+i.val at hh
    omega
  exact ite_eq_right hn

end ToralAbC.Nested.Channel
