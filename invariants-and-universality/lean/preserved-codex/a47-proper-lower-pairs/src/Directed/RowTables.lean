import Directed.FiniteTable
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

namespace Letter
open PrimeRow
variable {u₀ p₀ q₀ h₀ a₀ b₀ c₀ d₀ : N M}

def size (k : N M) :=
  if hi k = 0 then
    if hi (row k) ≤ 1 then order (sequence (row k)) else 1
  else order (five M)

theorem sizePC : Effective (M:=M) size :=
  fun o => ident.right.ifz
    ((Check.le ident.left.left.right (kon 1)).choose
      (orderPC ((sequencePC o).ap ident.left.left)) (kon 1))
    (kon (order (five M)))

theorem gt_two (r : N M) : S 1 < sequence r :=
  llt (Sle.mpr (ss.mpr (ltS.mpr (zle _)))) (seq_gt r)

theorem size_pos (k : N M) : 0 < size k := by
  unfold size
  split
  · split
    · exact order_pos (seq_prime _).1
    exact next _
  exact order_pos (five_gt _)

theorem size_even (k : N M) (h : hi k ≠ 0) : ∃ y, size k = ev y := by
  rw [size,ite_eq_right h]
  exact five_even _

def coord (z : N M) := block (order (IU823FO.pred (sequence (lo z)))) (hi z)

theorem coordPC : Effective (M:=M) coord :=
  fun o => (splitPC (orderPC ((sequencePC o).ap ident.left).prev) ident.right).left

theorem size_cell (h : hi r ≤ 1) (i : N M) : size (cell r i) = order (sequence r) := by
  simp only [size,row,cell,hi_cp,lo_cp,ite_true,ite_eq_left h]

theorem trivialLatin (M : Model.{u}) : Latin (1 : N M) (fun _ _ => 0) := by
  have low {k : N M} (w : k < 1) : k = 0 := anti (ltS.mp w) (zle _)
  exact ⟨fun _ _ => next _,fun p q x y _ _ =>
    ⟨(low p).trans (low x).symm,(low q).trans (low y).symm⟩⟩

namespace Tower

def operate (t : Tower M) (k b x y : N M) :=
  if hi k = 0 then
    if hi (row k) ≤ 1 then
      if b = 0 then t.product (sequence (row k)) x y
      else t.combine (sequence (row k)) x y
    else 0
  else t.product (five M) x y

def program (t : Tower M) (z : N M) :=
  t.operate (lo z) (lo (hi z)) (lo (hi (hi z))) (hi (hi (hi z)))

theorem programPC (t : Tower M) : Effective t.program :=
  fun o =>
    let k := @ident M o |>.left
    let q := (sequencePC o).ap k.left.left
    let x := @ident M o |>.right.right.left
    let y := @ident M o |>.right.right.right
    k.right.ifz ((Check.le k.left.left.right (kon 1)).choose
      (ident.right.left.ifz (t.productPC q x y) (t.combinePC q x y)) (kon 0))
      (t.productPC (kon _) x y)

theorem program_at (t : Tower M) (k b x y : N M) :
    atRow t.program k b x y = t.operate k b x y := by
  simp only [atRow,program,lo_cp,hi_cp]

theorem program_latin (t : Tower M) (k b : N M) (_ : b ≤ 1) :
    Latin (size k) (atRow t.program k b) := by
  rw [show atRow t.program k b = t.operate k b from funext fun x => funext (t.program_at k b x)]
  unfold operate
  by_cases s : hi k = 0
  · by_cases h : hi (row k) ≤ 1
    · by_cases e : b = 0
      · simp only [size,ite_eq_left s,ite_eq_left h,ite_eq_left e]
        exact t.laws _ (seq_prime _).1
      simp only [size,ite_eq_left s,ite_eq_left h,ite_eq_right e]
      exact t.combineLatin (gt_two _)
    simp only [size,ite_eq_left s,ite_eq_right h]
    exact trivialLatin _
  simp only [size,ite_eq_right s]
  exact t.laws _ (five_gt _)

def table (t : Tower M) :=
  arithmetic size t.program coord sizePC t.programPC coordPC size_pos size_even t.program_latin

end Tower
end Letter

end Product

end Directed
