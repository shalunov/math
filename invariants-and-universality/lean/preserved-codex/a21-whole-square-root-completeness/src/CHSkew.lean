import CHParity

/-! Simultaneous coordinate action and reversal of the chronological
clock, including all turns and scales inside a cell. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)
variable {T : Trees} {t : ℕ} {g : Branch.Vector}

theorem skew_digit (hg : present T n t g) (j k : B.Out) (c : B.Cell) (i : B.Ix)
    (hi : i.val < B.F.r)
    (he : B.select k c i = B.select j (toggle (parity g) c) i + sample T (n+1) g)
    (z : B.Time) :
    B.digit k c i z =
      B.digit j (toggle (parity g) c) i (toggle (parity g) z) + sample T n g := by
  let d := toggle (parity g) c
  have hb : B.flipAt i (B.select k c i) = B.flipAt i (B.select j d i) + parity g := by
    rw [flipAt,flipAt,ite_eq_left hi,ite_eq_left hi,he,sign_shift _ hg]
  have hq : B.idAt k c i = B.idAt j d i := by
    change Feldman.rank (finProdFinEquiv (i,key (B.select k c i)))
      (toggle (B.flipAt i (B.select k c i)) c) = _
    rw [hb,toggle_add,he,key_shift _ hg]
    rfl
  have hx : B.axis k c i z = B.axis j d i (toggle (parity g) z) := by
    unfold axis
    erw [hq,hb,toggle_add]
    rfl
  apply (split (prior n)).injective
  rw [split_shift,digit,digit,apply_symm_apply,apply_symm_apply,hx]
  rw [offset,offset,B.tuple_toggle,he,lo_shift,add_assoc]

theorem selected_inherited (j : B.Out) (c : B.Cell) (i : B.Ix) (hi : i.val < B.F.r) :
    B.select j c i = j (i.castLE B.F.grid.wide) := by
  erw [select,B.F.grid.inherited _ _ hi]
  rfl

theorem skew (ht : t+1 ≤ B.F.r) (hg : present T n t g) (j k : B.Out)
    (he : trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) k =
      act T (n+1) (t+1) g (trim ((ht.trans (Nat.le_succ B.F.r)).trans B.F.grid.wide) j))
    (p : B.Col) :
    trim (ht.trans (Nat.le_succ B.F.r)) (B.F.oldCode (B.emit k p)) =
      act T n (t+1) g (trim (ht.trans (Nat.le_succ B.F.r))
        (B.F.oldCode (B.emit j (toggle (parity g) p)))) := by
  obtain ⟨⟨c,z⟩,rfl⟩ := finProdFinEquiv.surjective p
  have htog : toggle (parity g) (finProdFinEquiv (c,z)) =
      finProdFinEquiv (toggle (parity g) c,toggle (parity g) z) := order_pair _ _ _
  rw [htog,B.at_cell,B.at_cell,atom,atom,apply_symm_apply,apply_symm_apply]
  funext i
  let i' : B.Ix := i.castLE (ht.trans (Nat.le_succ B.F.r))
  have hi : i'.val < B.F.r := Nat.lt_of_lt_of_le i.isLt ht
  have hh : B.select k c i' = B.select j (toggle (parity (rho i.val g)) c) i' +
      sample T (n+1) (rho i.val g) := by
    rw [B.selected_inherited _ _ _ hi,B.selected_inherited _ _ _ hi]
    exact congrFun he i
  have hh' := B.skew_digit (project_group (Nat.le_of_lt_succ i.isLt) hg) j k c i' hi hh z
  rw [rho_parity] at hh'
  exact hh'

end Bank

end ToralAbC.Nested.Channel
