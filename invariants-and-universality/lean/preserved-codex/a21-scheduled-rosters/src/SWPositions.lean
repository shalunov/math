import SWFibers

/-! Split the outer grouping into the native stripe number and its local
index. The within-stripe column has the same increasing product order. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Scheduled
open Graded

namespace Stage
variable {n : ℕ} {a : Angle} {s : Pos} (S : Stage n a s)

theorem c_grid : S.c.val = S.J₀.val * (S.N * S.unitSize) := by
  unfold c N unitSize
  dsimp only
  ring

def localColumn : Fin S.J₀.val × S.Block × S.Tail ≃ Fin S.c.val :=
  ((prodCongr (Equiv.refl _) S.localIndex).trans finProdFinEquiv).trans
    (finCongr S.c_grid.symm)

theorem stripe_order (d : Fin (Twist.blocks n a.q)) (g : Fin S.J₀.val)
    (v : S.Block) (z : S.Tail) :
    S.pack (finProdFinEquiv (d,g),v,z) =
      finProdFinEquiv (d,S.localColumn (g,v,z)) := by
  apply Fin.ext
  change (finProdFinEquiv (finProdFinEquiv (d,g),S.localIndex (v,z))).val =
    (finProdFinEquiv (d,S.localColumn (g,v,z))).val
  have hc : (S.localColumn (g,v,z)).val = (S.localIndex (v,z)).val +
      (S.N*S.unitSize)*g.val := finProdFinEquiv_apply_val (g,S.localIndex (v,z))
  rw [finProdFinEquiv_apply_val,finProdFinEquiv_apply_val,finProdFinEquiv_apply_val,hc]
  have he := congrArg (· * d.val) S.c_grid
  rw [he]
  ring

variable (w : Word Bits (n+1))

theorem inherited_digit (j : S.Row) (g : Fin S.J) (v : S.Block) (l : S.Slot)
    (x y : Fin s.val) (i : Fin S.r) :
    S.old.code (S.read w j (S.place g v l x y)) i.castSucc =
      S.old.code x i.castSucc +
        S.digit (S.nextRows.code j (i.castSucc.castLE S.wide)) l := by
  rw [S.read_digit,S.inherited v i.castSucc i.isLt]

theorem within_center (j : S.Row) :
    Nat.card (Refinements (S.centerList w) (S.columnList w) j) = S.B^(S.u-S.r) := by
  have hf (x y : S.Row) := (S.center_list_eq w x y).trans (S.center_prefix w x y)
  have hg (x y : S.Row) := (S.column_injective w).eq_iff.trans (S.nextRows.top_eq x y).symm
  have he := (Nat.card_congr (observedFiber S.nextRows S.wide le_rfl _ _ hf hg j)).trans
    (S.nextRows.fiber_card S.wide le_rfl _)
  rw [Nat.succ_sub_succ_eq_sub] at he
  exact he

theorem birth_columns (hu : S.u = S.r+1) (j : S.Row) :
    Nat.card (Refinements (S.centerList w) (S.columnList w) j) = S.B := by
  rw [S.within_center,show S.u-S.r = 1 by omega,pow_one]

theorem stay_columns (hu : S.u = S.r) (j : S.Row) :
    Nat.card (Refinements (S.centerList w) (S.columnList w) j) = 1 := by
  rw [S.within_center,hu,Nat.sub_self,pow_zero]

end Stage
end ToralAbC.Nested.Scheduled
