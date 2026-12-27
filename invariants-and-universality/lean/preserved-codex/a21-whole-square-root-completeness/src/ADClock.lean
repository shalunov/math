import A21Jitter
import CHFlat

/-! Feed the whole native row and copy index to the forecaster. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Descent
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
variable {n : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)

abbrev Tick (l : ℕ) := Mixed.Clock (radix n) (digits B.ranks) l

def coord (j : B.Out) (c : B.Cell) (i : B.Ix) := Feldman.exponent (B.idAt j c i)

theorem coord_eq {j k : B.Out} {c d : B.Cell} {i u : B.Ix}
    (h : coord B j c i = coord B k d u) : B.idAt j c i = B.idAt k d u := by
  have he := congrArg Fin.val h
  simp only [coord,Feldman.exponent,Feldman.scale] at he
  exact Fin.ext (by omega)

variable {l : ℕ}

def atTick (x : Tick B l) : B.Time := finProdFinEquiv (x.divNat, (0:Fin 1))

theorem atTick_val (x : Tick B l) : (atTick B x).val = x.val/l := by
  simp only [atTick,finProdFinEquiv_apply_val,Fin.val_zero,one_mul,zero_add]
  rfl

theorem atTick_one (x : B.Time) : atTick B (l:=1) x = x := by
  apply Fin.ext
  exact (atTick_val B (l:=1) x).trans (Nat.div_one _)

theorem coordinate_read (j : B.Out) (c : B.Cell) (i : B.Ix) (x : Tick B l) :
    B.axis j c i (atTick B x) =
      toggle (B.flipAt i (B.select j c i)) (Mixed.pattern (coord B j c i) x) := by
  unfold Channel.Bank.axis
  erw [order_pattern]
  apply (toggle _).congr_arg
  apply Fin.ext
  erw [Feldman.formula,Mixed.formula,atTick_val,one_mul,Nat.div_div_eq_div_mul]
  rfl

def unpackRow (j : B.Out) (c : B.Cell) (u : B.Ix → Fin (radix n)) :=
  B.chart.symm (B.offset j c,fun i => toggle (B.flipAt i (B.select j c i)) (u i))

theorem unpackRow_read (j : B.Out) (c : B.Cell) (x : Tick B l) :
    unpackRow B j c (Mixed.observe (coord B j c) x).2 =
      B.atom j c (atTick B x) := by
  apply B.chart.injective
  rw [unpackRow,apply_symm_apply,B.chart_atom]
  exact Prod.ext rfl (funext fun i => (coordinate_read B j c i x).symm)

theorem radix_even (m : ℕ) : 2 ∣ radix m := by
  have h := room m
  exact dvd_pow_self 2 (by omega : dim m - m ≠ 0)

end ToralAbC.Nested.Descent
