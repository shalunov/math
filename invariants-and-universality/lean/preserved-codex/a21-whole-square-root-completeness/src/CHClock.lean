import CHScan
import PTRoster

/-! Absolute occurrence clocks for the actual input to the twist.
A copy is counted even if its label agrees with the preceding one. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

def clock (c x : ℕ) : B.Cell := ⟨x/(B.L*c)%B.cells,Nat.mod_lt _ B.cells_pos⟩
def tick (c x : ℕ) : B.Time := ⟨x/c%B.L,Nat.mod_lt _ B.Lpos⟩
def readAt (j : B.Out) (c x : ℕ) := B.atom j (B.clock c x) (B.tick c x)

theorem clock_formula {c x : ℕ} (z : Fin B.k) (hz : z.val = x/c%B.k) (j : B.Out) :
    B.physical j z = B.readAt j c x := by
  rw [B.ordered,emit,readAt]
  let y := finCongr B.columns z
  have hy : y.val = x/c%(B.cells*B.L) := hz.trans (by rw [B.columns])
  have h₁ : y.divNat = B.clock c x := by
    apply Fin.ext
    change y.val/B.L = x/(B.L*c)%B.cells
    rw [hy,Nat.mod_mul_left_div_self,Nat.div_div_eq_div_mul,mul_comm c]
  have h₂ : y.modNat = B.tick c x := by
    apply Fin.ext
    change y.val%B.L = x/c%B.L
    rw [hy,Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
  rw [h₁,h₂]

theorem span_eq (c : ℕ) : span (radix n) B.ranks c = B.L*c := by
  simp only [L,span,mul_one]

theorem raw_tick (c x : ℕ) (j : B.Out) (i : B.Ix) :
    (pattern (s:=radix n) (T:=1) (B.idAt j (B.clock c x) i) (B.tick c x)).val =
      stream (radix n) c (B.extendId j i) x := by
  have he : B.extendId j i (x/span (radix n) B.ranks c) = B.idAt j (B.clock c x) i := by
    rw [B.span_eq]; rfl
  erw [formula,stream,he]
  conv_rhs => rw [B.span_eq]
  let a := (B.idAt j (B.clock c x) i).val
  change (x/c%B.L / (1*radix n^(2*(a+1)))) % radix n =
    (x%(B.L*c) / (c*radix n^(2*(a+1)))) % radix n
  rw [one_mul,← Nat.div_div_eq_div_mul (x%(B.L*c)) c,Nat.mod_mul_left_div_self]

theorem same_tick (c x y : ℕ) (j : B.Out) (i : B.Ix)
    (h : x/span (radix n) B.ranks c = y/span (radix n) B.ranks c) :
    (stream (radix n) c (B.extendId j i) x = stream (radix n) c (B.extendId j i) y ↔
      B.topAt i (B.readAt j c x) = B.topAt i (B.readAt j c y)) := by
  rw [B.span_eq] at h
  have he : B.clock c x = B.clock c y := Fin.ext (congrArg (·%B.cells) h)
  rw [← B.raw_tick,← B.raw_tick,topAt,topAt,readAt,readAt,B.field,B.field,he]
  simp only [axis,Fin.val_inj]
  erw [order_pattern,order_pattern,Equiv.apply_eq_iff_eq]

theorem rank_ne (j k : B.Out) (d f : B.Cell) (i : B.Ix) (z w : B.Time)
    (hne : B.select j d i ≠ B.select k f i)
    (he : B.F.oldCode (B.atom j d z) i = B.F.oldCode (B.atom k f w) i) :
    B.idAt j d i ≠ B.idAt k f i := by
  intro eq
  obtain ⟨_,ha,hb⟩ := B.id_fields eq
  have ht := congrArg B.tupleAt hb
  rw [B.tuple_toggle,B.tuple_toggle] at ht
  have hx := congrArg (split (prior n)) he
  rw [B.field,B.field] at hx
  have hl := (Prod.mk.inj hx).1
  rw [offset,offset,ht] at hl
  exact hne ((split (nextBound n)).injective (Prod.ext (add_left_cancel hl) ha))

end Bank

end ToralAbC.Nested.Channel
