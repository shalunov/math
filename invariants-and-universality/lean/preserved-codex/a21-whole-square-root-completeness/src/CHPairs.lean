import CHFlat

/-! Ordered stripe addresses and exact cyclic pairs at the physical clock. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

theorem joint (j : B.Out) (d : Fin (Twist.blocks n a.q))
    (g : Fin B.F.groups.val) (v : B.F.Block) :
    Flat fun x : (Fin s.val × Fin s.val) × B.Time =>
      (B.atom j (B.cell d g v x.1) x.2, B.atom j (B.cell (finRotate _ d) g v x.1) x.2) := by
  have hd : d ≠ finRotate _ d := fun h => Refinement.cyclic (d := d)
    (stripe_even n a) (congrArg (fun t : Fin _ => t.val % 2) h)
  have h (xy : Fin s.val × Fin s.val) :=
    B.pair_high j (B.cell d g v xy) (B.cell (finRotate _ d) g v xy)
      (fun he => hd (congrArg Prod.fst (B.address.injective he)))
      ((B.cell_block _ _ _ _).trans (B.cell_block _ _ _ _).symm)
  have hf := Refinement.refine_pair (B.pair_low j d g v) h
  have he (b : Fin (Twist.blocks n a.q)) (xy : Fin s.val × Fin s.val) (z : B.Time) :
      B.atom j (B.cell b g v xy) z =
        B.chart.symm (B.offset j (B.cell b g v xy),B.upper j (B.cell b g v xy) z) := by
    rw [← B.chart_atom,symm_apply_apply]
  simp only [he]
  exact hf.rename (prodCongr B.chart.symm B.chart.symm)

def c : Pos := ⟨B.strip * B.L,Nat.mul_pos B.strip_pos B.Lpos⟩
abbrev k := Twist.blocks n a.q * B.c.val
theorem columns : B.k = B.cells * B.L := (Nat.mul_assoc _ _ _).symm

def place : (Fin B.F.groups.val × B.F.Block × ((Fin s.val × Fin s.val) × B.Time)) ≃
    Fin B.c.val :=
  ((prodCongr (Equiv.refl _) ((prodCongr (Equiv.refl _) (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _).symm)).trans (Equiv.prodAssoc _ _ _).symm).trans
    ((prodCongr ((prodCongr (Equiv.refl _)
      ((prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans finProdFinEquiv)
      (Equiv.refl _)).trans finProdFinEquiv)

def panel (j : B.Out) (d : Fin (Twist.blocks n a.q)) (i : Fin B.c.val) :=
  let x := B.place.symm i
  B.atom j (B.cell d x.1 x.2.1 x.2.2.1) x.2.2.2

def physical (j : B.Out) (z : Fin B.k) :=
  B.panel j z.divNat z.modNat

theorem physical_at (j : B.Out) (d : Fin (Twist.blocks n a.q)) (i : Fin B.c.val) :
    B.physical j (finProdFinEquiv (d,i)) = B.panel j d i := by
  change B.panel j (finProdFinEquiv.symm (finProdFinEquiv (d,i))).1
    (finProdFinEquiv.symm (finProdFinEquiv (d,i))).2 = _
  rw [symm_apply_apply]

theorem physical_pair (j : B.Out) (d : Fin (Twist.blocks n a.q)) :
    Flat fun z : Fin B.c.val => (B.panel j d z,B.panel j (finRotate _ d) z) := by
  let f (g : Fin B.F.groups.val) (v : B.F.Block) (x : (Fin s.val × Fin s.val) × B.Time) :=
    (B.atom j (B.cell d g v x.1) x.2,B.atom j (B.cell (finRotate _ d) g v x.1) x.2)
  have hf := flat_rows (f:=fun g (x : B.F.Block × _) => f g x.1 x.2)
    (fun g => flat_rows (f:=f g) (B.joint j d g))
  exact hf.reindex B.place.symm

end Bank
end ToralAbC.Nested.Channel
