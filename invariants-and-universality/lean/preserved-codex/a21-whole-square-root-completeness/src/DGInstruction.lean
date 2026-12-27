import DGModes

/-! Both tests appear within one native word on the actual stripe grid.
The group index is common to adjacent stripes, including the wrap. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) {n : ℕ} {a : Angle} {s : Pos} (B : Channel.Bank n a s)

def stream (j : B.Out) (z : B.Col) := B.emit (useChart T B (switch B z.divNat) j) z
def physical (j : B.Out) (z : Fin B.k) := stream T B j (finCongr B.columns z)

theorem at_cell (j : B.Out) (c : B.Cell) (z : B.Time) :
    stream T B j (finProdFinEquiv (c,z)) =
    B.atom (useChart T B (switch B c) j) c z := by
  have hx : (finProdFinEquiv (c,z)).divNat = c :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (c,z))
  rw [stream,hx,B.at_cell]

theorem packed (j : B.Out) (d : Fin (Twist.blocks n a.q)) (g : Fin B.F.groups.val)
    (v : B.F.Block) (xy : Fin s.val × Fin s.val) (z : B.Time) :
    physical T B j (finProdFinEquiv (d,B.place (g,v,xy,z))) =
      B.atom (useChart T B (mode g) j) (B.cell d g v xy) z := by
  let w := finProdFinEquiv (g,finProdFinEquiv (v,finProdFinEquiv xy))
  have he : finCongr B.columns (finProdFinEquiv (d,B.place (g,v,xy,z))) =
      finProdFinEquiv (B.cell d g v xy,z) := pack_three d w z
  rw [physical,he,at_cell,switch,group_cell]

theorem adjacent (j : B.Out) (d : Fin (Twist.blocks n a.q)) :
    Flat fun z : Fin B.c.val =>
      (physical T B j (finProdFinEquiv (d,z)),physical T B j (finProdFinEquiv (finRotate _ d,z))) := by
  let f (g : Fin B.F.groups.val) (v : B.F.Block) (x : (Fin s.val × Fin s.val) × B.Time) :=
    (B.atom (useChart T B (mode g) j) (B.cell d g v x.1) x.2,
      B.atom (useChart T B (mode g) j) (B.cell (finRotate _ d) g v x.1) x.2)
  have hf := flat_rows (f:=fun g (x : B.F.Block × _) => f g x.1 x.2)
    (fun g => flat_rows (f:=f g) (B.joint (useChart T B (mode g) j) d g))
  have hh := hf.reindex B.place.symm
  convert hh using 1
  funext z
  obtain ⟨⟨g,v,xy,w⟩,rfl⟩ := B.place.surjective z
  simp only [packed,symm_apply_apply]; rfl

theorem flat (j : B.Out) : Flat (physical T B j) := by
  let f := fun d : Fin (Twist.blocks n a.q) =>
    fun z : Fin B.c.val => physical T B j (finProdFinEquiv (d,z))
  have h := flat_rows (f:=f) (fun d => first_flat _ (adjacent T B j d))
  have hh := h.reindex finProdFinEquiv.symm
  convert hh using 1
  funext z
  change physical T B j z = physical T B j (finProdFinEquiv (finProdFinEquiv.symm z))
  rw [apply_symm_apply]

def words (past : List (Pos × Pos × Pos)) : Words Bits n a s where
  c := B.c
  mult := B.mult
  ratio := B.F.grid.ratio
  even := B.F.grid.even
  lower := Variable.Frame.floorEll n past
  divisor := ⟨1,by decide⟩
  letters _ z := physical T B (B.F.newCode z.2) z.1
  uniform _ := by
    intro j x
    have h := flat T B (B.F.newCode j) x
    rw [Fintype.card_fin,Fintype.card_fin] at h
    exact Nat.eq_div_of_mul_eq_left s.property.ne' h

theorem native_read (past : List (Pos × Pos × Pos)) (w : Word Bits (n+1))
    (j : B.F.New) (z : B.Col) :
    rowLabel (k:=B.k) (s:=s.val) (d:=B.F.grid.ratio.val)
      ((words T B past).instruction.perm w ((finCongr B.columns).symm z,j)) =
      stream T B (B.F.newCode j) z := by
  refine ((words T B past).reads w _).trans ?_
  change physical T B (B.F.newCode j) _ = _
  rw [physical,apply_symm_apply]

end ToralAbC.Nested.DualGauge
