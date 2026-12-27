import CHPairs

/-! Exact physical list and actual ToralAbC.Words. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

theorem pack_three {d b l : ℕ} (i : Fin d) (j : Fin b) (z : Fin l) :
    finCongr (Nat.mul_assoc d b l).symm (finProdFinEquiv (i,finProdFinEquiv (j,z))) =
      finProdFinEquiv (finProdFinEquiv (i,j),z) := by
  apply Fin.ext
  simp only [finCongr_apply,Fin.val_cast,finProdFinEquiv_apply_val]
  ring

namespace Bank
variable {n : ℕ} {a : Angle} {s : Pos} (B : Bank n a s)

theorem ordered (j : B.Out) (p : Fin B.k) :
    B.physical j p = B.emit j (finCongr B.columns p) := by
  obtain ⟨⟨d,i⟩,rfl⟩ := (finProdFinEquiv (m:=Twist.blocks n a.q) (n:=B.c.val)).surjective p
  obtain ⟨⟨g,v,xy,z⟩,rfl⟩ := B.place.surjective i
  rw [B.physical_at,panel,symm_apply_apply]
  let w := finProdFinEquiv (g,finProdFinEquiv (v,finProdFinEquiv xy))
  have he : finCongr B.columns (finProdFinEquiv (d,B.place (g,v,xy,z))) =
      finProdFinEquiv (B.cell d g v xy,z) := pack_three d w z
  rw [he,B.at_cell]

theorem ordered_list (j : B.Out) : List.ofFn (B.physical j) = B.line j := by
  apply List.ext_getElem
  · rw [List.length_ofFn,B.line_length,B.columns]
  · intro i hi hj
    simp only [line,List.getElem_ofFn,B.ordered]
    rfl

theorem flat (j : B.Out) : Flat (B.physical j) := by
  have h (d : Fin (Twist.blocks n a.q)) : Flat (B.panel j d) :=
    first_flat _ (B.physical_pair j d)
  exact (flat_rows (f:=B.panel j) h).reindex finProdFinEquiv.symm

theorem mult : s.val^2 ∣ B.c.val := by
  rw [sq]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _

def entry (past : List (Pos × Pos × Pos)) : Words Bits n a s where
  c := B.c
  mult := B.mult
  ratio := B.F.grid.ratio
  even := B.F.grid.even
  lower := Variable.Frame.floorEll n past
  divisor := ⟨1,by decide⟩
  letters _ z := B.physical (B.F.newCode z.2) z.1
  uniform _ := by
    intro j x
    have h := B.flat (B.F.newCode j) x
    rw [Fintype.card_fin,Fintype.card_fin] at h
    exact Nat.eq_div_of_mul_eq_left s.property.ne' h

theorem exact_pairs (past : List (Pos × Pos × Pos)) (w : Word Bits (n+1))
    (j : B.F.New) (d : Fin (Twist.blocks n a.q)) (x y : Fin s.val) :
    Fintype.card {i : Fin B.c.val //
      ((B.entry past).letters w (finProdFinEquiv (d,i),j),
        (B.entry past).letters w (finProdFinEquiv (finRotate _ d,i),j)) = (x,y)} =
        B.c.val / s.val^2 := by
  have hf : Flat (fun i : Fin B.c.val =>
      (B.physical (B.F.newCode j) (finProdFinEquiv (d,i)),
       B.physical (B.F.newCode j) (finProdFinEquiv (finRotate _ d,i)))) := by
    simp only [B.physical_at]
    exact B.physical_pair _ _
  have he := hf (x,y)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← sq] at he
  exact Nat.eq_div_of_mul_eq_left (pow_pos s.property 2).ne' he

end Bank

end ToralAbC.Nested.Channel
