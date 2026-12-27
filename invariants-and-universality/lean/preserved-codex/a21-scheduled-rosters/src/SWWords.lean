import SWTranslation

/-! The final address coordinate repeats the permutation indexed by the
preceding coordinates. Balance is computed on the original column type. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Scheduled
open Graded

namespace Stage
variable {n : ℕ} {a : Angle} {s : Pos} (S : Stage n a s)

open Symbolic

def pair (j : S.Row) (v : S.Block) (l : S.Slot) (z : Fin s.val × Fin s.val) :=
  S.translation j v l z.1

def chunk (j : S.Row) (v : S.Block) (z : S.Tail) := S.pair j v z.1 z.2

def group (j : S.Row) (z : S.Block × S.Tail) := S.chunk j z.1 z.2

def atAddress (j : S.Row) (z : S.Address) : Fin s.val := S.group j z.2

theorem pair_flat (j : S.Row) (v : S.Block) (l : S.Slot) : Flat (S.pair j v l) :=
  (Refinement.flat_perm (S.translation j v l)).drop (Fin s.val)

theorem chunk_flat (j : S.Row) (v : S.Block) : Flat (S.chunk j v) :=
  flat_rows (f := S.pair j v) (S.pair_flat j v)

theorem group_flat (j : S.Row) : Flat (S.group j) :=
  flat_rows (f := S.chunk j) (S.chunk_flat j)

theorem address_flat (j : S.Row) : Flat (S.atAddress j) :=
  flat_rows (f := fun _ : Fin S.J => S.group j) (fun _ => S.group_flat j)

def letters (z : Slots S.k s.val S.ratio.val) : Fin s.val :=
  S.atAddress z.2 (S.pack.symm z.1)

theorem balanced : Balanced (k := S.k) (s := s.val) (d := S.ratio.val) S.letters := by
  intro j x
  have h := ((S.address_flat j).reindex S.pack.symm) x
  rw [Fintype.card_fin,Fintype.card_fin] at h
  exact Nat.eq_div_of_mul_eq_left s.property.ne' h

def words : Words Bits n a s where
  c := S.c
  mult := S.mult
  ratio := S.ratio
  even := S.even
  lower := 0
  divisor := ⟨1,by decide⟩
  letters _ := S.letters
  uniform _ := S.balanced

variable (w : Word Bits (n+1))

def read (j : S.Row) (i : Fin S.k) : Fin s.val := S.words.letters w (i,j)

theorem read_place (j : S.Row) (g : Fin S.J) (v : S.Block) (l : S.Slot) (x y : Fin s.val) :
    S.read w j (S.place g v l x y) = S.translation j v l x := by
  change S.atAddress j (S.pack.symm (S.place g v l x y)) = _
  rw [S.decode_place]
  rfl

theorem slot_count (j : S.Row) (g : Fin S.J) (v : S.Block) (l : S.Slot) (t : Fin s.val) :
    Fintype.card {z : Fin s.val × Fin s.val // S.read w j (S.place g v l z.1 z.2) = t} =
      s.val := by
  simp only [S.read_place]
  have h := ((Refinement.flat_perm (S.translation j v l)).drop (Fin s.val)) t
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  exact Nat.eq_of_mul_eq_mul_right s.property h

theorem exact_count (j : S.Row) (t : Fin s.val) :
    Fintype.card {i : Fin S.k // S.read w j i = t} = S.J * S.N * S.L.val * s.val :=
  ((S.words.uniform w) j t).trans S.multiplicity

theorem receiver (i : Fin S.k) (j : S.Row) :
    rowLabel (k := S.k) (s := s.val) (d := S.ratio.val) (S.words.instruction.perm w (i,j)) =
      S.read w j i :=
  S.words.reads w (i,j)

end Stage
end ToralAbC.Nested.Scheduled
