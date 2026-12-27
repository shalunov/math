import IU881TaggedEstimate
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}

def addDigit (a w : N M) (x : Real M) (i z : N M) :=
  z +ₘ pow i *ₘ bit x (lineSlot a w i)
def row (a w : N M) (x : Real M) (k : N M) := iter 0 (addDigit a w x) k

theorem digit_step (a w : N M) (x : Real M) : Step (addDigit a w x) :=
  fun i z => z.add (numTimes (dyadicV i) ((RV.const x).bit.call (lineSlotV a w i)))

theorem rowV (a w : N M) (v : RV A y) (p : Num A i) :
    Num A (fun t => row a w (y t) (i t)) := by
  apply Num.iter (s:=fun t => addDigit a w (y t)) (Num.const _) p
  let j := (Num.norm (V.last A)).up
  exact (Num.norm (V.last _)).add (numTimes (dyadicV j) (v.up.up.bit.call (lineSlotV a w j)))

theorem row_zero (a w : N M) (x : Real M) : row a w x 0 = 0 := iter_zero _ (digit_step a w x)
theorem row_next (a w : N M) (x : Real M) (k : N M) :
    row a w x (S k) = row a w x k +ₘ pow k *ₘ bit x (lineSlot a w k) :=
  iter_succ _ (digit_step a w x) _

theorem row_bound (a w : N M) (x : Real M) (k : N M) : row a w x k < pow k := by
  apply D.ind (r:=fun k => row a w x k < pow k) _ _ _ k
  · let i := Num.norm (V.root M)
    exact (rowV a w (RV.const _) i).lt (dyadicV i)
  · rw [row_zero]; exact pow_pos _
  intro i h
  rw [row_next,pow_next]
  rcases two_bits x (lineSlot a w i) with e|e
  · rw [e,IU862.Native.Arithmetic.mul_zero,p0]
    exact tll h (leP _ _)
  rw [e,IU862.Native.Arithmetic.mul_one]
  exact add_strict_left _ h

theorem row_eq (a w : N M) (x z : Real M) (k : N M) :
    row a w x k = row a w z k ↔ ∀ i, i < k → bit x (lineSlot a w i) = bit z (lineSlot a w i) := by
  apply D.ind (r:=fun k => row a w x k = row a w z k ↔ ∀ i, i < k →
    bit x (lineSlot a w i) = bit z (lineSlot a w i)) _ _ _ k
  · let i := Num.norm (V.root M)
    let j := Num.norm (V.last (base M))
    apply D.iff ((rowV a w (RV.const _) i).eq (rowV a w (RV.const _) i))
    apply D.allN
    exact (j.lt i.up).imp (((RV.const x).bit.call (lineSlotV a w j)).eq
      ((RV.const z).bit.call (lineSlotV a w j)))
  · rw [row_zero,row_zero]; exact iff_of_true rfl (fun i h => (lt0 _ h).elim)
  intro i ih
  rw [row_next,row_next]
  constructor
  · intro h
    have g : bit x (lineSlot a w i) = bit z (lineSlot a w i) := by
      rcases two_bits x (lineSlot a w i) with e|e <;> rcases two_bits z (lineSlot a w i) with t|t
      · exact e.trans t.symm
      · rw [e,t,IU862.Native.Arithmetic.mul_zero,IU862.Native.Arithmetic.mul_one,p0] at h
        exact (ne_of_lt (tll (row_bound a w x i) (leQ _ _)) h).elim
      · rw [e,t,IU862.Native.Arithmetic.mul_zero,IU862.Native.Arithmetic.mul_one,p0] at h
        exact (ne_of_lt (tll (row_bound a w z i) (leQ _ _)) h.symm).elim
      exact e.trans t.symm
    rw [g,comm (row a w x i),comm (row a w z i)] at h
    intro j l
    rcases ltS.mp l with rfl|l
    · exact g
    exact ih.mp (cancel h) j l
  intro h
  rw [ih.mpr (fun j l => h j (trans l (next _))),h i (next _)]

def pack (M : Model.{u}) : Nat → (Nat → N M) → N M
  | 0,_ => 0
  | m+1,f => cp (f 0) (pack M m (fun i => f (i+1)))

theorem packV {F : Γ → Nat → N M} (m : Nat) (v : ∀ r, Num A (fun t => F t r)) :
    Num A (fun t => pack M m (F t)) := by
  induction m generalizing F with
  | zero => exact Num.const _
  | succ m ih => exact (v 0).cp (ih (F:=fun t r => F t (r+1)) fun i => v _)

theorem pack_axis (p : r < m) (f : Nat → N M) : axis r (pack M m f) = f r := by
  induction m generalizing r f with
  | zero => omega
  | succ m ih =>
    cases r with
    | zero => rw [axis,pack,lo_cp]
    | succ r => rw [axis,pack,hi_cp,ih (Nat.lt_of_succ_lt_succ p)]

theorem pack_grid (f : Nat → N M) (t : ∀ r, f r < pow k) (m : Nat) : grid m k (pack M m f) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => exact grid_cp.mpr ⟨t _,ih _ (fun _ => t _)⟩

def rows (l : N M) (m : Nat) (k : N M) (x : Real M) :=
  pack M m (fun r => row (l +ₘ width M r) (width M m) x k)

theorem rowsV (l : N M) (m : Nat) (g : Num A i) (v : RV A y) :
    Num A (fun t => rows l m (i t) (y t)) :=
  packV (F:=fun t r => row (l +ₘ width M r) (width M m) (y t) (i t)) _ (fun _ => rowV _ _ v g)

theorem rows_mem (l : N M) (m : Nat) (k : N M) (x : Real M) : grid m k (rows l m k x) :=
  pack_grid _ (fun _ => row_bound _ _ _ _) _

theorem rows_axis (l : N M) (p : r < m) (k : N M) (x : Real M) :
    axis r (rows l m k x) = row (l +ₘ width M r) (width M m) x k := pack_axis p _
end IU881.Freeze.Block.Fourier
