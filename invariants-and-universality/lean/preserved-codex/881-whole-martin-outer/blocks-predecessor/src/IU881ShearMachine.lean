import IU881BlockSeries
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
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

open IU823FO.Machine
variable {o f₁ : Fn M}

theorem computable_slot (a w : N M) (h : Computes o f₁) :
    Computes o (fun i => lineSlot a w (f₁ i)) :=
  open Computes in
    (kon a).add (loop (s:=fun _ _ r => plus r w) h (kon 0) (ident.right.right.add (kon w)))

def seek (a w i : N M) :=
  pick 0 (Smallest (fun k => i ≤ lineSlot a w k))

theorem seekV (a w : N M) (h : Num A i) : Num A (fun t => seek a w (i t)) := by
  apply Num.pick
  have k := Num.norm (V.last A)
  apply D.and (h.up.le (lineSlotV a w k))
  apply D.allN
  have j := Num.norm (V.last A.up)
  exact (j.lt k.up).imp (h.up.up.le (lineSlotV a w j)).neg

theorem seek_min (a i : N M) (s : 0 < w) :
    Smallest (fun k => i ≤ lineSlot a w k) (seek a w i) := by
  have g : i ≤ lineSlot a w i := by
    apply D.ind (r:=fun n => n ≤ lineSlot a w n) _ (zle _) _ i
    · have u := Num.norm (V.root M)
      exact u.le (lineSlotV a w u)
    exact fun _ u => Sle.mpr (llt u (line_strict a s (next _)))
  obtain ⟨z,u⟩ := Machine.least (P:=fun k => i ≤ lineSlot a w k)
    ((Num.const _).le (lineSlotV a w (Num.norm (V.root M)))) ⟨i,g⟩
  rw [seek,pick_spec u (fun _ v => v.eq u)]
  exact u

theorem seek_hit (a k : N M) (s : 0 < w) : seek a w (lineSlot a w k) = k := by
  apply (seek_min a _ s).eq
  exact ⟨.inl rfl,fun _ v g => (ne_of_lt (llt g (line_strict a s v))) rfl⟩

theorem computable_seek (o : Fn M) (a : N M) (s : 0 < w) : Computes o (seek a w) := by
  open Computes in
    apply search (ident.left.cut (computable_slot a w ident.right))
    intro i
    have u := seek_min a i s
    simp only [lo_cp,hi_cp,cut_le]
    exact ⟨u.1,fun j h e => u.2 j h ((cut_le _ _).mp e)⟩

/-- t=1 adds the source, t=0 subtracts the source. The carry or
borrow is propagated only by the lower digits of these two lines. -/
def nextCarry (t dst src r : N M) :=
  if bx src r = 0 then src else if bx dst t = 0 then 1 else 0

def stepCarry (a b w t : N M) (x : Real M) (k r : N M) :=
  nextCarry t (bit x (lineSlot a w k)) (bit x (lineSlot b w k)) r

def carry (a b w t : N M) (x : Real M) (k : N M) :=
  iter 0 (stepCarry a b w t x) k

theorem stepV (a b w t : N M) (v : RV A y) (u : Num A i) (r : Num A j) :
    Num A (fun h => stepCarry a b w t (y h) (i h) (j h)) := by
  have e := v.bit.call (lineSlotV a w u)
  have f := v.bit.call (lineSlotV b w u)
  exact Num.cond ((f.bx r).eq (Num.const _)) f
    (Num.cond ((e.bx (Num.const t)).eq (Num.const _)) (Num.const _) (Num.const _))

theorem stepOK (a b w t : N M) (x : Real M) : Step (stepCarry a b w t x) :=
  fun u v => stepV a b w t (RV.const x) u v

theorem carryV (a b w t : N M) (v : RV A y) (u : Num A i) :
    Num A (fun h => carry a b w t (y h) (i h)) :=
  Num.iter (s:=fun h => stepCarry a b w t (y h)) (Num.const _) u
    (stepV a b w t v.up.up (Num.norm (V.last A)).up (Num.norm (V.last A.up)))

theorem carry_zero (a b w t : N M) (x : Real M) : carry a b w t x 0 = 0 :=
  iter_zero _ (stepOK _ _ _ _ _)

theorem carry_succ (a b w t : N M) (x : Real M) (k : N M) :
    carry a b w t x (S k) = nextCarry t (bit x (lineSlot a w k)) (bit x (lineSlot b w k))
      (carry a b w t x k) := iter_succ _ (stepOK _ _ _ _ _) _

theorem computable_carry (a b w t : N M) (x : Real M) (h : Computes (bit x) f₁) :
    Computes (bit x) (fun i => carry a b w t x (f₁ i)) := by
  open Computes in
    apply loop (s:=fun _ => stepCarry a b w t x) h (kon _)
    have f := (self (bitIn x)).ap (computable_slot b w ident.right.left)
    have g := (self (bitIn x)).ap (computable_slot a w ident.right.left)
    exact (f.bx ident.right.right).ifz f ((g.bx (kon t)).ifz (kon _) (kon _))

end IU881.Freeze.Block
