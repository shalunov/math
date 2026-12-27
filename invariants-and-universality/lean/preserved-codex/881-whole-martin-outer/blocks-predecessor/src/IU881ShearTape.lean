import IU881ShearMachine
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

def shearBit (a b w t : N M) (x : Real M) (i : N M) :=
  let k := seek a w i
  if i < lineSlot a w k then bit x i
  else bx (bit x i) (bx (bit x (lineSlot b w k)) (carry a b w t x k))

def shear (a b w t : N M) (x : Real M) := tape (shearBit a b w t x)

theorem shear_fn (a b w t : N M) (v : RV A y) : FnV A (fun s => shearBit a b w t (y s)) := by
  have i := Num.norm (V.last A)
  have j := seekV a w i
  have g := v.up.bit.call i
  exact Num.cond (i.lt (lineSlotV a w j)) g
    (g.bx ((v.up.bit.call (lineSlotV b w j)).bx (carryV a b w t v.up j)))

theorem shearV (a b w t : N M) (v : RV A y) : RV A (fun s => shear a b w t (y s)) :=
  (shear_fn a b w t v).tape

theorem shear_computable (a b t : N M) (s : 0 < w) (x : Real M) : TLe (shear a b w t x) x := by
  have g := (shear_fn a b w t (A:=base M) (RV.const x)).internal M.empty
  open Computes in
    have u := self (bitIn x)
    have k := computable_seek (bit x) a s
    have h : Computes (bit x) (shearBit a b w t x) :=
      ident.iflt (computable_slot a w k) u
        (u.bx ((u.ap (computable_slot b w k)).bx (computable_carry a b w t x k)))
    exact h.bool.cong (fun i => (g.bit_tape i).symm)

theorem bx_normal (i j : N M) : IU823FO.bool (bx i j) = bx i j := by
  unfold bx
  split
  · exact bb _
  split <;> simp

theorem shear_bit (a b w t : N M) (x : Real M) (i : N M) :
    bit (shear a b w t x) i = shearBit a b w t x i := by
  have h : Inside (shearBit a b w t x) :=
    (shear_fn a b w t (A:=base M) (RV.const x)).internal M.empty
  rw [shear,h.bit_tape,shearBit]
  split
  · exact bit_bool _ _
  exact bx_normal _ _

theorem shear_dst (a b t k : N M) (s : 0 < w) (x : Real M) :
    bit (shear a b w t x) (lineSlot a w k) =
      bx (bit x (lineSlot a w k)) (bx (bit x (lineSlot b w k)) (carry a b w t x k)) := by
  simp only [shear_bit,shearBit,seek_hit a k s,ite_eq_right (ir _)]

theorem shear_fixed (a b t i : N M) (s : 0 < w) (x : Real M)
    (h : ∀ k, i ≠ lineSlot a w k) : bit (shear a b w t x) i = bit x i := by
  rw [shear_bit,shearBit]
  exact ite_eq_left ((seek_min a i s).1.resolve_left (h _))

def slot (l w a : N M) := l ≤ a ∧ a < plus l w

theorem slot_low (h : slot l w a) (i : N M) : lineSlot l w i ≤ lineSlot a w i := monoL _ h.1

theorem slot_high (h : slot l w a) (i : N M) : lineSlot a w i < lineSlot l w (S i) := by
  unfold lineSlot
  rw [mul_succ,comm (IU862.Native.Arithmetic.times w i) w,← IU821FO.add_assoc,comm (plus l _),comm a]
  exact strictR _ h.2

theorem slot_before {i' : N M} (h : slot l w a) (s : 0 < w) (v : i' < k) :
    lineSlot a w i' < lineSlot l w k := by
  have e := line_le l s (Sle.mpr v)
  exact Classical.byContradiction fun p => by
    have u := (total _ _).resolve_right p
    exact ir _ (llt (ll e u) (slot_high h _))

theorem slot_lt (h : slot l w a) (s : 0 < w) (i k : N M) :
    lineSlot a w i < lineSlot l w k ↔ i < k := by
  refine ⟨fun v => ?_,fun u => slot_before h s u⟩
  exact (total k i).resolve_left (fun p => ir _ (llt (ll (line_le l s p) (slot_low h i)) v))

theorem slot_neq (h : slot l w a) (g : slot l w b) (s : 0 < w) (p : a ≠ b)
    (i j : N M) : lineSlot a w i ≠ lineSlot b w j := by
  intro e
  rcases total i j with (rfl|r)|r
  · unfold lineSlot at e
    rw [comm a,comm b] at e
    exact p (cancel e)
  · have t := slot_before h s r
    rw [e] at t
    exact ir _ (llt (slot_low g _) t)
  have t := slot_before g s r
  rw [← e] at t
  exact ir _ (llt (slot_low h _) t)

end IU881.Freeze.Block
