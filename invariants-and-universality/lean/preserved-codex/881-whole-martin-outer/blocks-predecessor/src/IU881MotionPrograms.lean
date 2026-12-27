import IU881FiniteBound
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

def addCarry (a w t : N M) (x : Real M) (k : N M) :=
  iter 1 (fun i v => if bx (bit x (lineSlot a w i)) t = 0 then v else 0) k

theorem addCarry_step (a w t : N M) (x : Real M) :
    Step (fun i v => if bx (bit x (lineSlot a w i)) t = 0 then v else 0) :=
  fun i v => Num.cond ((((RV.const x).bit.call (lineSlotV a w i)).bx (Num.const t)).eq
    (Num.const _)) v (Num.const _)

theorem addCarry_eq (a w : N M) {t : N M} (p : t = 0 ∨ t = 1) (x : Real M) (k : N M) :
    addCarry a w t x k = if carries a w t k x then 1 else 0 := by
  apply D.ind (r:=fun i => addCarry a w t x i = if carries a w t i x then 1 else 0) _ _ _ k
  · have i := Num.norm (V.root M)
    have v : Num (base M) (fun z => addCarry a w t x (asN M z)) :=
      Num.iter (s:=fun _ i v => if bx (bit x (lineSlot a w i)) t = 0 then v else 0)
        (Num.const _) i (addCarry_step a w t x (Num.norm (V.last (base M))).up
          (Num.norm (V.last (base M).up)))
    exact v.eq (Num.cond (carries_code a w t i (RV.const x)) (Num.const _) (Num.const _))
  · exact (iter_zero _ (addCarry_step a w t x)).trans (ite_eq_left (fun i u => (lt0 i u).elim)).symm
  intro i h
  unfold addCarry at *
  rw [iter_succ _ (addCarry_step a w t x),h,carries_step]
  rcases two_bits x (lineSlot a w i) with y|y <;> rcases p with rfl|rfl <;>
    simp [y,bx,nz,Ne.symm nz]

theorem computable_addCarry (a w t : N M) (x : Real M) {f : Fn M} (p : Computes (bit x) f) :
    Computes (bit x) (fun i => addCarry a w t x (f i)) :=
  open Computes in
    loop (s:=fun _ i v => if bx (bit x (lineSlot a w i)) t = 0 then v else 0) p (kon 1)
      ((((self (bitIn x)).ap (computable_slot a w ident.right.left)).bx (kon t)).ifz
        ident.right.right (kon _))

theorem translation_computable (a : N M) (s : 0 < w) (p : b = 0 ∨ b = 1) (x : Real M) :
    TLe (lineTranslate a w b x) x := by
  have r := computable_seek (bit x) a s
  have g := computable_addCarry a w b x r
  open Computes in
    have y := self (bitIn x)
    apply (ident.iflt (computable_slot a w r) y (g.ifz y (y.ifz (kon 1) (kon 0)))).cong
    intro i
    rw [translate_bit,addCarry_eq a w p]
    rcases (seek_min a i s).1 with h|h
    · rw [h,seek_hit _ _ s,carry_slot _ _ _ s,ite_eq_right (ir _)]
      split <;> simp [toggleBit,nz]
    have t : ¬ carryAt a w b i x := by
      rintro ⟨k,rfl,_⟩
      rw [seek_hit _ _ s] at h
      exact ir _ h
    rw [ite_eq_left h,ite_eq_right t]

theorem translation_degree (a : N M) (s : 0 < w) (v : b = 0 ∨ b = 1) (x p : Real M) :
    degree (join p x) = degree (join p (lineTranslate a w b x)) := by
  have u := translation_computable a s (toggle_valid b) (lineTranslate a w b x)
  rw [translate_inverse a s v] at u
  rw [← IU862.Native.join_degree_spec,← IU862.Native.join_degree_spec,
    (degree_eq _ _).mpr ⟨u,translation_computable a s v x⟩]

end IU881.Freeze.Block
