import IU222FreeShifts
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {G : M.obj} {x C E r s : Real M} {P : Real M → Prop}
    {F : N M → Real M → Real M} {U T : N M → Real M → N M}
    {D₀ : N M → N M → Real M → N M → N M}
    {n m B w h a i j : N M}

def offsetRow (h i : N M) := iter i (fun _ => rowUp) h

theorem offsetD {h i : Γ → N M} (t : Num A h) (u : Num A i) :
    Num A (fun z => offsetRow (h z) (i z)) :=
  Num.iter (s:=fun _ _ => rowUp) u t
    ((FnV.fixed (rowUp_comp (fun _ => 0)).1).call (Num.norm (V.last _)))

theorem offset_comp (y : Fn M) (h : N M) : Computes y (offsetRow h) :=
  Computes.loop (s:=fun _ _ => rowUp) (Computes.kon h) Computes.ident
    ((rowUp_comp y).ap Computes.ident.right.right)

theorem rowUpD : Step (M:=M) (fun _ => rowUp) :=
  fun _ j => (FnV.fixed (rowUp_comp (fun _ => 0)).1).call j

theorem offset_zero (i : N M) : offsetRow 0 i = i := iter_zero i rowUpD

theorem offset_s (h i : N M) : offsetRow (S h) i = rowUp (offsetRow h i) :=
  iter_succ i rowUpD h

theorem offset_shift (h i : N M) : offsetRow h (rowUp i) = offsetRow (S h) i := by
  apply D.ind (r:=fun t => offsetRow t (rowUp i) = offsetRow (S t) i) _ _ _ h
  · let t := Num.norm (V.root M)
    exact (offsetD t (Num.const _)).eq (offsetD t.s (Num.const _))
  · rw [offset_zero,offset_s,offset_zero]
  intro t e
  rw [offset_s,offset_s (S t),e]

def depthMask (x : Real M) (h : N M) :=
  tape (fun j => bit (join x (tag 0)) (offsetRow h (lo j)))

theorem depthMaskD (x : Real M) {h : Γ → N M} (v : Num A h) :
    RV A (fun t => depthMask x (h t)) :=
  FnV.tape (bitD (RV.const _) (offsetD v.up (Num.norm (V.last _)).lo))

theorem depthMask_bit (x : Real M) (h j : N M) :
    bit (depthMask x h) j = bit (join x (tag 0)) (offsetRow h (lo j)) := by
  have v := (join_le (TLe.refl x) (tag_le 0 x)).ap ((offset_comp _ h).ap Computes.ident.left)
  rw [depthMask,v.1.bit_tape,bit_bool]

theorem depthMask_le (x : Real M) (h : N M) : TLe (depthMask x h) x :=
  ((join_le (TLe.refl x) (tag_le 0 x)).ap ((offset_comp _ h).ap Computes.ident.left)).cong
    (fun j => (depthMask_bit x h j).symm)

theorem mask_zero (x : Real M) : depthMask x 0 = payload x := by
  unfold depthMask payload
  simp only [offset_zero]

theorem shift_mask (x r : Real M) (a h : N M) :
    shifts a (addBits r (depthMask x h)) = addBits (shifts a r) (depthMask x (S h)) := by
  apply Real.by_bit; intro i
  simp only [shifts,reindex_bit (step_comp (gen_comp x a)).1,← add_xor,depthMask_bit,
    columnStep,lo_cp,offset_shift]

theorem path_mask (x r : Real M) (w h : N M) :
    follow shifts w h (addBits r (payload x)) = addBits (follow shifts w h r) (depthMask x h) := by
  apply D.ind (r:=fun t => follow shifts w t (addBits r (payload x)) =
    addBits (follow shifts w t r) (depthMask x t)) _ _ _ h
  · let t := Num.norm (V.root M)
    exact real_eq_d (followD shiftsD (Num.const _) t (RV.const _))
      (addD (followD shiftsD (Num.const _) t (RV.const _)) (depthMaskD x t))
  · rw [follow_zero shiftsD,follow_zero shiftsD,mask_zero]
  intro t l
  rw [follow_s shiftsD,follow_s shiftsD,l,shift_mask]

end IU222FO.Decode
