import IU881MotionDistance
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

variable {r s t : N M}

theorem signed_step {u v p : N M} (g : t = 0 ∨ t = 1) (a : u = 0 ∨ u = 1)
    (b : v = 0 ∨ v = 1) (e : p = 0 ∨ p = 1) :
    let y := bx u (bx v p)
    let h := nextCarry t u v p
    plus (plus (if t = 1 then u else y) v) p =
      plus (if t = 1 then y else u) (plus h h) := by
  rcases g with rfl|rfl <;> rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
    rcases e with rfl|rfl <;> simp [nextCarry,bx,nz,Ne.symm nz] <;> exact IU821FO.add_assoc _ _ _

theorem signed_sum (f : Lines l w a b) (v : t = 0 ∨ t = 1) (x : Real M) (i : N M) :
    let u := bit x (lineSlot a w i)
    let y := bit (shear a b w t x) (lineSlot a w i)
    let h := carry a b w t x (S i)
    plus (plus (if t = 1 then u else y) (bit x (lineSlot b w i))) (carry a b w t x i) =
      plus (if t = 1 then y else u) (plus h h) := by
  rw [shear_dst a b t i f.pos,carry_succ]
  exact signed_step v (two_bits _ _) (two_bits _ _) (carry_bit _ _ _ _ _ _)

theorem offset_slot (l : N M) (h : r < w) : slot l w (plus l r) :=
  ⟨leP _ _,strictR _ h⟩

theorem offsets (l : N M) (h : r < w) (g : s < w) (e : r ≠ s) :
    Lines l w (plus l r) (plus l s) :=
  ⟨llt (zle _) h,offset_slot l h,offset_slot l g,fun v => e (cancel v)⟩

theorem offset_eq (l w r k : N M) :
    plus (lineSlot l w k) r = lineSlot (plus l r) w k := by
  unfold lineSlot
  rw [IU821FO.add_assoc,comm (IU862.Native.Arithmetic.times w k),← IU821FO.add_assoc]

def symbol (l : N M) (m : Nat) (k c i : N M) := look c (plus (start l m k) i)

theorem symbol_bit (x : Real M) (k : N M) (h : r < width M m) :
    symbol l m k (Cyl x (start l m (S k))) r = bit x (lineSlot (plus l r) (width M m) k) := by
  unfold symbol start
  rw [offset_eq]
  exact look_tab (bitIn x) (slot_high (offset_slot l h) k)

def linear (r s : N M) (u : N M → N M) (i : N M) :=
  if i = r then bx (u r) (u s) else u i

theorem bx_swap (i j k : N M) : bx i (bx j k) = bx (bx i j) k := by
  by_cases a : i = 0 <;> by_cases b : j = 0 <;> by_cases c : k = 0 <;>
    simp [bx,IU823FO.bool,a,b,c,nz]

theorem bx_same {u v w : N M} (a : u = 0 ∨ u = 1) (b : v = 0 ∨ v = 1) (p : w = 0 ∨ w = 1) :
    bx (bx u w) (bx v w) = bx u v := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases p with rfl|rfl <;> simp [bx,nz]

def affine (l : N M) (m : Nat) (r s t k : N M) (x : Real M) (c i : N M) :=
  if i = r then bx (linear r s (symbol l m k c) i)
    (carry (plus l r) (plus l s) (width M m) t x k)
  else linear r s (symbol l m k c) i

/-- On any complete child c of the old prefix, including children of
zero conditional mass, the correction uses only the old prefix x. -/
theorem shear_image (p : r < width M m) (q : s < width M m) (e : r ≠ s)
    (v : t = 0 ∨ t = 1) (x : Real M) (u : belowWord m (Cyl x (start l m k)) c)
    {i : N M} (z : i < width M m) :
    symbol l m k ((signedShear (offsets l p q e) v).image c) i = affine l m r s t k x c i := by
  have h : Level (start l m k) (Cyl x (start l m k)) := ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := at_next h u
  have g := leaf_sub h u y.v ((inputCell_spec _ _).mpr ⟨(M.power_spec _ _).mpr y.sub,
    by rw [view_eq]; exact own _ _⟩)
  rw [inputCell_spec,view_eq] at g
  have f := offsets l p q e
  rw [Motion.image_cyl,symbol_bit _ _ z]
  change bit (shear _ _ _ t y) _ = _
  by_cases a : i = r
  · subst i
    simp only [affine,linear,ite_true,symbol_bit y k p,symbol_bit y k q,shear_dst _ _ _ _ f.pos,
      carry_congr f t (k:=k) (x:=x) (z:=y) (agreeCyl g.2),bx_swap]
  have u' := slot_neq (offset_slot l z) f.dst f.pos (fun w => a (cancel w)) k
  rw [shear_fixed _ _ _ _ f.pos y u',affine,ite_eq_right a,linear,ite_eq_right a,symbol_bit _ _ z]

end IU881.Freeze.Block
