import IU222PayloadTrace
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

def rowUp (i : N M) := if hi (div2 i) = 0 then S (S i) else pred (pred i)
def rowDown (i : N M) := if hi (div2 i) = 0 then (if i = 0 then 1 else pred (pred i)) else S (S i)

theorem rowUp_comp (u : Fn M) : Computes u rowUp :=
  (compDiv u).right.ifz Computes.ident.succ.succ Computes.ident.prev.prev

theorem rowDown_comp (u : Fn M) : Computes u rowDown :=
  (compDiv u).right.ifz (Computes.ident.ifz (Computes.kon 1) Computes.ident.prev.prev)
    Computes.ident.succ.succ

theorem rise_even (i : N M) : rowUp (ev i) = ev (S i) := by
  rw [rowUp,div_even,hi_cp,ite_eq_left rfl,evS]

theorem fall_odd (i : N M) : rowDown (S (ev i)) = S (ev (S i)) := by
  rw [rowDown,div_odd,hi_cp,ite_eq_right nz,evS]

theorem rise_odd (i : N M) : rowUp (S (ev (S i))) = S (ev i) := by
  rw [rowUp,div_odd,hi_cp,ite_eq_right nz,evS,pred_s,pred_s]

theorem fall_even (i : N M) : rowDown (ev (S i)) = ev i := by
  have u : ev (S i) ≠ 0 := fun e => lt0 _ (e ▸ evlt (next i))
  rw [rowDown,div_even,hi_cp,ite_eq_left rfl,ite_eq_right u,evS,pred_s,pred_s]

theorem turn_corner (M : Model.{u}) :
    rowUp (S (ev (0:N M))) = ev 0 ∧ rowDown (ev (0:N M)) = S (ev 0) := by
  rw [rowUp,div_odd,hi_cp,ite_eq_right nz,rowDown,div_even,hi_cp,ite_eq_left rfl,ev0,
    pred_s,pred0,ite_eq_left rfl]
  exact ⟨rfl,rfl⟩

theorem row_round (i : N M) : rowDown (rowUp i) = i ∧ rowUp (rowDown i) = i := by
  rcases parity i with ⟨j,rfl|rfl⟩
  · rw [rise_even,fall_even]
    refine ⟨rfl,?_⟩
    rcases casesN j with rfl|⟨k,rfl⟩
    · rw [(turn_corner _).2,(turn_corner _).1]
    rw [fall_even,rise_even]
  rw [fall_odd,rise_odd]
  refine ⟨?_,rfl⟩
  rcases casesN j with rfl|⟨k,rfl⟩
  · rw [(turn_corner _).1,(turn_corner _).2]
  rw [rise_odd,fall_odd]

def columnStep (f : Fn M) (i : N M) := cp (rowUp (lo i)) (f (hi i))
def columnBack (g : Fn M) (i : N M) := cp (rowDown (lo i)) (g (hi i))

theorem step_comp {f : Fn M} (v : Computes (bit x) f) : Computes (bit x) (columnStep f) :=
  ((rowUp_comp _).ap Computes.ident.left).pair (v.ap Computes.ident.right)

theorem back_comp {g : Fn M} (v : Computes (bit x) g) : Computes (bit x) (columnBack g) :=
  ((rowDown_comp _).ap Computes.ident.left).pair (v.ap Computes.ident.right)

theorem back_step {f g : Fn M} (v : ∀ i, g (f i) = i) (i : N M) :
    columnBack g (columnStep f i) = i := by
  rw [columnBack,columnStep,lo_cp,hi_cp,v,(row_round _).1,IU223FO.Path.unpair_all]

theorem step_back {f g : Fn M} (v : ∀ i, f (g i) = i) (i : N M) :
    columnStep f (columnBack g i) = i := by
  rw [columnStep,columnBack,lo_cp,hi_cp,v,(row_round _).2,IU223FO.Path.unpair_all]

end IU222FO.Decode
