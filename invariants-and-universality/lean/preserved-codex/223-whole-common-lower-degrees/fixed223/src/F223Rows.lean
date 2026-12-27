import F223Count
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}

theorem unpair (i : N M) : cp (lo i) (hi i) = i := by
  suffices ∃ a b, cp a b = i by
    obtain ⟨a,b,rfl⟩ := this
    rw [lo_cp,hi_cp]
  apply D.ind (r:=fun i => ∃ a b, cp a b = i) _ ⟨0,0,by rw [cp,p0,p0,t0]⟩ _ i
  · fd
  rintro j ⟨a,b,rfl⟩
  rcases casesN a with rfl|⟨a,rfl⟩
  · exact ⟨S b,0,by rw [cp,cp,zp,p0,p0,ts,ps]⟩
  exact ⟨a,S b,by rw [cp,cp,sp,ps,ps]⟩

/-- The two directions of unit translation on the signed rows. -/
def upRow (i : N M) :=
  let j := lo (div2 i)
  if hi (div2 i) = 0 then ev (S j) else if j = 0 then 0 else S (ev (pred j))

def downRow (i : N M) :=
  let j := lo (div2 i)
  if hi (div2 i) = 0 then (if j = 0 then 1 else ev (pred j)) else S (ev (S j))

theorem up_even : Advance (M:=M) upRow := by
  intro j
  simp only [upRow,div_even,lo_cp,hi_cp,ite_true]

theorem row_inverses (i : N M) : downRow (upRow i) = i ∧ upRow (downRow i) = i := by
  have a (j : N M) : downRow (ev (S j)) = ev j := by
    simp only [downRow,div_even,lo_cp,hi_cp,ite_true,ite_eq_right (sn j),pred_s]
  have b (j : N M) : upRow (S (ev (S j))) = S (ev j) := by
    simp only [upRow,div_odd,lo_cp,hi_cp,ite_eq_right nz,ite_eq_right (sn j),pred_s]
  have c (j : N M) : downRow (S (ev j)) = S (ev (S j)) := by
    simp only [downRow,div_odd,lo_cp,hi_cp,ite_eq_right nz]
  have d : downRow (ev (0 : N M)) = S (ev 0) := by
    simp only [downRow,div_even,lo_cp,hi_cp,ite_true]; rw [ev0]; rfl
  have e : upRow (S (ev (0 : N M))) = ev 0 := by
    simp only [upRow,div_odd,lo_cp,hi_cp,ite_eq_right nz,ite_true]; rw [ev0]
  rcases parity i with ⟨j,rfl|rfl⟩
  · refine ⟨by rw [up_even,a],?_⟩
    rcases casesN j with rfl|⟨j,rfl⟩
    · rw [d,e]
    rw [a,up_even]
  refine ⟨?_,by rw [c,b]⟩
  rcases casesN j with rfl|⟨j,rfl⟩
  · rw [e,d]
  rw [b,c]

theorem rows_computable (o : Fn M) : Computes o upRow ∧ Computes o downRow := by
  have d := (compDiv o).left
  have f := (compDiv o).right
  have e := d.succ.add d.succ
  have p := d.prev.add d.prev
  exact ⟨f.ifz e (d.ifz (Computes.kon _) p.succ),
    f.ifz (d.ifz (Computes.kon _) p) e.succ⟩

end IU223FO.Fixed
