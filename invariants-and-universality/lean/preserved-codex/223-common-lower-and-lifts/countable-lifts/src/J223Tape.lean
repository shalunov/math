import J223Unique
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Path
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

theorem unpair_all (n : N M) : cp (lo n) (hi n) = n := by
  have d : ∃ a b : N M, n = cp a b := by
    apply D.ind (r:=fun n => ∃ a b, n = cp a b) (by fu) _ _ n
    · exact ⟨0,0,by simp only [cp,p0,t0]⟩
    rintro i ⟨a,b,rfl⟩
    rcases casesN a with rfl|⟨c,rfl⟩
    · exact ⟨S b,0,by simp only [cp,p0,zp,ts,ps]⟩
    exact ⟨c,S b,by simp only [cp,sp,ps]⟩
  obtain ⟨a,b,rfl⟩ := d
  rw [lo_cp,hi_cp]

def flatten (M : Model.{u}) (r : M.obj) :=
  tape (fun i => bit (row M r (lo i).v) (hi i))

theorem flattenD {r : Γ → M.obj} (a : V A r) : RV A (fun x => flatten M (r x)) := by
  apply FnV.tape
  unfold FnV row
  cp223

theorem flatten_bit (r : M.obj) (i : N M) :
    bit (flatten M r) i = bit (row M r (lo i).v) (hi i) := by
  have a : Inside (fun i : N M => bit (row M r (lo i).v) (hi i)) :=
    graph_exists (by unfold row; cp223)
  exact (a.bit_tape i).trans (bit_bool _ _)

theorem id_emb (M : Model.{u}) : Emb M M.omega (ident M) :=
  ⟨fun i hi => by rwa [ident_at hi],fun i j hi hj => by rw [ident_at hi,ident_at hj]; exact id⟩

end IU223FO.Path
