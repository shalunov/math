module
public import StrictFreeFan15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP Tropical
variable {d n a:ℕ} {J:Type}
theorem join_recover (x:Space (d+n)):Fin.append (leftL d n x) (rightL d n x)=x:=by
  funext i;cases i using Fin.addCases with
  | left i=>rw [Fin.append_left];rfl
  | right i=>rw [Fin.append_right];rfl
def spanSplit (P:Tropical.Cell (Space n)):(freeCell d P).S ≃ₗ[ℝ] Space d × P.S where
  toFun x:=(leftL d n x.val,⟨rightL d n x.val,x.property⟩)
  invFun x:=⟨Fin.append x.1 x.2.val,by change rightL d n _∈P.S;rw [append_rightV];exact x.2.property⟩
  left_inv x:=Subtype.ext (join_recover _)
  right_inv x:=Prod.ext (append_leftV ..) (Subtype.ext (append_rightV ..))
  map_add' x y:=by apply Prod.ext;exact map_add ..;apply Subtype.ext;exact map_add ..
  map_smul' c x:=by apply Prod.ext;exact map_smul ..;apply Subtype.ext;exact map_smul ..
theorem rank_free (P:Tropical.Cell (Space n)):
    Module.finrank ℝ (freeCell d P).S=d+Module.finrank ℝ P.S:=by
  simpa [Module.finrank_prod,Space] using (spanSplit (d:=d) P).finrank_eq
theorem pure_free {P:J→Tropical.Cell (Space n)} (hd:∀j,d+Module.finrank ℝ (P j).S=n):
    Tropical.PureDim (F:=Space n) (fun j=>freeCell d (P j)):=by
  intro j;change Module.finrank ℝ (freeCell d (P j)).S=Module.finrank ℝ (Fin n→ℝ)
  simpa only [rank_free,Module.finrank_fin_fun] using hd j

theorem free_good (P:Tropical.Cell (Space n)) (N:Space (d+n)→L[ℝ]Space n):
    (freeCell d P).Good N ↔ ∀u:Space d,∀v∈P.S,N (Fin.append u v)=0→u=0 ∧v=0:=by
  constructor
  · intro h u v vm ne
    have e:=h (Fin.append u v) (by change rightL d n _ ∈P.S;rwa [append_rightV]) ne
    exact ⟨by simpa only [append_leftV,map_zero] using congrArg (leftL d n) e, by simpa only [append_rightV,map_zero] using congrArg (rightL d n) e⟩
  · intro h w wm nz
    obtain ⟨x,y⟩:=h (leftL d n w) (rightL d n w) wm ((join_recover w).symm ▸ nz)
    rw [←join_recover w,x,y]
    funext i;cases i using Fin.addCases <;> simp
end EAC.ResultI.Phase15
end
