module
public import ProjectivePeakDomain15
public import WeightedAffineAtlas15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Pivot15.Ends
open Return14 StrictInitial Weighted15
variable {n:ℕ} {V:Set (Point n)}
theorem finite_pivot_point (a:Fin n)(u:Vec (n+1))(hu:u∈totalChart V a)(ne:u 0≠0):
    (fun i=>u i.succ/u 0)∈addClosure V:=by
  intro f pf vanish
  let h:=fun v:Vec (n+1)=>f (fun i=>v i.succ)
  obtain ⟨k,g,pg,eq⟩:=clear_pivot (0:Fin (n+1)) (show Poly h from pf.comp _ (fun i=>Poly.x i.succ))
  rw [total_hull] at hu
  have van:∀v∈pack '' affineChart V a,g v=0:=by
    rintro v ⟨t,⟨x,xs,nx,rfl⟩,rfl⟩
    let z:=pack (deform (x a)⁻¹ (normalize a x))
    have pt:z 0=(x a)⁻¹:=rfl
    have id:(fun i:Fin n=>normalize (0:Fin (n+1)) z i.succ)=x:=by
      funext i;change (x i/x a)/(x a)⁻¹=x i;field_simp
    rw [eq z (pt ▸ inv_ne_zero nx)]
    change _*f (fun i=>normalize (0:Fin (n+1)) z i.succ)=0
    rw [id,xs f pf vanish,mul_zero]
  have z:=hu g pg van;rw [eq _ ne] at z
  exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ ne)
end EAC.ResultI.Pivot15.Ends
end
