module
public import StrictOrdinaryCutSurvival16
@[expose] public section
noncomputable section
open Set Filter Topology Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.FlatSlice16
variable {n m k:ℕ} {W:Set (Point n)} {Y:Set (Point m)}

theorem chi_action (q:Row m) (a b:Vec m):chi q (a*b)=chi q a*chi q b:=by
  simp [chi,mul_zpow,Finset.prod_mul_distrib]
theorem chi_comp (q:Row m) (S:Rows m n) {y:Vec n} (yt:Torus y):
    chi (rowCompose q S) y=chi q (monMap S y):=congrFun (mon_comp (fun _:Fin 1=>q) S yt) 0

/-- Arbitrary torus translation and character map send actual tropical weights
to actual tropical weights of their image. No dominance/irreducibility/rank
assumption, including rectangular maps that collapse Laurent exponents. -/
theorem monomial_push (S:Rows m n) (c:Vec m) (ct:Torus c) (wp:∀p∈W,Torus p.2)
    (image:∀p∈W,∃y∈Y,y.2=c*monMap S p.2):
    (realRows S) '' Trop W⊆Trop Y:=by
  rintro _ ⟨w,hw,rfl⟩ m' a _ coeff nz van j
  by_contra! peak
  let co (i:Fin m'):=coeff i*chi (a i) c
  let b (i:Fin m'):=rowCompose (a i) S
  apply trop_not_peak hw b co _ j (mul_ne_zero (nz j) (by exact mon_torus a ct j))
    (fun i ne=>by simpa only [b,rowCompose_wt] using peak i ne)
  intro p pp
  obtain ⟨y,yp,eq⟩:=image p pp
  have v:=van y yp
  rw [eq] at v
  simpa [b,co,chi_comp _ _ (wp p pp),chi_action,mul_assoc] using v

theorem rows_comp (S:Rows k m) (D:Rows m n) (x:WeightCone n):
    realRows (S*D) x=realRows S (realRows D x):=by
  ext i;rw [realRows_coord,realRows_coord]
  exact rowCompose_wt (S i) D x

theorem rows_one (x:WeightCone n):realRows (1:Rows n n) x=x:=by
  ext i;simp [realRows_coord,wt,Matrix.one_apply]

theorem monomial_slice_equiv (S:Rows m n) (D:Rows n m) (right:S*D=1)
    (c:Vec m) (d:Vec n) (ct:Torus c) (dt:Torus d)
    (wp:∀p∈W,Torus p.2) (yp:∀p∈Y,Torus p.2)
    (proj:∀p∈W,∃y∈Y,y.2=c*monMap S p.2)
    (lift:∀y∈Y,∃p∈W,p.2=d*monMap D y.2):
    Trop Y=(realRows S) '' Trop W:=by
  refine Set.Subset.antisymm (fun v hv=>?_) (monomial_push S c ct wp proj)
  exact ⟨realRows D v,monomial_push D d dt yp lift ⟨v,hv,rfl⟩,
    (rows_comp S D v).symm.trans (right ▸ rows_one v)⟩
end EAC.ResultI.StrictCone.FlatSlice16
end
