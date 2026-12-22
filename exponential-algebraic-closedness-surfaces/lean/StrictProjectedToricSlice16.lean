module
public import StrictMonomialPush16
@[expose] public section
noncomputable section
open Set Filter Topology Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.FlatSlice16
variable {n k:ℕ} {W:Set (Point n)}

def affineTor (D:Rows n k) (a c:Vec n) (y:Point k):Point n:=(a,c*monMap D y.2)

theorem extend_torus_lift (S:Rows k n) (D:Rows n k) (a c:Vec n) (ct:Torus c)
    (hc:ClosedG W) (recover:∀p∈W,affineTor D a c (pairMap S p)=p)
    {y:Point k} (hy:y∈imageClosure W S):affineTor D a c y∈W:=by
  apply hc.2 _ (fun i=>mul_ne_zero (ct i) (mon_torus D hy.1 i))
  intro f pf van
  let A (j:Coord n) (v:Coord n→ℂ):ℂ:=j.elim (fun i=>a i) (fun i=>c i*v (.inr i))
  have pa (j):Poly (A j):=by
    cases j with
    | inl i=>exact Poly.c _
    | inr i=>exact (Poly.c _).mul (Poly.x _)
  let F:=fun v=>f (fun j=>A j v)
  have fc (p:Point k):F (coords (pairMap D p))=f (coords (affineTor D a c p)):=by
    congr 1
  obtain ⟨g,h,pg,_,eq⟩:=clear_pair D (pf.comp (fun v j=>A j v) pa)
  have gz:=hy.2 g pg (fun p hp=>by
    rw [←(eq _ (mon_torus S (hc.1 _ hp))).2]
    change F (coords (pairMap D (pairMap S p)))*_=_
    rw [fc,recover p hp,van p hp,zero_mul])
  have e:=(eq y hy.1).2
  change F (coords (pairMap D y))*h (coords y)=g (coords y) at e
  rw [fc,gz] at e
  exact (mul_eq_zero.mp e).resolve_right (eq y hy.1).1

/-- The closure of the projected toric component has no extra points over its
fixed additive coordinate: every residual torus point recovers a point on the
original component. Its Laurent tropicalization is exactly the projected one. -/
theorem projected_slice (S:Rows k n) (D:Rows n k) (right:S*D=1) (a c:Vec n) (ct:Torus c)
    (hc:ClosedG W) (ir:Irred W) (recover:∀p∈W,affineTor D a c (pairMap S p)=p):
    ClosedG (imageClosure W S) ∧ Irred (imageClosure W S) ∧
      (∀y∈imageClosure W S,affineTor D a c y∈W) ∧
      Trop (imageClosure W S)=(realRows S) '' Trop W:=by
  have lift:=fun (y:Point k) (hy:y∈imageClosure W S)=>extend_torus_lift S D a c ct hc recover hy
  refine ⟨image_closed W S,image_irred hc ir S,lift,monomial_slice_equiv S D right 1 c (by simp [Torus]) ct hc.1 (image_closed W S).1 ?_ ?_⟩
  · exact fun p hp=>⟨pairMap S p,map_into hc S hp,by simp [pairMap]⟩
  exact fun y hy=>⟨affineTor D a c y,lift _ hy,rfl⟩
end EAC.ResultI.StrictCone.FlatSlice16
end
