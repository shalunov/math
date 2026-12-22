module
public import WeightedContactRotation16
public import StrictWeightedDenseContact16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15.Fan
open Normal14 Return14
variable {n m k:ℕ} {I J:Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
theorem two_fans_dense {S:Set (Vec n)}(pr:ClosedPrime S)(up:¬AtLeast S id 3)
    (w:Fin n→ℕ)(wp:∀i,0<w i)(act:∀x∈S,∀t:ℂ,t≠0→weightScale w t x∈S)
    (e:Fin m↪Fin n)(p:I→Fin m→ℚ)(g:Fin k↪Fin n)(q:J→Fin k→ℚ)
    (i j:I)(l h:J)(edge:NewtonWall p i j)(edge':NewtonWall q l h)
    {a b:ℕ}(ap:0<a)(bp:0<b)(wa:∀s,w (e s)=a)(wb:∀s,w (g s)=b)
    (ind:Dominant S (fun x=>![(blockRow e p i-blockRow e p j) x,(blockRow g q l-blockRow g q h) x]))
    (f:BP n)(non:∃x∈S,eval x f≠0):∃x∈goodContacts S (blockRow e p) (blockRow g q),eval x f≠0:=by
  obtain ⟨r,dom,live⟩:=true_two_fans pr up w wp act e p g q i j l h edge edge' ap bp wa wb ind
  exact dense_of_true_current pr up (coordBase r) dom _ _ live f non

/-- On the original weighted algebraic surface, the real-part maximizing
contacts with independent two-row projection meet EVERY nonempty principal
open. The two original Newton edge normals need only be jointly dominant;
they do not need to be the pair attaining the maxima at the output point. -/
theorem geometric_two_fan_contact {S:Set (Vec n)}(pr:ClosedPrime S)(up:¬AtLeast S id 3)
    (w:Fin n→ℕ)(wp:∀i,0<w i)(act:∀x∈S,∀t:ℂ,t≠0→weightScale w t x∈S)
    (e:Fin m↪Fin n)(p:I→Fin m→ℚ)(g:Fin k↪Fin n)(q:J→Fin k→ℚ)
    (i j:I)(l h:J)(edge:NewtonWall p i j)(edge':NewtonWall q l h)
    {a b:ℕ}(ap:0<a)(bp:0<b)(wa:∀s,w (e s)=a)(wb:∀s,w (g s)=b)
    (ind:Dominant S (fun x=>![(blockRow e p i-blockRow e p j) x,(blockRow g q l-blockRow g q h) x]))
    (f:BP n)(non:∃x∈S,eval x f≠0):∃x∈goodReal S (blockRow e p) (blockRow g q),eval x f≠0:=by
  let R:=rotateSpace n
  have pf:Poly (fun y=>eval (R.symm y) f):=(poly_eval f).comp R.symm (fun k=>StrictCone.poly_linear ((LinearMap.proj k).comp R.symm.toLinearMap))
  obtain ⟨F,eq⟩:=as_polynomial pf
  have ok:∃y∈rotated S,eval y F≠0:=by
    obtain ⟨x,xs,hx⟩:=non
    refine ⟨R x,⟨x,xs,rfl⟩,?_⟩;rw [←eq];simpa using hx
  obtain ⟨y,hy,ny⟩:=two_fans_dense (rotate_prime pr) (fun z=>up (rotate_dimension.mp z)) w wp (rotate_weighted w act) e p g q i j l h edge edge' ap bp wa wb ((rotate_pair _ _).mpr ind) F ok
  obtain ⟨x,_,eqx⟩:=hy.1
  subst y
  refine ⟨x,(rotated_good _ _ _).mp hy,?_⟩
  rw [←eq] at ny;simpa only [R,ContinuousLinearEquiv.symm_apply_apply] using ny
end EAC.ResultI.Weighted15.Fan
end
