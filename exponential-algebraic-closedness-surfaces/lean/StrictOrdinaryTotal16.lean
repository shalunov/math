module
public import StrictOrdinaryPlaces16
public import WeightedPhysicalClosure15
public import WeightedPhysicalOnBase15
public import StrictAffineAtlas16
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Weighted15 Normal14 StrictInitial
variable {n d:ℕ} {V:Set (Point n)} {X:Set (Vec n)}

def pack (t:ℂ) (z:Vec n):Vec (n+1):=Fin.cons t z
def samples (Y:Set (Vec n)):Set (Vec (n+1)):= {v|∃t:ℂ,t≠0 ∧ ∃y∈Y,v=pack t (t • y)}
def gen (Y:Set (Vec n)):Fin (n+1)→Polynomial (CoordRing Y):=Fin.cons Polynomial.X
  (fun i=>Polynomial.X*Polynomial.C (variableAt Y i))
theorem special_gen (Y:Set (Vec n)) (y:Vec n) (hy:y∈Y) (t:ℂ):
    (fun i=>specializeTotal Y y hy t (gen Y i))=pack t (t • y):=by
  funext i;cases i using Fin.cases with
  | zero=>simp [gen,pack,specializeTotal]
  | succ j=>simp [gen,pack,specializeTotal,atPoint_var];ring

theorem total_kernel (Y:Set (Vec n)):coordIdeal (samples Y)=RingHom.ker (aeval (R:=ℂ) (gen Y)).toRingHom:=by
  ext P
  change (∀v∈samples Y,eval v P=0) ↔ aeval (gen Y) P=0
  let i:Polynomial (CoordRing Y)→ₐ[ℂ]Polynomial (CoordRing Y):=AlgHom.id ℂ _
  have inj:Function.Injective i:=fun _ _ eq=>eq
  have h:=scaled_total_ideal (S:=Polynomial (CoordRing Y)) Y (gen Y) i inj P
  change aeval (gen Y) P=0 ↔ _ at h
  simp only [special_gen] at h
  rw [h];exact ⟨fun zero y hy t nt=>zero _ ⟨t,nt,y,hy,rfl⟩,by rintro zero _ ⟨t,nt,y,hy,rfl⟩;exact zero y hy t nt⟩
def totalMap (Y:Set (Vec n)):CoordRing (samples Y)→ₐ[ℂ]Polynomial (CoordRing Y):=
  Ideal.Quotient.liftₐ (coordIdeal (samples Y)) (aeval (R:=ℂ) (gen Y)) (fun p hp=>show p∈RingHom.ker _ from total_kernel Y ▸ hp)
theorem total_inj (Y:Set (Vec n)):Function.Injective (totalMap Y):=by
  apply (injective_iff_map_eq_zero _).mpr
  intro a;obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective a
  intro z;exact Ideal.Quotient.eq_zero_iff_mem.mpr ((total_kernel Y).symm ▸ z)
theorem total_prime (Y:Set (Vec n)) (pr:ClosedPrime Y):(coordIdeal (samples Y)).IsPrime:=by
  letI :(coordIdeal Y).IsPrime:=coordPrime Y pr
  rw [total_kernel];exact RingHom.ker_isPrime _
theorem total_bound (Y:Set (Vec n)) (pr:ClosedPrime Y) (up:¬AtLeast Y id (d+1)):
    letI:(coordIdeal (samples Y)).IsPrime:=total_prime Y pr
    ∀m (v:Fin m→FractionRing (CoordRing (samples Y))),AlgebraicIndependent ℂ v→m≤d+1:=by
  letI:(coordIdeal Y).IsPrime:=coordPrime Y pr
  letI:(coordIdeal (samples Y)).IsPrime:=total_prime Y pr
  let f:=IsScalarTower.toAlgHom ℂ (Polynomial (CoordRing Y)) (FractionRing (Polynomial (CoordRing Y)))
  exact scaled_chart_bound Y pr up (f.comp (totalMap Y)) (fun i j e=>(total_inj Y) (IsFractionRing.injective (Polynomial (CoordRing Y)) (FractionRing (Polynomial (CoordRing Y))) e))

theorem at_infinity (inc:X⊆infinity V) {x:Vec n} (mem:x∈X):(pack 0 x)∈hull (samples (addClosure V)):=by
  intro f pf van
  let g (v:Option (Fin n)→ℂ):=f (Pivot15.pack v)
  have pg:Poly g:=pf.comp _ (fun i=>Pivot15.pack_poly i)
  apply inc mem g pg;intro t nt p vp
  exact van _ ⟨t,nt,p.1,(fun _ _ prop=>prop _ vp),rfl⟩

def toFace (V:Set (Point n)) (X:Set (Vec n)) (inc:X⊆infinity V):
    CoordRing (samples (addClosure V))→ₐ[ℂ]CoordRing X:=
  Ideal.Quotient.liftₐ _ (aeval (R:=ℂ) (Fin.cons (α:=fun _=>CoordRing X) 0 (variableAt X))) (by
    intro P h;apply points_separate;intro x hx
    have eq:=MvPolynomial.comp_aeval_apply (Fin.cons (α:=fun _=>CoordRing X) 0 (variableAt X)) (atPoint X x hx) P
    rw [eq,aeval_eq_eval]
    have z:(fun i=>atPoint X x hx (Fin.cons (α:=fun _=>CoordRing X) (0:CoordRing X) (variableAt X) i))=pack 0 x:=by
      funext i;cases i using Fin.cases <;> simp [pack,atPoint_var]
    rw [z];exact at_infinity inc hx _ (poly_eval P) h)
theorem face_vars (V:Set (Point n)) (X:Set (Vec n)) (inc:X⊆infinity V) (i:Fin (n+1)):
    toFace V X inc (variableAt _ i)=Fin.cons (α:=fun _=>CoordRing X) (0:CoordRing X) (variableAt X) i:=aeval_X .. 

theorem face_onto (V:Set (Point n)) (X:Set (Vec n)) (inc:X⊆infinity V):Function.Surjective (toFace V X inc):=by
  rw [←AlgHom.range_eq_top]
  apply top_unique;rw [←variableAt_spans X]
  apply Algebra.adjoin_le
  rintro _ ⟨i,rfl⟩;exact ⟨variableAt _ i.succ,(face_vars V X inc i.succ).trans rfl⟩

end EAC.ResultI.StrictCone.OrdLift16
end
