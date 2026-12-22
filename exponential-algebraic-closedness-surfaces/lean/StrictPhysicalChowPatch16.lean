module
public import StrictGuardedCutPatch16
public import StrictGuardedChowSeed16
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone StrictCone.Freeze15 StrictInitial
variable {n h k:ℕ} {V Z:Set (Point n)}
def residualSlot (H:Rows h n) (S:Rows k n) (p:Point n):Vec ((n+h)+k):=Fin.append (mixedSlot H p) (monMap S p.2)
def residualTotal (V:Set (Point n)) (H:Rows h n) (S:Rows k n):Set (Vec ((n+h)+k)):=hull (residualSlot H S '' V)
theorem residual_prime (cv:ClosedG V) (iv:Irred V) (H:Rows h n) (S:Rows k n):ClosedPrime (residualTotal V H S):=by
  have reg(i:Fin ((n+h)+k)):RegularFn (fun p=>residualSlot H S p i):=by
    cases i using Fin.addCases with
    | left i=> simpa only [residualSlot,Fin.append_left] using slot_regular H i
    | right i=>simpa only [residualSlot,Fin.append_right,mixedSlot] using slot_regular S (i.natAdd n)
  apply hull_prime (iv.1.image _)
  intro f g pf pg van
  obtain ⟨F,A,pF,_,eqF⟩:=regular_poly reg pf
  obtain ⟨G,B,pG,_,eqG⟩:=regular_poly reg pg
  have zero (p:Point n) (vp:p∈V):F (coords p)*G (coords p)=0:=by
    rw [←(eqF p (cv.1 p vp)).2,←(eqG p (cv.1 p vp)).2]
    have vv:=van _ ⟨p,vp,rfl⟩
    linear_combination (A (coords p)*B (coords p))*vv
  rcases iv.2 _ _ pF pG zero with l|r
  · left;rintro _ ⟨p,vp,rfl⟩;exact (mul_eq_zero.mp ((eqF p (cv.1 p vp)).2.trans (l p vp))).resolve_right (eqF p (cv.1 p vp)).1
  · right;rintro _ ⟨p,vp,rfl⟩;exact (mul_eq_zero.mp ((eqG p (cv.1 p vp)).2.trans (r p vp))).resolve_right (eqG p (cv.1 p vp)).1

structure PhysicalChow (V:Set (Point n)) (H:Rows h n) (S:Rows k n) where
  C:ChowData (actualBase V H) k
  inj:Function.Injective C.w
  ones:∀i,C.Q i=1
  guard:GuardedChow C.w C.A
  h:CoordRing (actualBase V H)
  hn:h≠0
  active:∀τ:CoordRing (actualBase V H)→ₐ[ℂ]ℂ,τ h≠0→C.valid (residualTotal V H S) τ∧τ guard.h≠0

theorem physical_chow (cv:ClosedG V) (iv:Irred V) (H:Rows h n) (S:Rows k n):Nonempty (PhysicalChow V H S):=by
  let B:=actualBase V H
  let Y:=residualTotal V H S
  letI :(coordIdeal B).IsPrime:=coordPrime B (mixed_prime cv iv H)
  have cd:=chow_data Y (residual_prime cv iv H S)
  have same:affineBase (a:=n+h) (n:=k) Y=B:=by
    exact base_of_affine_lift H (residualSlot H S) (fun _ _=>first_append _ _)
  dsimp only at cd
  rw [same] at cd
  obtain ⟨C,_,f,hn,valid⟩:=cd
  obtain ⟨K,dim,inj,ones,a,an,av⟩:=canonical_chow_data C
  obtain ⟨D⟩:=guarded_chow K.w K.A
  refine ⟨⟨K,inj,ones,D,f*a*D.h,mul_ne_zero (mul_ne_zero hn an) D.hn,fun τ ok=>?_⟩⟩
  simp only [map_mul,mul_ne_zero_iff] at ok
  exact ⟨av _ τ ok.1.2 (valid τ ok.1.1),ok.2⟩

theorem ChowData.toric_of_affine {a k} {B:Set (Vec a)} {Y:Set (Vec (a+k))}
    (C:ChowData B k) {τ:CoordRing B→ₐ[ℂ]ℂ} (valid:C.valid Y τ)
    (z:Vec k) (zt:Torus z) (mem:z∈baseFibre Y (baseSlot B τ)):(0,z)∈toricSupport C.w (C.coeffs τ):=by
  refine ⟨rfl,zt,fun H pass=>?_⟩
  apply (valid.2.2.2.2.2 H).mpr
  refine ⟨affineRay z,subset_closure ⟨z,mem,rfl⟩,ray_norm z,?_⟩
  intro l
  dsimp only [affineRay,hdot,Pi.smul_apply,Complex.real_smul]
  calc
    _ = (↑(‖Fin.cons (α:=fun _:Fin (k+1)=>ℂ) 1 z‖⁻¹):ℂ)*∑i,H l i*(Fin.cons (α:=fun _:Fin (k+1)=>ℂ) 1 z) i:=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
    _=0:=mul_eq_zero_of_right _ (pass l)

/-- The tropical patch on the *physical* H-slice lies in the true Chow
specialization on the same principal open. No generic tropical comparison
or invariance of the torus under changing base coefficients is assumed. -/
theorem PhysicalChow.slice_trop (D:PhysicalChow V H S) (cv:ClosedG V) (inc:Z⊆V)
    {p₀:Point n} (hp:p₀∈V) (ok:mixedPoint V H p₀ hp D.h≠0)
    (fix:∀p∈Z,mixedSlot H p=mixedSlot H p₀):
    (realRows S) '' Trop Z⊆Trop (toricSupport D.C.w (fun i=>mixedPoint V H p₀ hp (D.C.A i))):=by
  let τ:=mixedPoint V H p₀ hp
  have valid:=(D.active τ ok).1
  have ee:D.C.coeffs τ=(fun i=>τ (D.C.A i)):=by funext i;simp [ChowData.coeffs,D.ones]
  rw [←ee]
  apply FlatSlice16.monomial_push S 1 (by simp [Torus]) (fun p z=>cv.1 p (inc z))
  intro p z
  refine ⟨(0,monMap S p.2),ChowData.toric_of_affine D.C valid _ (mon_torus S (cv.1 p (inc z))) ?_,by simp⟩
  have bs:baseSlot _ τ=mixedSlot H p₀:=by funext i;exact atPoint_var _ _ _ _
  change Fin.append (baseSlot _ τ) (monMap S p.2)∈residualTotal V H S
  rw [bs,←fix p z];exact subset_hull _ ⟨p,inc z,rfl⟩
end EAC.ResultI.Phase15
end

