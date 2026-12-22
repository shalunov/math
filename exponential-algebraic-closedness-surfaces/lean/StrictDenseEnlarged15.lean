module
public import StrictActualExponential15
public import StrictProperRank15
@[expose] public section
noncomputable section
open Set Filter Topology Module MvPolynomial Algebra Cardinal
namespace EAC.ResultI.StrictCone.Freeze15.Hol
variable {d h:ℕ} (p:Vec d)
variable {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

theorem injective_chart (σ:A→ₐ[ℂ]M p) (q:Fin d→A) (co:∀i,σ (q i)=coor p i)
    (degree:trdeg ℂ A≤d):Function.Injective σ:=by
  by_contra bad
  let f:=σ.rangeRestrict
  have fail:¬Function.Injective f:=fun inj=>bad (fun a b e=>inj (Subtype.ext e))
  have low:=Return14.proper_quotient_rank f σ.rangeRestrict_surjective fail
  have ind:AlgebraicIndependent ℂ (fun i=>f (q i)):=by
    apply AlgebraicIndependent.of_comp σ.range.val
    convert independent_coordinates p using 1
    exact funext co
  have big:=ind.cardinalMk_le_trdeg
  exact (low.trans_le degree).not_ge (by simpa using big)

theorem transcendental_of_nonconstant {K:Type} [Field K] [Algebra ℂ K] (x:K)
    (nc:∀b:ℂ,x≠algebraMap ℂ K b):Transcendental ℂ x:=by
  intro ac
  have dg:=IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible ac.isIntegral)
  have eq:=minpoly.aeval ℂ x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one dg,minpoly.monic ac.isIntegral,Polynomial.C_1,one_mul,
    map_add,Polynomial.aeval_X,Polynomial.aeval_C,add_eq_zero_iff_eq_neg] at eq
  exact nc _ (eq.trans (map_neg _ _).symm)

/-- Dense enlarged chart without assuming its additive projection is dense:
bounded dimension and an honest coordinate chart force the coordinate-ring
map injective. The original freeness is tested in the affine algebra A,
and no differential or compactification witness is needed. -/
theorem dense_enlarged (σ:A→ₐ[ℂ]M p) (q:Fin d→A) (co:∀i,σ (q i)=coor p i)
    (degree:trdeg ℂ A≤d) (z:Fin h→A) (f:Fin h→Vec d→ℂ) (an:∀i,AnalyticAt ℂ (f i) p)
    (realize:∀i,σ (z i)=ofHol p (f i) (an i))
    (free:∀r:Row h,r≠0→∀b:ℂ,(∑i,r i • z i)≠algebraMap ℂ A b):
    ∀P:MvPolynomial (Fin h) A,eval₂ σ.toRingHom (fun i=>ofHol p (fun x=>Complex.exp (f i x)) (an i).cexp) P=0→P=0:=by
  let K:=FractionRing A
  let inc:=algebraMap A K
  have inj:=injective_chart p σ q co degree
  let ι:K→ₐ[ℂ]M p:=IsFractionRing.liftAlgHom inj
  letI : Algebra K (M p):=ι.toRingHom.toAlgebra
  letI : IsScalarTower ℂ K (M p):=IsScalarTower.of_algebraMap_eq fun c=>(ι.commutes c).symm
  letI : CharZero K:=⟨fun a b e=>Nat.cast_injective (R:=ℂ) ((algebraMap ℂ K).injective (by simpa only [map_natCast] using e))⟩
  have eq (a:A):algebraMap K (M p) (inc a)=σ a:=IsFractionRing.lift_algebraMap (K:=K) (g:=σ.toRingHom) inj a
  have deg:trdeg ℂ K≤d:=by
    change trdeg ℂ (FractionRing A)≤d
    rw [←trdeg_add_eq ℂ A,trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic (S:=FractionRing A) (nonZeroDivisors A)),add_zero]
    exact degree
  have ind:=exponential_chart p (inc ∘ q) (fun i=>(eq _).trans (co i)) deg (inc ∘ z) f an (fun i=>(eq _).trans (realize i)) (by
    intro r hr
    apply transcendental_of_nonconstant;intro b hb;apply free r hr b
    apply IsFractionRing.injective A K
    rw [map_sum];simp only [map_zsmul]
    exact hb.trans (IsScalarTower.algebraMap_apply ℂ A K b))
  intro P vanish
  have nz:=algebraicIndependent_iff.mp ind (MvPolynomial.map inc P)
  apply MvPolynomial.map_injective inc (IsFractionRing.injective A K)
  rw [map_zero];apply nz
  rw [aeval_def,eval₂_map]
  have E:(algebraMap K (M p)).comp inc=σ.toRingHom:=RingHom.ext eq
  rw [E];exact vanish

end EAC.ResultI.StrictCone.Freeze15.Hol
end
