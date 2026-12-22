module
public import ProjectivePeakDegree15
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.Pivot15
open Return14 Weighted15
variable {n:ℕ} {V:Set (Point n)} {D:Set (Vec n)}
set_option maxHeartbeats 1200000
/-- Reconstruct the physical coordinate algebra from a faithful realization
of its generators in a subfield of its function field. -/
theorem descend_coords {Y:Set (Vec n)} [IsDomain (CoordRing Y)] {F:Type} [Field F] [Algebra ℂ F]
    (g:F→ₐ[ℂ]FractionRing (CoordRing Y)) (x:Fin n→F)
    (eq:∀j,g (x j)=algebraMap _ _ (variableAt Y j)):
    ∃f:CoordRing Y→ₐ[ℂ]F,Function.Injective f ∧ ∀j,f (variableAt Y j)=x j:=by
  let A:=CoordRing Y; let h:=IsScalarTower.toAlgHom ℂ A (FractionRing A)
  let π:=Ideal.Quotient.mkₐ ℂ (coordIdeal Y)
  let q:=aeval (R:=ℂ) x
  have ee:g.comp q=h.comp π:=by ext j;change g (q (X j))=_;rw [show q (X j)=x j from aeval_X ..];exact eq j
  have e (p:MvPolynomial (Fin n) ℂ):g (q p)=h (π p):=DFunLike.congr_fun ee p
  let f:=Ideal.Quotient.liftₐ (coordIdeal Y) q (fun p hp=>g.injective ((e p).trans (by rw [show π p=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero,map_zero])))
  refine ⟨f,?_,fun j=>aeval_X ..⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v;obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective v
  change q p=0→π p=0
  intro z;apply IsFractionRing.injective A (FractionRing A)
  change h (π p)=h 0;rw [←e,z,map_zero,map_zero]

private theorem extendFrac {R L:Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Field L] [Algebra ℂ L] (f:R→ₐ[ℂ] L) (inj:Function.Injective f) :
    ∃g:FractionRing R→ₐ[ℂ]L,∀r:R,g (algebraMap R _ r)=f r :=by
  exact ⟨IsFractionRing.liftAlgHom inj,fun r=>IsFractionRing.lift_algebraMap (g:=f.toRingHom) inj r⟩
theorem source_in_peak (hv:Irred V) (h:InitialComponent V D) (a:Fin n) (some:∃x∈D,x a≠0):
    let X:Set (Vec (n+1)):=totalChart V a
    let A:=CoordRing X
    letI:(coordIdeal X).IsPrime:=coordPrime X (physical_prime hv h a some).1
    let N:=integralClosure A (FractionRing A)
    ∀Q:Ideal N,∀_:Q.IsPrime,
      let T:=Localization.AtPrime Q
      let ι:=algebraMap A (FractionRing T)
      ∃f:CoordRing (addClosure V)→ₐ[ℂ]FractionRing T, Function.Injective f ∧
        ∀j,f (variableAt (addClosure V) j)=ι (variableAt X j.succ)/ι (variableAt X 0):=by
  let X:Set (Vec (n+1)):=totalChart V a;let A:=CoordRing X
  letI:(coordIdeal X).IsPrime:=coordPrime X (physical_prime hv h a some).1
  let Y:=addClosure V;let B:=CoordRing Y
  letI:(coordIdeal Y).IsPrime:=coordPrime Y (additive_prime hv)
  let N:=integralClosure A (FractionRing A)
  change ∀Q:Ideal N,∀_:Q.IsPrime,∃f:B→ₐ[ℂ]FractionRing (Localization.AtPrime Q),Function.Injective f ∧ ∀j,f (variableAt Y j)=algebraMap A _ (variableAt X j.succ)/algebraMap A _ (variableAt X 0)
  intro Q hQ
  let T:=Localization.AtPrime Q
  let K:=FractionRing T;let F:=FractionRing B
  let ι:=algebraMap A K
  obtain ⟨φ,fi,st,ut⟩:=original_chart_injects hv h a some
  obtain ⟨G,Gv⟩:=extendFrac (R:=A) (L:=F) φ fi
  let Nf:N→ₐ[ℂ]F:=G.comp (normalizationOver ℂ A).val
  have ni:Function.Injective Nf:=G.injective.comp Subtype.val_injective
  have nz (b:Q.primeCompl):IsUnit (Nf b):=isUnit_iff_ne_zero.mpr (fun e=>
    b.property ((ni (e.trans (map_zero _).symm)).symm ▸ Q.zero_mem))
  let f:T→ₐ[ℂ]F:=IsLocalization.liftAlgHom nz
  have si:Function.Injective f:=by
    apply (IsLocalization.lift_injective_iff _).mpr;intro x y
    exact (IsLocalization.injective T Q.primeCompl_le_nonZeroDivisors).eq_iff.trans ni.eq_iff.symm
  obtain ⟨g,extend⟩:=extendFrac (R:=T) (L:=F) f si
  have gg (v:A):g (ι v)=φ v:=by
    change g (algebraMap A K v)=_
    rw [IsScalarTower.algebraMap_apply A T K,IsScalarTower.algebraMap_apply A N T]
    rw [extend]
    change IsLocalization.lift nz (algebraMap N T (algebraMap A N v))=_
    rw [IsLocalization.lift_eq]
    change G (algebraMap A (FractionRing A) v)=φ v
    exact Gv v
  obtain ⟨y,hy,yn⟩:=pivot_affine_nonempty h a some
  have non:algebraMap B F (variableAt Y a)≠0:=by
    intro z;have vz:variableAt Y a=0:=(IsFractionRing.injective B F) (z.trans (map_zero _).symm)
    exact yn ((atPoint_var Y y hy a).symm.trans ((congrArg (atPoint Y y hy) vz).trans (map_zero _)))
  apply descend_coords g
  intro j;rw [map_div₀,gg,gg,st,ut]
  change (algebraMap B F (variableAt Y j)/algebraMap B F (variableAt Y a))/(algebraMap B F (variableAt Y a))⁻¹=_
  rw [div_inv_eq_mul,div_mul_cancel₀ _ non]
end EAC.ResultI.Pivot15
end
