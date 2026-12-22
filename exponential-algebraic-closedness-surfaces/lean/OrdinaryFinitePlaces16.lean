module
public import OrdinaryProperFrame16
public import StrictConstructibleCalculus14
public import StrictPrincipalDense14
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Ordinary16
open Return14
theorem scalar_bounded {T:Type} [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T]
    {P:(T→ₐ[ℂ]ℂ)→Prop} (test:PlaceConstructible T P) (f:T) (C:ℝ)
    (bound:∀τ,P τ→‖τ f‖≤C):{z:ℂ|∃τ,P τ ∧ τ f=z}.Finite:=by
  classical
  let m:ℂ[X]→ₐ[ℂ]T:=aeval f
  obtain ⟨S,c,e⟩:=test.image m
  obtain ⟨D,rfl⟩:=PrimeSpectrum.exists_constructibleSetData_iff.mpr c
  let part:=fun j:D=>{z:ℂ|(j.val.f).eval z≠0 ∧ ∀i,(j.val.g i).eval z=0}
  have eq(z:ℂ):(∃τ,P τ ∧ τ f=z) ↔ ∃j:D,z∈part j:=by
    constructor
    · rintro ⟨τ,h,rfl⟩
      have h0:= (e (aeval (τ f))).mp ⟨τ,h,by ext;simp [m]⟩
      simp only [PrimeSpectrum.ConstructibleSetData.toSet,mem_iUnion,exists_prop] at h0
      obtain ⟨j,inD,hj⟩:=h0
      exact ⟨⟨j,inD⟩,by simpa [part,aeval_def] using (basic_places j _).mp hj⟩
    rintro ⟨j,hj⟩
    have b:(placePoint (aeval (R:=ℂ) z))∈j.val.toSet:=(basic_places j.val _).mpr (by simpa [part,aeval_def] using hj)
    have h0:= (e (aeval z)).mpr (by exact mem_iUnion.mpr ⟨j.val,mem_iUnion.mpr ⟨j.property,b⟩⟩)
    obtain ⟨τ,h,eq⟩:=h0
    exact ⟨τ,h,by simpa [m] using DFunLike.congr_fun eq X⟩
  have fin (j:D):(part j).Finite:=by
    by_cases nz:∃i,j.val.g i≠0
    · obtain ⟨i,ni⟩:=nz
      exact ((j.val.g i).finite_setOfPred_isRoot ni).subset (fun z h=>h.2 i)
    push_neg at nz
    by_cases nf:j.val.f=0
    · apply finite_empty.subset;intro z h;exact h.1 (by simp [nf])
    obtain ⟨M,hi⟩:=(((j.val.f).finite_setOfPred_isRoot nf).image (fun v:ℂ=>‖v‖)).bddAbove
    let r:=max (max M C) 0+1
    have rp:0<r:=by dsimp [r];positivity
    have nb:‖(r:ℂ)‖=r:=by simp [rp.le]
    have gtM:M<r:=lt_of_le_of_lt ((le_max_left M C).trans (le_max_left ..)) (lt_add_one ..)
    have gtC:C<r:=lt_of_le_of_lt ((le_max_right M C).trans (le_max_left ..)) (lt_add_one ..)
    have nh:(j.val.f).eval (r:ℂ)≠0:=by
      intro z;have h:=hi (show ‖(r:ℂ)‖∈_ from ⟨_,z,rfl⟩);rw [nb] at h;exact gtM.not_ge h
    obtain ⟨τ,h,eq⟩:=(eq (r:ℂ)).mpr ⟨j,nh,fun i=>by simp [nz i]⟩
    exact (gtC.not_ge (nb ▸ (eq ▸ bound τ h))).elim
  exact (finite_iUnion fin).subset (fun z h=>mem_iUnion.mpr ((eq z).mp h))

end EAC.ResultI.StrictCone.Ordinary16
end
