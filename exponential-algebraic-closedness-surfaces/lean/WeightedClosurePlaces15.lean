module
public import WeightedPhysicalClosure15
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.Weighted15
open Return14
variable {n:ℕ} {J F:Type} [Field F] [Algebra ℂ F]

/-- The classical points of the coordinate algebra of the weighted total
space are exactly the zero set of the equations vanishing on the actual
scaled complex points with t ≠ 0. This includes the special fibre at
t=0; no scheme-reducedness or generic dominance assumption is required. -/
theorem physical_closure_places (Y:Set (Vec n)) (x:J→Polynomial (CoordRing Y))
    (i:Polynomial (CoordRing Y)→ₐ[ℂ]F) (inj:Function.Injective i) (v:J→ℂ) :
    (∀p:MvPolynomial J ℂ,(∀y,∀hy:y∈Y,∀t:ℂ,t≠0 →
      eval (fun j=>specializeTotal Y y hy t (x j)) p=0) → eval v p=0) ↔
    ∃ω:ScaledChart ℂ (i∘x)→ₐ[ℂ]ℂ,∀j,ω (chartGen (K:=ℂ) (i∘x) j)=v j := by
  classical
  let a:=i∘x
  let f:=aeval (R:=ℂ) a
  let A:=ScaledChart ℂ a
  let h:=Subalgebra.equivOfEq A f.range (Algebra.adjoin_range_eq_range_aeval ℂ a)
  let g:=h.symm.toAlgHom.comp f.rangeRestrict
  have sur : Function.Surjective g:=h.symm.surjective.comp f.rangeRestrict_surjective
  have compg (p:MvPolynomial J ℂ) : (g p).val=f p:=rfl
  have gen (j:J) : g (X j)=chartGen (K:=ℂ) a j:=Subtype.ext (aeval_X a j)
  constructor
  · intro defn
    have ker : RingHom.ker g.toRingHom ≤ RingHom.ker (aeval (R:=ℂ) v).toRingHom := by
      intro p hp
      apply defn
      apply (scaled_total_ideal Y x i inj p).mp
      exact congrArg Subtype.val (show g p=0 from hp)
    let ω:=AlgHom.liftOfSurjective g sur (aeval (R:=ℂ) v) ker
    exact ⟨ω,fun j=>(congrArg ω (gen j)).symm.trans
      ((AlgHom.liftOfSurjective_apply g sur _ ker (X j)).trans (aeval_X v j))⟩
  · rintro ⟨ω,eq⟩ p hp
    have gp:g p=0:=Subtype.ext ((scaled_total_ideal Y x i inj p).mpr hp)
    have e : ω.comp g=aeval (R:=ℂ) v := MvPolynomial.algHom_ext fun j=>by rw [AlgHom.comp_apply,gen,eq,aeval_X]
    change aeval v p=0
    rw [← e,AlgHom.comp_apply,gp,map_zero]

end EAC.ResultI.Weighted15
end
