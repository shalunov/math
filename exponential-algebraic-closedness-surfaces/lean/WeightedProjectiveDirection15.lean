module
public import WeightedGenericCurve15
public import Mathlib.FieldTheory.IsAlgClosed.Basic
@[expose] public section
noncomputable section
open Set IntermediateField
namespace EAC.ResultI.Weighted15
variable {K L J:Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K]
theorem constant_of_algebraic {u:L} (alg:IsAlgebraic K u) : ∃c:K,algebraMap K L c=u := by
  letI : Algebra.IsAlgebraic K K⟮u⟯:=IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  have all : K⟮u⟯=⊥:=K⟮u⟯.eq_bot_of_isAlgClosed_of_isAlgebraic
  have mem:=IntermediateField.mem_adjoin_simple_self K u
  rw [all] at mem
  exact mem

/-- A nonconstant projective direction on a component of the section at
infinity supplies an actual pair of leading coordinates whose ratio is
transcendental. The pivot may be any generically nonvanishing coordinate. -/
theorem projective_ratio (w:J→L) (a:J) (ha:w a≠0)
    (moving:¬∃(scale:L) (_:scale≠0) (c:J→K),∀j,w j=scale*algebraMap K L (c j)) :
    ∃b, w b≠0 ∧ Transcendental K (w b/w a) := by
  classical
  by_contra! no
  have alg (j:J) : IsAlgebraic K (w j/w a) := by
    by_cases z:w j=0
    · rw [z,zero_div];exact isAlgebraic_zero
    · exact not_not.mp (no j z)
  choose c eq using fun j=>constant_of_algebraic (alg j)
  exact moving ⟨w a,ha,c,fun j=>by rw [eq];field_simp⟩

theorem varying_curve_gives_two_scales {k l:ℕ} (hk:0<k) (gap:k<l)
    (u:MvPowerSeries (Fin 1) L) (hu:MvPowerSeries.coeff 0 u≠0)
    (family:J→MvPowerSeries (Fin 1) L)
    (a:J) (ha:MvPowerSeries.coeff 0 (family a)≠0)
    (moving:¬∃(scale:L) (_:scale≠0) (c:J→K),∀j,MvPowerSeries.coeff 0 (family j)=scale*algebraMap K L (c j)) :
    ∃b:J,
    let φ:=physicalEmbedding (K:=L) (fun _:Fin 1=>1) (fun _=>one_ne_zero)
    let τ:Branch L 1:=HahnSeries.single 1 1
    let x:=τ^l*φ (curveFraction (family a) l)
    let y:=τ^l*φ (curveFraction (family b) l)
    let s:=τ^k*φ (curveFraction u k)
    x.orderTop=0 ∧ y.orderTop=0 ∧ s.orderTop=0 ∧
      AlgebraicIndependent K (![x.coeff 0,y.coeff 0]:Fin 2→ResidueField L 1) ∧
      Transcendental K (s.coeff 0) := by
  obtain ⟨b,hb,r⟩:=projective_ratio _ a ha moving
  exact ⟨b,generic_curve_two_scale hk gap u (family a) (family b) hu ha hb r⟩

end EAC.ResultI.Weighted15
end
