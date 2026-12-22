module
public import StrictChowData15
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial Cardinal
open scoped Classical
namespace EAC.ResultI.Return14
variable {B T:Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
  [CommRing T] [IsDomain T] [Algebra ℂ T]
theorem proper_quotient_rank (f:B→ₐ[ℂ]T) (sur:Function.Surjective f) (noninj:¬Function.Injective f) :
    trdeg ℂ T<trdeg ℂ B := by
  by_contra! high
  obtain ⟨Y,basis⟩:=exists_isTranscendenceBasis ℂ T
  choose z lift using fun i:Y=>sur i.val
  have eq : (f ∘ z)=(fun i:Y=>i.val) := funext lift
  have alg:AlgebraicIndependent ℂ z := AlgebraicIndependent.of_comp f (eq ▸ basis.1)
  have main:IsTranscendenceBasis ℂ z := alg.isTranscendenceBasis_of_trdeg_le (trdeg_lt_aleph0_of_finiteType (R:=ℂ) (S:=B)) (high.trans_eq basis.cardinalMk_eq_trdeg.symm)
  let R:=adjoin ℂ (range z)
  have small : (RingHom.ker f.toRingHom).under R=⊥ := by
    apply le_antisymm _ bot_le
    rintro y hy
    change f y.val=0 at hy
    have mem:=y.property
    change y.val∈adjoin ℂ (range z) at mem
    rw [adjoin_range_eq_range_aeval] at mem
    obtain ⟨P,hP⟩:=mem
    change aeval z P=y.val at hP
    have val : aeval (f ∘ z) P=0 := by
      change aeval (fun i=>f (z i)) P=0
      rw [←MvPolynomial.comp_aeval_apply,hP,hy]
    have nz: P=0 := (algebraicIndependent_iff.mp (eq ▸ basis.1)) P val
    exact Ideal.mem_bot.mpr (Subtype.ext (by rw [←hP,nz,map_zero];rfl))
  apply noninj;intro b c e
  by_contra neq
  have mem:b-c∈RingHom.ker f.toRingHom:=by change f (b-c)=0;rw [map_sub,e,sub_self]
  exact Ideal.under_ne_bot_of_algebraic_mem (R:=R) (sub_ne_zero.mpr neq) mem (main.isAlgebraic.isAlgebraic _) small
end EAC.ResultI.Return14
end
