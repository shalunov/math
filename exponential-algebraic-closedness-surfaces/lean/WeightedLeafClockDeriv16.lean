module
public import WeightedLeafClockNatural16
@[expose] public section
noncomputable section
open Set Polynomial Algebra
namespace EAC.ResultI.Weighted15.Leaf16.Clock
variable {K E:Type}[Field K][Field E][Algebra ℂ K][Algebra ℂ E]
theorem mapTime_comp {F:Type}[Field F][Algebra ℂ F](φ:F→ₐ[ℂ]K)(ψ:K→ₐ[ℂ]E)(z:T F):
    mapTime ψ (mapTime φ z)=mapTime (ψ.comp φ) z:=by
  obtain ⟨p,q,m,e⟩:=fraction_monic z
  have nz:inc q≠0:=fun z=>m.ne_zero (inc_inj (K:=F) (z.trans (map_zero (algebraMap F[X] (T F))).symm))
  rw [(eq_div_iff nz).mpr e,map_div₀,map_inc,map_inc,map_div₀,map_inc,map_inc,map_div₀,map_inc,map_inc]
  simp only [Polynomial.map_map,AlgHom.comp_toRingHom]
def clockDerivation (Δ:Derivation ℂ (T K) (T K))(kill:∀c:T ℂ,Δ (mapTime (Algebra.ofId ℂ K) c)=0):
    letI:=timeAlgebra (Algebra.ofId ℂ K);Derivation (T ℂ) (T K) (T K):=by
  letI:=timeAlgebra (Algebra.ofId ℂ K)
  refine Derivation.mk' (R:=T ℂ) (D:={toFun:=Δ, map_add':=fun x y=>map_add Δ x y,map_smul':= ?_}) (fun x y=>Δ.leibniz x y)
  intro c x
  change Δ (mapTime (Algebra.ofId ℂ K) c*x)=mapTime (Algebra.ofId ℂ K) c*Δ x
  rw [Derivation.leibniz,kill];simp
theorem time_tower (φ:K→ₐ[ℂ]E):
    letI:=timeAlgebra (Algebra.ofId ℂ K);letI:=timeAlgebra (Algebra.ofId ℂ E);letI:=timeAlgebra φ
    IsScalarTower (T ℂ) (T K) (T E):=by
  letI:=timeAlgebra (Algebra.ofId ℂ K);letI:=timeAlgebra (Algebra.ofId ℂ E);letI:=timeAlgebra φ
  apply IsScalarTower.of_algebraMap_eq;intro c
  change mapTime (Algebra.ofId ℂ E) c=mapTime φ (mapTime (Algebra.ofId ℂ K) c)
  rw [mapTime_comp]
  have e:φ.comp (Algebra.ofId ℂ K)=Algebra.ofId ℂ E:=by ext
  rw [e]
end EAC.ResultI.Weighted15.Leaf16.Clock
end
