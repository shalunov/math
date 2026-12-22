module
public import WeightedLeafClockConstants16
@[expose] public section
noncomputable section
open Set Polynomial Algebra
namespace EAC.ResultI.Weighted15.Leaf16.Clock
variable {K E:Type}[Field K][Field E][Algebra ℂ K][Algebra ℂ E]
theorem pder_natural (φ:K→ₐ[ℂ]E)(δ:Derivation ℂ K K)(d:Derivation ℂ E E)
    (comm:∀c,d (φ c)=φ (δ c))(p:K[X]):pder d (p.map φ)=(pder δ p).map φ:=by
  ext i;rw [pder_coeff,coeff_map,coeff_map,pder_coeff];exact comm _
theorem time_natural (φ:K→ₐ[ℂ]E)(δ:Derivation ℂ K K)(d:Derivation ℂ E E)
    (comm:∀c,d (φ c)=φ (δ c))(Δ:Derivation ℂ (T K) (T K))(D:Derivation ℂ (T E) (T E))
    (kd:∀p:K[X],Δ (inc p)=inc (pder δ p))(ed:∀p:E[X],D (inc p)=inc (pder d p))
    (a:T K):D (mapTime φ a)=mapTime φ (Δ a):=by
  obtain ⟨p,q,mon,r⟩:=fraction_monic a
  have nz:inc q≠0:=fun z=>mon.ne_zero (inc_inj (K:=K) (z.trans (map_zero (algebraMap K[X] (T K))).symm))
  rw [(eq_div_iff nz).mpr r,map_div₀,Derivation.leibniz_div,Derivation.leibniz_div]
  simp only [smul_eq_mul,map_add,map_mul,map_sub,map_inv₀,map_pow,map_neg,map_inc,kd,ed,pder_natural φ δ d comm]
theorem constant_poly (δ:Derivation ℂ K K)(p:ℂ[X]):pder δ (p.map (algebraMap ℂ K))=0:=by
  ext i;rw [pder_coeff,coeff_map,Derivation.map_algebraMap,coeff_zero]
theorem kills_time (δ:Derivation ℂ K K)(Δ:Derivation ℂ (T K) (T K))(kd:∀p:K[X],Δ (inc p)=inc (pder δ p))
    (c:T ℂ):Δ (mapTime (Algebra.ofId ℂ K) c)=0:=by
  obtain ⟨p,q,m,rel⟩:=fraction_monic c
  have nq:inc q≠0:=fun z=>m.ne_zero (inc_inj (K:=ℂ) (z.trans (map_zero (algebraMap ℂ[X] (T ℂ))).symm))
  rw [(eq_div_iff nq).mpr rel,map_div₀,map_inc,map_inc,Derivation.leibniz_div,kd,kd]
  have z0:∀r:ℂ[X],inc (pder δ (r.map (Algebra.ofId ℂ K)))=0:=by
    intro r;change inc (pder δ (r.map (algebraMap ℂ K)))=0;rw [constant_poly];exact map_zero _
  rw [z0,z0];simp
def timeAlgebra (φ:K→ₐ[ℂ]E):Algebra (T K) (T E):=(mapTime φ).toRingHom.toAlgebra
end EAC.ResultI.Weighted15.Leaf16.Clock
end
