module
public import WeightedLeafClockPlaces16
public import WeightedJetInverse16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Weighted15.Leaf16.Clock
variable {K:Type}[Field K][Algebra ℂ K]
abbrev nearClock := 𝓝[≠] (0:ℂ)
abbrev ClockGerm (K:Type) := Germ nearClock K
def evPoly : K[X]→+*ClockGerm K where
  toFun p:=Germ.ofFun (fun t:ℂ=>p.eval (algebraMap ℂ K t))
  map_zero':=Germ.coe_eq.mpr (.of_forall fun _=>eval_zero)
  map_one':=Germ.coe_eq.mpr (.of_forall fun _=>eval_one)
  map_add' p q:=Germ.coe_eq.mpr (.of_forall fun _=>eval_add)
  map_mul' p q:=Germ.coe_eq.mpr (.of_forall fun _=>eval_mul)
theorem ev_unit (p:K[X]⁰):IsUnit (evPoly (p:K[X])):=by
  obtain e:=time_generic (mem_nonZeroDivisors_iff_ne_zero.mp p.property)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨Germ.ofFun (fun t:ℂ=>((p:K[X]).eval (algebraMap ℂ K t))⁻¹),Germ.coe_eq.mpr ?_⟩
  filter_upwards [e] with t ht;exact mul_inv_cancel₀ ht
def formalAtClock : T K→+*ClockGerm K:=IsLocalization.lift (S:=T K) ev_unit
theorem formal_poly (p:K[X]):formalAtClock (inc p)=evPoly p:=IsLocalization.lift_eq _ _
def repClock (a:T K):ℂ→K:=Quotient.out (formalAtClock a)
theorem rep_ok (a:T K):Germ.ofFun (repClock a)=formalAtClock a:=Quotient.out_eq _
theorem clock_polynomial (p:K[X]):repClock (inc p)=ᶠ[nearClock] fun t=>p.eval (algebraMap ℂ K t):=
  Germ.coe_eq.mp ((rep_ok _).trans (formal_poly _))
theorem clock_mul (a b:T K):repClock (a*b)=ᶠ[nearClock] fun t=>repClock a t*repClock b t:=by
  apply Germ.coe_eq.mp
  change Germ.ofFun (repClock (a*b))=Germ.ofFun (repClock a)*Germ.ofFun (repClock b)
  simp only [rep_ok,map_mul]
theorem clock_add (a b:T K):repClock (a+b)=ᶠ[nearClock] fun t=>repClock a t+repClock b t:=by
  apply Germ.coe_eq.mp
  change Germ.ofFun (repClock (a+b))=Germ.ofFun (repClock a)+Germ.ofFun (repClock b)
  simp only [rep_ok,map_add]
theorem clock_ne {a:T K}(ne:a≠0):∀ᶠt in nearClock,repClock a t≠0:=by
  have eq:repClock 1=ᶠ[nearClock] (fun _=>1:ℂ→K):=Germ.coe_eq.mp ((rep_ok _).trans (map_one _))
  filter_upwards [clock_mul a a⁻¹,eq] with t m e;rw [mul_inv_cancel₀ ne,e] at m
  intro z;rw [z,zero_mul] at m;exact one_ne_zero m

theorem clock_ratio (a:T K)(p q:K[X])(ne:q≠0)(eq:a*inc q=inc p):
    repClock a=ᶠ[nearClock] fun t=>p.eval (algebraMap ℂ K t)/q.eval (algebraMap ℂ K t):=by
  filter_upwards [clock_mul a (inc q),clock_polynomial p,clock_polynomial q,time_generic ne] with t m n d dn
  rw [eq,n,d] at m;exact (eq_div_iff dn).mpr m.symm

theorem clock_deriv (δ:Derivation ℂ K K)(Δ:Derivation ℂ (T K) (T K))
    (rd:∀p:K[X],Δ (inc p)=inc (pder δ p))(a:T K):
    repClock (Δ a)=ᶠ[nearClock] fun t=>δ (repClock a t):=by
  obtain ⟨p,q,mon,eq⟩:=fraction_monic a
  have np:inc q≠0:=fun h=>mon.ne_zero (inc_inj (h.trans (map_zero (algebraMap K[X] (T K))).symm))
  have fr:Δ a*inc (q^2)=inc ((pder δ p)*q-p*(pder δ q)):=by
    rw [(eq_div_iff np).mpr eq,Derivation.leibniz_div,rd,rd]
    change _*(algebraMap K[X] (T K)) (q^2)=(algebraMap K[X] (T K)) _
    simp only [map_pow,map_sub,map_mul,smul_eq_mul];change _*inc q^2=_;field_simp;unfold inc;ring
  filter_upwards [clock_ratio a p q mon.ne_zero eq,clock_ratio (Δ a) _ _ (pow_ne_zero 2 mon.ne_zero) fr,time_generic mon.ne_zero] with t av dv nz
  rw [dv,av,Derivation.leibniz_div,eval_differentiates,eval_differentiates,eval_sub,eval_mul,eval_mul,eval_pow]
  simp only [smul_eq_mul];field_simp <;> ring

end EAC.ResultI.Weighted15.Leaf16.Clock
end
