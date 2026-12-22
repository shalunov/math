module
public import WeightedCrossingPair15
public import Directions
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Weighted15

/-- A chart-level unit-times-monomial expression along the two intersecting
boundary divisors. The equalities are required only off both divisors. -/
def SNCOrder (f : (ℂ × ℂ) → ℂ) (a b : ℤ) (c : ℂ) : Prop :=
  c≠0 ∧ ∃ u : (ℂ × ℂ) → ℂ, ContinuousAt u 0 ∧ u 0=c ∧
    ∀ᶠ z in 𝓝 (0:ℂ × ℂ), z.1≠0 → z.2≠0 → f z=u z*z.1^(-a)*z.2^(-b)

def covering (p q:ℕ) (s:Vec 2) (t:ℂ) : ℂ × ℂ := (t^p*s 0,t^q*s 1)

theorem covering_limit {p q:ℕ} (hp:0<p) (hq:0<q) (s:Vec 2) :
    Tendsto (covering p q s) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
  have c : Continuous (covering p q s) := by unfold covering; fun_prop
  have e : covering p q s 0=0 := by simp [covering,zero_pow hp.ne',zero_pow hq.ne']
  exact e ▸ c.continuousAt.continuousWithinAt.tendsto

theorem order_cancellation (t u v c:ℂ) (ht:t≠0) (p q:ℕ) (a b:ℤ) :
    t^((p:ℤ)*a+(q:ℤ)*b) * (c*((t^p)*u)^(-a)*((t^q)*v)^(-b)) = c*u^(-a)*v^(-b) := by
  rw [mul_zpow,mul_zpow,← zpow_natCast t p,← zpow_natCast t q,←zpow_mul,←zpow_mul]
  calc
    _ = (t^((p:ℤ)*a+(q:ℤ)*b) * t^((p:ℤ)*(-a)) * t^((q:ℤ)*(-b))) * (c*u^(-a)*v^(-b)) := by ring
    _ = _ := by rw [←zpow_add₀ ht,←zpow_add₀ ht]; ring_nf; simp

theorem crossing_order_limit {f : (ℂ × ℂ) → ℂ} {a b:ℤ} {c:ℂ} (ord:SNCOrder f a b c)
    {p q:ℕ} (hp:0<p) (hq:0<q) (s:Vec 2) (hs:Torus s) :
    Tendsto (fun t : ℂ=>t^((p:ℤ)*a+(q:ℤ)*b)*f (covering p q s t)) (𝓝[≠] 0)
      (𝓝 (c*(s 0)^(-a)*(s 1)^(-b))) := by
  obtain ⟨_,u,hu,rfl,term⟩ := ord
  have near := covering_limit hp hq s
  apply ((hu.tendsto.comp near).mul_const ((s 0)^(-a)) |>.mul_const ((s 1)^(-b))).congr'
  filter_upwards [near.eventually term,self_mem_nhdsWithin] with t z ht
  have tn : t≠0:=ht
  have den : (covering p q s t).1≠0 := mul_ne_zero (pow_ne_zero _ tn) (hs 0)
  have den' : (covering p q s t).2≠0 := mul_ne_zero (pow_ne_zero _ tn) (hs 1)
  rw [z den den']
  exact (order_cancellation t _ _ _ tn p q a b).symm

end EAC.ResultI.Weighted15
end
