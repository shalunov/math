module
public import StrictMovingUnits15
public import StrictCanonicalChow15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Return14
open StrictCone.Freeze15
variable {q n m N a e d:ℕ} {B:Set (Vec a)}
def weightForm (v:HExp q N m) (i:Fin m) (t:Vec N):ℂ:=∑j,(exponentRow v i j:ℂ)*t j
def expV (x:Vec N):Vec N:=fun j=>Complex.exp (x j)
theorem exp_scaled (v:HExp q N m) (c:Vec m) (x:Vec N) (i:Fin m) :
    scaledRecord v c (expV x) i=c i*Complex.exp (weightForm v i x) := character_weight v c x i

theorem exp_scaled_nz (v:HExp q N m) (c:Vec m) (x:Vec N) (i:Fin m) (nc:c i≠0) :
    scaledRecord v c (expV x) i≠0:=by rw [exp_scaled];exact mul_ne_zero nc (Complex.exp_ne_zero _)

theorem split_scaled (v:HExp q N m) (c b E:Vec m) (L g:Vec N) (eq:∀i,b i=c i*E i) :
    scaledRecord v b (expV (L+g))=weightedRecord (scaledRecord v c (expV L)) E (weightForm v) g := by
  funext i
  simp only [weightedRecord,exp_scaled,weightForm,Pi.add_apply,mul_add,Finset.sum_add_distrib,Complex.exp_add,eq i]
  ring

/-- Uniform physical support return on a compact complex window from the actual O1 data.
The moving coefficient ratios, validity of all true fibres, and nonzero limiting polynomial
are proved internally. Only the frozen ratio limit and its explicitly stated
survivor/loser weight conditions are supplied. -/
theorem O1_uniform_support (c:ChowData B n) (distinct:Function.Injective c.w) (Y:Set (Vec (a+n)))
    (h:CoordRing B) (valid:∀τ:CoordRing B→ₐ[ℂ]ℂ,τ h≠0→c.valid Y τ)
    (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ) {x:Vec (d+1)} {order:Fin c.m→ℤ} {u:Fin c.m→Vec (d+1)→ℂ}
    (O1:CoefficientsOn τ c.A c.Q h x order u) (f:ℕ→Vec (d+1)) (p:ℕ→Vec e→Vec (d+1))
    (K:Set (Vec e)) (cp:IsCompact K) (fr:Tendsto f atTop (𝓝 x)) (mv:TendstoUniformlyOn p (fun _=>x) atTop K)
    (time:∀ᶠ j in atTop,(f j) 0≠0 ∧∀z∈K,(p j z) 0=(f j) 0)
    (L:ℕ→Vec (n+1)) (g:ℕ→Vec e→Vec (n+1)) (k:Fin c.m) (pivot:c.A k≠0) (s:Vec c.m)
    (frozen:Tendsto (fun j=>ratio (scaledRecord c.w (c.coeffs (τ (f j))) (expV (L j))) k) atTop (𝓝 s))
    (U:Set (Vec (n+1))) (active:∀j,∀z∈K,g j z∈U)
    (ann:∀i,s i≠0→∀v∈U,weightForm c.w i v=weightForm c.w k v)
    (losing:∀i,s i=0→∃M:ℝ,∀ᶠ j in atTop,∀z∈K,(weightForm c.w i (g j z)-weightForm c.w k (g j z)).re≤M):
    (∃H,HEval c.w s H≠0) ∧ (∀i,¬AtLeast (normalizedChart (HSupport c.w s) i) id (c.d+1)) ∧
      UniformAffineReturn (fun j z=>diagAffine (expV (L j+g j z)) '' baseFibre Y (baseSlot B (τ (p j z))))
        K {y|Fin.cons 1 y∈HSupport c.w s} := by
  let F j:=scaledRecord c.w (c.coeffs (τ (f j))) (expV (L j))
  let E j z i:=changeUnit c τ (p j z) (f j) i
  let C j z:=weightedRecord (F j) (E j z) (weightForm c.w) (g j z)
  obtain ⟨units,good⟩:=moving_units c τ O1 f p K cp fr mv time
  have lim:TendstoUniformlyOn (fun j z=>ratio (C j z) k) (fun _=>s) atTop K:=
    record_return F E (weightForm c.w) g U k s K cp frozen units active ann losing
  have live:∃H,HEval c.w s H≠0:=by
    apply distinct_live distinct
    have one:s k=1:=by
      apply tendsto_nhds_unique (tendsto_pi_nhds.mp frozen k)
      apply tendsto_const_nhds.congr'
      filter_upwards [good] with j hj
      exact (div_self (exp_scaled_nz _ _ _ _ ((hj.2.1 k).mpr pivot))).symm
    intro zero;rw [zero] at one;exact zero_ne_one one
  refine ⟨live,chow_dimension _ _ live,?_⟩
  apply uniform_eventual_return c.w _ (fun j z=>c.coeffs (τ (p j z))) _ K _ s _ lim live
  filter_upwards [good] with j hj z hz
  obtain ⟨nonzero,sp,same⟩:=hj.2.2 z hz
  have eq:scaledRecord c.w (c.coeffs (τ (p j z))) (expV (L j+g j z))=C j z:=
    split_scaled c.w _ _ _ _ _ same
  obtain ⟨_,_,_,_,_,hit⟩:=valid _ nonzero
  refine ⟨fun i=>Complex.exp_ne_zero _,hit,fun H=>?_⟩
  rw [←eq]
  exact ratio_zeros _ _ _ (exp_scaled_nz _ _ _ _ ((sp k).mpr pivot)) _
end EAC.ResultI.Return14
end
