module
public import StrictEventualReturn15
public import StrictChowFreeze15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Return14
open StrictCone.Freeze15
variable {a n e d:ℕ} {B:Set (Vec a)}
def changeUnit (c:ChowData B n) (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ)
    (p:Vec (d+1)) (f:Vec (d+1)) (i:Fin c.m) :ℂ :=
  if c.A i=0 then 1 else c.coeffs (τ p) i/c.coeffs (τ f) i

/-- O1 applies to the actual projective record uniformly throughout moving complex
parameter windows. Inactive coefficients are assigned comparison unit 1, not 0/0. -/
theorem moving_units (c:ChowData B n) (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ)
    {h:CoordRing B} {x:Vec (d+1)} {k:Fin c.m→ℤ} {u:Fin c.m→Vec (d+1)→ℂ}
    (O1:CoefficientsOn τ c.A c.Q h x k u) (f:ℕ→Vec (d+1)) (p:ℕ→Vec e→Vec (d+1))
    (K:Set (Vec e)) (cp:IsCompact K) (fr:Tendsto f atTop (𝓝 x))
    (mv:TendstoUniformlyOn p (fun _=>x) atTop K)
    (time:∀ᶠ j in atTop,(f j) 0≠0 ∧∀z∈K,(p j z) 0=(f j) 0) :
    TendstoUniformlyOn (fun j z i=>changeUnit c τ (p j z) (f j) i) (fun _=>(1:Vec c.m)) atTop K ∧
    ∀ᶠ j in atTop,τ (f j) h≠0 ∧(∀i,c.coeffs (τ (f j)) i≠0 ↔ c.A i≠0) ∧
      ∀z∈K,τ (p j z) h≠0 ∧(∀i,c.coeffs (τ (p j z)) i≠0 ↔ c.A i≠0) ∧
      ∀i,c.coeffs (τ (p j z)) i=c.coeffs (τ (f j)) i*changeUnit c τ (p j z) (f j) i := by
  constructor
  · apply uniform_on_compact_of_moving _ _ cp continuousOn_const
    intro j jt z zk _ _ _
    have l:=uniformly_constant_moving mv jt zk
    apply tendsto_pi_nhds.mpr;intro i
    by_cases az:c.A i=0
    · simpa [changeUnit,az] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℂ)) atTop (𝓝 1))
    · have ce:=O1.2 i az
      apply (ce.relative_stability (fun l=>p (j l) (z l)) (f∘j) l (fr.comp jt) ?_).congr'
      · filter_upwards with a; simp [changeUnit,az,ChowData.coeffs]
      · filter_upwards [jt.eventually time] with l ts;exact ⟨ts.2 _ (zk l),ts.1⟩
  · filter_upwards [fr.eventually O1.1,uniform_pred p x K mv O1.1,time] with j ff pp ts
    obtain ⟨hf,sf⟩:=ff ts.1
    refine ⟨hf,fun i=>(sf i).2,fun z hz=>?_⟩
    obtain ⟨hp,sp⟩:=pp z hz ((ts.2 z hz).trans_ne ts.1)
    refine ⟨hp,fun i=>(sp i).2,fun i=>?_⟩
    by_cases az:c.A i=0
    · simp [changeUnit,az,ChowData.coeffs]
    · rw [changeUnit,if_neg az]
      have a:c.coeffs (τ (f j)) i≠0:=((sf i).2).mpr az
      field_simp

end EAC.ResultI.Return14
end
