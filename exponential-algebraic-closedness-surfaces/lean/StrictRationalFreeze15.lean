module
public import StrictFiniteFreeze15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictCone.Freeze15
variable {d : ℕ} {J:Type} [Fintype J]

/-- An actual uniform finite pole along the vertical coordinate. The
exponent clearing a base function is independent of the center. -/
def FinitePole (f:Vec (d+1)→ℂ) (x:Vec (d+1)) :=
  ∃p:ℕ,∃h:Vec (d+1)→ℂ, AnalyticAt ℂ h x ∧ ∀ᶠ z in 𝓝 x,z 0≠0→(z 0)^p*f z=h z

def ActiveGerm (f:Vec (d+1)→ℂ) (x:Vec (d+1)) := ∃ᶠ z in 𝓝 x,z 0≠0 ∧ f z≠0

def OrderUnit (f:Vec (d+1)→ℂ) (x:Vec (d+1)) (k:ℤ) (u:Vec (d+1)→ℂ) :=
  AnalyticAt ℂ u x ∧ u x≠0 ∧ ∀ᶠ z in 𝓝 x,z 0≠0→f z=(z 0)^k*u z

theorem meromorphic_orders (v:Fin d→ℝ) (f:J→Vec (d+1)→ℂ)
    (pole:∀j,FinitePole (f j) (center v)) (non:∀j,ActiveGerm (f j) (center v)) :
    ∃k:J→ℤ,∃u:J→Vec (d+1)→ℂ, ∃ᶠ b in 𝓝 v,∀j,OrderUnit (f j) (center b) (k j) (u j) := by
  choose p h ah wh using pole
  have active (j:J):¬h j=ᶠ[𝓝 (center v)] (fun _=>0):=by
    intro h0
    obtain ⟨z,⟨z0,nz⟩,zero,fc⟩:=((non j).and_eventually (h0.and (wh j))).exists
    exact (mul_ne_zero (pow_ne_zero _ z0) nz) ((fc z0).trans zero)
  obtain ⟨a,u,_,good⟩:=simultaneous_orders v h ah active
  refine ⟨fun j=>(a j:ℤ)-p j,u,?_⟩
  apply good.mp
  have tc:=centers_cont (d:=d) |>.continuousAt (x:=v)
  filter_upwards [eventually_all.mpr (fun j=>tc.eventually (wh j).eventually_nhds)] with b hb gb j
  refine ⟨(gb j).1,(gb j).2.1,?_⟩
  filter_upwards [hb j,(gb j).2.2] with z eq pu z0
  rw [zpow_sub₀ z0,zpow_natCast,zpow_natCast]
  have h':= (eq z0).trans pu
  field_simp [pow_ne_zero _ z0]
  linear_combination h'

theorem OrderUnit.div {a b u v:Vec (d+1)→ℂ} {x:Vec (d+1)} {k l:ℤ}
    (A:OrderUnit a x k u) (B:OrderUnit b x l v) :
    OrderUnit (fun z=>a z / b z) x (k-l) (fun z=>u z/v z) := by
  refine ⟨A.1.fun_div B.1 B.2.1, div_ne_zero A.2.1 B.2.1,?_⟩
  filter_upwards [A.2.2,B.2.2] with z az bz z0
  rw [az z0,bz z0,zpow_sub₀ z0];ring

theorem OrderUnit.relative_stability {a u:Vec (d+1)→ℂ} {x:Vec (d+1)} {k:ℤ} (A:OrderUnit a x k u)
    {ι:Type*} {l:Filter ι} (p q:ι→Vec (d+1)) (pp:Tendsto p l (𝓝 x)) (qq:Tendsto q l (𝓝 x))
    (same:∀ᶠ i in l,(p i) 0=(q i) 0 ∧ (q i) 0≠0) :
    Tendsto (fun i=>a (p i)/a (q i)) l (𝓝 1) := by
  have t:= (A.1.continuousAt.tendsto.comp pp).div (A.1.continuousAt.tendsto.comp qq) A.2.1
  rw [div_self A.2.1] at t
  apply t.congr'
  filter_upwards [pp.eventually A.2.2,qq.eventually A.2.2,same] with i hp hq h
  change u (p i)/u (q i)=_
  rw [hp (h.1.trans_ne h.2),hq h.2,h.1,mul_div_mul_left _ _ (zpow_ne_zero _ h.2)]

/-- O1 for actual normalized projective coefficients, with the same
choice of center also avoiding zeros of all denominators. Ordering occurs
before this center is chosen. -/
theorem rational_O1 (v:Fin d→ℝ) (num den:J→Vec (d+1)→ℂ)
    (np:∀j,FinitePole (num j) (center v)) (dp:∀j,FinitePole (den j) (center v))
    (nn:∀j,ActiveGerm (num j) (center v)) (dn:∀j,ActiveGerm (den j) (center v)) :
    ∃k:J→ℤ,∃u:J→Vec (d+1)→ℂ,∃ᶠ b in 𝓝 v,∀j,
      OrderUnit (fun z=>num j z/den j z) (center b) (k j) (u j) ∧
      (∀ᶠ z in 𝓝 (center b),z 0≠0→den j z≠0) := by
  let F:Sum J J→Vec (d+1)→ℂ:=Sum.elim num den
  obtain ⟨k,u,good⟩:=meromorphic_orders v F (fun j=>by cases j with | inl j=>exact np j | inr j=>exact dp j) (fun j=>by cases j with | inl j=>exact nn j | inr j=>exact dn j)
  refine ⟨fun j=>k (.inl j)-k (.inr j),fun j z=>u (.inl j) z/u (.inr j) z,?_⟩
  apply good.mono;intro b hb j
  have d:=hb (.inr j)
  refine ⟨(hb (.inl j)).div d,?_⟩
  filter_upwards [d.2.2,d.1.continuousAt.eventually_ne d.2.1] with z dz nu z0
  rw [show den j z = _ from dz z0];exact mul_ne_zero (zpow_ne_zero _ z0) nu

end EAC.ResultI.StrictCone.Freeze15
end
