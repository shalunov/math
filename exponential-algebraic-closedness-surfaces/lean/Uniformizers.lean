module
public import Reciprocal
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

namespace Branch
open Polynomial

open scoped OnePoint
namespace System
variable {P : Eqn} (S : System P)

abbrev Space := Σ a : Sphere, (S.A a).Index
def degree (p : S.Space) := (S.A p.1).e p.2
def branch (p : S.Space) := (S.A p.1).g p.2
def t (p : S.Space) := p.1.elim (0:ℂ) id
def w (p : S.Space) := S.branch p 0
def X (p : S.Space) (z : ℂ) := base p.1 (z ^ S.degree p)
def Y (p : S.Space) (z : ℂ) := S.branch p z / scale P p.1 (z ^ S.degree p)
def good (p : S.Space) := {z : ℂ | z ^ S.degree p ∈ disk (S.r p.1)}

theorem chart (p : S.Space) : Chart (eqn P p.1) (S.r p.1) (S.degree p) (S.branch p) :=
  (S.A p.1).charts p.2
theorem posD (p : S.Space) : 0 < S.degree p := (S.chart p).pos
theorem atCenter (p : S.Space) : inside (S.degree p) (S.r p.1) ∈ 𝓝 (0:ℂ) :=
  around (S.posD p) (S.pos p.1)
theorem near (p : S.Space) : S.good p ∈ 𝓝[≠] 0 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (S.atCenter p)] with z hz ht
  exact ⟨ht,pow_ne_zero _ hz⟩

theorem isOpen_good (p : S.Space) : IsOpen (S.good p) :=
  (isOpen_ball.inter isOpen_compl_singleton).preimage (continuous_id.pow _)

theorem present (a : Sphere) (b : ℂ) (h : val (eqn P a) 0 b = 0) :
    ∃ i, (S.A a).g i 0 = b :=
  (S.A a).special (eqn_monic S.hm a) (S.pos a) h

theorem finite_root {c b : ℂ} (h : val P c b = 0) :
    ∃ i, (S.A c).g i 0 = b := S.present _ _ (by rw [shifted_val,zero_add]; exact h)

theorem ordinary (p : S.Space) (h : p.1 = (S.t p : Sphere)) :
    val P (S.t p) (S.w p) = 0 := by
  have hr := (S.chart p).root _ (mem_of_mem_nhds (S.atCenter p))
  rw [zero_pow (S.posD p).ne',h,shifted_val,zero_add] at hr
  exact hr

theorem identify {c : ℂ} (hr : Regular P c) {p q : S.Space}
    (hp : p.1 = (c : Sphere)) (hq : q.1 = (c : Sphere)) (he : S.w p = S.w q) : p = q := by
  obtain ⟨a,i⟩ := p
  obtain ⟨b,j⟩ := q
  dsimp at hp hq
  subst a b
  exact congrArg (Sigma.mk (c:Sphere)) (S.distinct hr he)

theorem eqXY (p : S.Space) {z : ℂ} (h : z ∈ S.good p) :
    val P (S.X p z) (S.Y p z) = 0 := by
  rw [X,← root_chart S.hm _ h.2,Y,mul_div_cancel₀ _ (scale_nz P p.1 h.2)]
  exact (S.chart p).root z h.1

def U (p : S.Space) (z : ℂ) : S.Space := by
  classical
  exact if h : z ∈ S.good p then
    ⟨S.X p z,(S.finite_root (S.eqXY p h)).choose⟩ else p

theorem center (p : S.Space) : S.U p 0 = p := by
  have h : (0:ℂ) ∉ S.good p := fun hz => hz.2 (zero_pow (S.posD p).ne')
  simp [U,h]

theorem values (p : S.Space) {z : ℂ} (h : z ∈ S.good p) :
    (S.U p z).1 = (S.X p z : Sphere) ∧ S.t (S.U p z) = S.X p z ∧ S.w (S.U p z) = S.Y p z := by
  rw [U,dite_eq_left h]
  exact ⟨rfl,rfl,(S.finite_root (S.eqXY p h)).choose_spec⟩

theorem regular_at (p : S.Space) {z : ℂ} (h : z ∈ S.good p) :
    Regular P (S.X p z) := S.reg p.1 _ h

theorem inject (p : S.Space) : InjOn (fun z => (S.X p z,S.Y p z)) (S.good p) := by
  intro x hx y hy he
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
  have hxy : x ^ S.degree p = y ^ S.degree p := base_inj p.1 e₁
  rw [Y,Y,hxy] at e₂
  exact (S.chart p).simple hx.1 hy.1 (Prod.ext hxy ((div_left_inj' (scale_nz P p.1 hy.2)).mp e₂))

theorem cover (a : Sphere) {z : ℂ} (hz : z ∈ disk (S.r a)) {q : S.Space}
    (hq : q.1 = (base a z : Sphere)) :
    ∃ (i : (S.A a).Index) (u : ℂ), u ^ (S.A a).e i = z ∧ S.U ⟨a,i⟩ u = q := by
  have ht : S.t q = base a z := by rw [t,hq]; rfl
  have hw : val P (base a z) (S.w q) = 0 := by
    have h := S.ordinary q (by rw [ht,hq])
    rwa [ht] at h
  obtain ⟨i,u,hu,he⟩ := (S.A a).cover _ hz _ ((root_chart S.hm a hz.2 _).mpr hw)
  have hg : u ∈ S.good ⟨a,i⟩ := by unfold good; change u ^ (S.A a).e i ∈ disk (S.r a); rwa [hu]
  have hv := S.values _ hg
  have hX : S.X ⟨a,i⟩ u = base a z := congrArg (base a) hu
  refine ⟨i,u,hu,S.identify (S.reg _ _ hz) (hv.1.trans (congrArg OnePoint.some hX)) hq ?_⟩
  rw [hv.2.2]
  change (S.A a).g i u / scale P a (u ^ (S.A a).e i) = _
  rw [hu,he,mul_div_cancel_left₀ _ (scale_nz _ _ hz.2)]

end System

end Branch
end EAC.ResultI
end
