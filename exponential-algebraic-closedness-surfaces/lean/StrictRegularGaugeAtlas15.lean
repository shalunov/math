module
public import StrictDenseChartTori15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module MeasureTheory
namespace EAC.ResultI.StrictCone.Atlas15
variable {M:Type} [TopologicalSpace M] {n d k:ℕ}

abbrev RawChart (M:Type) [TopologicalSpace M] (d:ℕ) := OpenPartialHomeomorph M (Vec d)
def cambio (ea eb:RawChart M d) : OpenPartialHomeomorph (Vec d) (Vec d) := ea.symm.trans eb
@[simp] theorem cambio_at (ea eb:RawChart M d) (z:Vec d) : cambio ea eb z=eb (ea.symm z) := rfl

/-- A meromorphic chart identity only away from the coordinate axes in both
charts. Its gauge is a family of true holomorphic units at EACH overlap
point, including boundary intersections. This is independent of P. -/
def WeakCharts (e:M→RawChart M d) (C:M→Rows n d) (u:M→Fin n→Vec d→ℂ) (A:Rows n k) :=
  ∀(a b:M) (x:Vec d),x∈(cambio (e a) (e b)).source→ ∃h:Fin k→Vec d→ℂ,
    (∀j,AnalyticAt ℂ (h j) x ∧ h j x≠0) ∧ ∀ᶠ z in 𝓝 x,Torus z→Torus (cambio (e a) (e b) z)→
      ∀i,chartMonomial (C a) (u a) i z=gauge A h (fun l=>chartMonomial (C b) (u b) l ∘ cambio (e a) (e b)) i z

structure LocalLogCharts (e:M→RawChart M d) (C:M→Rows n d) (u:M→Fin n→Vec d→ℂ) (A:Rows n k) : Prop where
  analyticU : ∀a x,x∈(e a).target→∀i, AnalyticAt ℂ (u a i) x ∧ u a i x≠0
  analyticChange : ∀a b x,x∈(cambio (e a) (e b)).source→AnalyticAt ℂ (cambio (e a) (e b)) x
  weak : WeakCharts e C u A

/-- Ordinary analytic compatibility on any regular open follows from the
meromorphic coordinate identities. It need not avoid artificial coordinate
axes, nor assume its overlap has full measure. -/
theorem regular_of_weak [CompactSpace M] (e:M→Chart M d) (C:M→Rows n (d+1)) (u:M→Fin n→E d→ℂ)
    (A:Rows n k) (B:LocalLogCharts e C u A) (R:Set M) (op:IsOpen R)
    (off:∀a x,x∈(e a).target→Torus x→(e a).symm x∈R)
    (live:∀a x,x∈(e a).target→(e a).symm x∈R→Live (C a) x)
    (P:Matrix (Fin (d+1)) (Fin n) ℂ) (kill:P*castOrders A=0) :
    RegularCharts e R P (fun a=>chartMonomial (C a) (u a)) := by
  constructor
  · exact op
  · intro a;filter_upwards [ae_torus (d+1)] with x xt hx;exact off a x hx xt
  · intro a b x hx; exact (B.analyticChange a b x ⟨hx.1,hx.2.1⟩).differentiableAt
  · intro b a x hx
    let φ:=cambio (e a) (e b)
    have source : x∈φ.source := ⟨hx.1,hx.2.1⟩
    obtain ⟨h,ah,w⟩:=B.weak a b x source
    have good (y:E d) (hy:y∈common (e a) (e b) R) :
        (∀i,AnalyticAt ℂ (chartMonomial (C a) (u a) i) y ∧ chartMonomial (C a) (u a) i y≠0) ∧
        (∀i,AnalyticAt ℂ (chartMonomial (C b) (u b) i) (φ y) ∧ chartMonomial (C b) (u b) i (φ y)≠0) := by
      have yt:(φ y)∈(e b).target := (e b).map_source hy.2.1
      have yR:(e b).symm (φ y)∈R := by simpa [φ,(e b).left_inv hy.2.1] using hy.2.2
      exact ⟨fun i=>monomial_live _ _ y (live a y hy.1 hy.2.2) i (B.analyticU a y hy.1 i).1 (B.analyticU a y hy.1 i).2,
        fun i=>monomial_live _ _ _ (live b _ yt yR) i (B.analyticU b _ yt i).1 (B.analyticU b _ yt i).2⟩
    refine ⟨fun i=>⟨((good x hx).2 i).1.differentiableAt,((good x hx).2 i).2⟩,
      k,A,h,kill,fun j=>⟨(ah j).1.differentiableAt,(ah j).2⟩,?_⟩
    intro i
    have ha : ∀ᶠ y in 𝓝 x,∀j,AnalyticAt ℂ (h j) y ∧ h j y≠0 := eventually_all.mpr fun j=>
      (ah j).1.eventually_analyticAt.and ((ah j).1.continuousAt.eventually_ne (ah j).2)
    filter_upwards [(common_open (e a) (e b) op).mem_nhds hx,w.eventually_nhds,ha] with y hy we gh
    have sy:y∈φ.source:=⟨hy.1,hy.2.1⟩
    apply extend_common_tori φ y sy _ _ ((good y hy).1 i).1.continuousAt
    · apply (((good y hy).2 i).1.continuousAt.comp (B.analyticChange a b y sy).continuousAt).mul
      exact (analytic_monMap_at A i (fun j=>h j y) (fun j=>(gh j).2)).continuousAt.comp
        (continuousAt_pi.mpr (fun j=>(gh j).1.continuousAt))
    · filter_upwards [we] with z hz tz tφ;exact hz tz tφ i

end EAC.ResultI.StrictCone.Atlas15
end
