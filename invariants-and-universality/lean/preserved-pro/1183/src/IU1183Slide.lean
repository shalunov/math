module
public import IU1183CommonStrip
public import IU1183Stretch
public import IU1183NestedGeneral
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000
namespace Vertical
open Squeeze

variable {Y : Type u} [MetricSpace Y] {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type w} [MetricSpace X]

/-- A single vertical homeomorphism for the full projection. Over each
neighborhood the image either satisfies the prescribed relation or lies
in the preassigned low region. The latter can be chosen before r. -/
theorem slide {r : Y × MetricCone E → X} {K : Set X} (hr : RimOver r K)
    (R : Set ((Y × MetricCone E) × (Y × MetricCone E))) (hR : ∀ z, R ∈ 𝓝 (z,z))
    (a : Y → ℝ) (ca : Continuous a) (pa : ∀ y, 0 < a y) (la : ∀ y, a y ≤ 1) :
    let A := Y × MetricCone E
    ∃ L : A ≃ₜ A, (∀ p, (L p).1 = p.1) ∧
      ∀ x : X, ∃ U ∈ 𝓝 x, ∀ p q : A, r p ∈ U → r q ∈ U →
        (L p,L q) ∈ R ∨ ((L p).2.val.1 ≤ a p.1 ∧ (L q).2.val.1 ≤ a q.1) := by
  let A := Y × MetricCone E
  obtain ⟨f,cf,ff,low,build⟩ := stretch (E := E) a ca pa la
  obtain ⟨d,cd,pd,s⟩ := strips R hR f cf
  let Good (V : Set A) := ∃ N : ℕ, (∀ p ∈ V, 1 ≤ (N:ℝ)*d (cap p)) ∧
    ∀ k : ℕ, ∀ p ∈ V, ∀ q ∈ V, ∀ t w, Band (d (cap p)) k t →
      Band (d (cap q)) k w → (f (p,t),f (q,w)) ∈ R
  let W := {x : X | ∃ U ∈ 𝓝 x, ∃ V : Set A, r ⁻¹' U ⊆ V ∧ Good V}
  have kw : K ⊆ interior W := by
    intro x hx
    obtain ⟨z,hz,e⟩ := hr.2.2.2 x hx
    obtain ⟨V,N,hV,hN,cl⟩ := s z hz
    obtain ⟨U,hU,sub⟩ := e V hV
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (interior_mem_nhds.mpr hU)
      (fun _ hy => ⟨U,mem_interior_iff_mem_nhds.mp hy,V,sub,N,hN,cl⟩))
  obtain ⟨O,ho,ko,ow⟩ := normal_exists_closure_subset hr.1 isOpen_interior kw
  obtain ⟨P,u,p0,op,kp,nest,cu,bu,lo,off,oneAt,mo⟩ :=
    nested_general r hr.2.1 K hr.1 hr.2.2.1 hr.basis O ho ko
  obtain ⟨b,cb,hi,bm,be⟩ := cone_blend d cd pd u cu bu lo
    (fun n p hp => oneAt n p (kp _ (hr.2.2.1 _ hp))) mo
  obtain ⟨L,hl⟩ := build b cb hi bm
  refine ⟨L,fun p => by rw [hl,ff],fun x => ?_⟩
  by_cases hx : x ∈ closure O
  · obtain ⟨U,hu,V,sub,N,hN,cl⟩ := (show x ∈ W from interior_subset (ow hx))
    obtain ⟨k,B,hB,e⟩ := common_strip r P op nest u bu off oneAt d pd b be x N
    refine ⟨U ∩ B,inter_mem hu hB,fun p q hp hq => Or.inl ?_⟩
    rw [hl,hl]
    exact cl k p (sub hp.1) q (sub hq.1) _ _
      (e p hp.2 (hN p (sub hp.1))) (e q hq.2 (hN q (sub hq.1)))
  · have dec : Antitone P := antitone_nat_of_succ_le
      (fun n => subset_closure.trans (nest n))
    have small (p : A) (hp : r p ∉ closure O) : (L p).2.val.1 ≤ a p.1 := by
      have he (n : ℕ) : u n p = 0 := off n p (fun e => hp
        (subset_closure (show r p ∈ O from p0 ▸ dec (Nat.zero_le n) e)))
      rw [hl]
      apply low
      rw [be,show (fun n => u n p) = fun _ => 0 from funext he,blend_const (pd _)]
    exact ⟨(closure O)ᶜ,isClosed_closure.isOpen_compl.mem_nhds hx,
      fun p q hp hq => Or.inr ⟨small p hp,small q hq⟩⟩

#print axioms slide
end Vertical
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

