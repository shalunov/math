module
public import IntervalCap14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.ManyCapture14
open Geo Capture14 SurfaceCount SurfaceSigns
variable {I : Type} {p : ℕ} {b : Bool}
/-- The horizontal derivative has locally bounded supremum across the ENTIRE
transverse cube at every eligible time, except uniformly finitely many.
The value/vertical bounds need exist only on that individual time
neighborhood, and may depend on the real parameters. -/
theorem cap_local [Fintype I] (un : Scalar b) {f : (I→ℝ)→Space (p+1)→ℝ}
    (hf : SliceGraph b f) :
    Away (fun x t=>unit t →
      (∃ A M : ℕ, ∀ᶠ s in 𝓝 t, ∀v,cube v→ |f x (Local.put s v)|≤A ∧
        DifferentiableAt ℝ (f x) (Local.put s v) ∧ ∀j:Fin p, |delta j.succ (f x) (Local.put s v)|≤M) →
      ∃ B : ℕ,∀ᶠ s in 𝓝 t,∀v,cube v→|xder (f x) s v|≤B) := by
  obtain ⟨K,H⟩ := (cuts un (P:=fun x t=>BddAbove (values (f x) t)) (cap_test hf)).both (locally_capped un hf)
  refine ⟨K,fun x=>?_⟩
  obtain ⟨S,hS,out⟩ := H x
  refine ⟨S,hS,fun t ht _ hu=>?_⟩
  obtain ⟨A,M,localH⟩ := hu
  obtain ⟨split,hcap⟩ := out t ht
  apply hcap
  rcases split with good|bad
  · exact interior_subset (s:={s|BddAbove (values (f x) s)}) good
  have Hn := mem_interior_iff_mem_nhds.mp bad
  obtain ⟨a,c,ht,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (localH.and Hn)
  obtain ⟨s,hs,hb⟩ := exists_cap_interval un hf x (ht.1.trans ht.2) A M (fun s hs=>(sub hs).1)
  exact ((sub hs).2 hb).elim
end EAC.ResultI.Count.HP.Uniform.ManyCapture14

namespace EAC.ResultI.Count.HP.Geo.Transfer14
/-- Neighborhood form needed by the row induction. -/
theorem horizontal_local {p r B : ℕ} {T D : ℝ→Data p} {t : ℝ}
    (hv : ∀ᶠ s in 𝓝 t,Coherent (r+2) (T s))
    (hx : ∀ᶠ s in 𝓝 t, ∀a,(∀i,a i≤r+2) → ∀z,cube z →
      HasDerivAt (fun u=>T u a z) (D s a z) s)
    (bound : ∀ᶠ s in 𝓝 t, TableBound (r+2) B (D s)) :
    ∀ᶠ s in 𝓝 t, StrongCoherent r (D s) ∧ TableBound r B (D s) := by
  obtain ⟨a,c,ht,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hv.and (hx.and bound))
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact horizontal_transfer hs (fun s h=>(sub h).1) (fun s h=>(sub h).2.1) (fun s h=>(sub h).2.2)
end EAC.ResultI.Count.HP.Geo.Transfer14
