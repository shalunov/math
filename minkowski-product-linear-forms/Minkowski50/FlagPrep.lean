module

public import FixedPointTheorems.brouwer
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic

@[expose] public section

open Real Filter Topology Finset Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Flags
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*}

open scoped Classical
set_option linter.unusedSectionVars false

def Tight (s : Set E) (p : E) : Prop := ∃ C : ℝ, ∀ x ∈ s, -C ≤ ⟪x,p⟫

def Positive (S : Finset E) : Prop := ∃ w : E, ∀ p ∈ S, (1:ℝ) ≤ ⟪w,p⟫

structure Blocker (ι : Type*) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) where
  cut : ι → Set E
  opened : ∀ i, IsOpen (cut i)
  pool : Finset E
  near : ∀ T : ℝ, ∃ s : Finset ι, ∀ i ∉ s, ∃ p ∈ pool, ∀ x ∈ cut i, T ≤ ⟪x,p⟫
  rank : ∀ s : Finset ι, (∃ x, ∀ i ∈ s, x ∈ cut i) → ∀ S : Finset E, S.card < s.card →
      ∃ p, p ∉ Submodule.span ℝ (S : Set E) ∧ Tight {y|∀ i ∈ s, y ∈ cut i} p
  width : ∀ s : Finset ι, (∃ x, ∀ i ∈ s, x ∈ cut i) → s.card ≤ d

lemma positive_extend {S : Finset E} {p : E} (h : Positive S)
    (hp : p ∉ Submodule.span ℝ (S : Set E)) : Positive (insert p S) := by
  let K := Submodule.span ℝ (S : Set E)
  let v := K.starProjection p
  let z := p-v
  have hv : v ∈ K := by simpa only [v,Submodule.starProjection_apply] using
    (K.orthogonalProjectionOnto p).property
  have hz : ∀ u ∈ K, ⟪z,u⟫ = 0 := (K.mem_orthogonal' z).mp
    (Submodule.sub_starProjection_mem_orthogonal p)
  have hzp : ⟪z,p⟫ ≠ 0 := by
    have hzz : 0 < ⟪z,z⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr (fun e => hp (e.symm ▸ hv)))
    exact ne_of_gt (by simpa only [show ⟪z,z⟫ = ⟪z,p⟫ from
      (inner_sub_right z p v).trans (by rw [hz v hv,sub_zero])] using hzz)
  obtain ⟨w,hw⟩ := h
  refine ⟨w+((1-⟪w,p⟫)/⟪z,p⟫) • z, fun u hu => ?_⟩
  rw [inner_add_left, real_inner_smul_left]
  rcases Finset.mem_insert.mp hu with rfl | hu
  · rw [div_mul_cancel₀ _ hzp]; linarith
  · rw [hz u (Submodule.subset_span hu),mul_zero,add_zero]; exact hw u hu

lemma tight_avoid (A : Set E) (F : Finset (Finset E))
    (h : ∀ S ∈ F, ∃ p, p ∉ Submodule.span ℝ (S : Set E) ∧ Tight A p) :
    ∃ p, Tight A p ∧ ∀ S ∈ F, p ∉ Submodule.span ℝ (S : Set E) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0,⟨0, by simp⟩,by simp⟩
  | @insert S F _ ih =>
    obtain ⟨p,hp,hf⟩ := ih (fun U hU => h U (Finset.mem_insert_of_mem hU))
    by_cases hs : p ∈ Submodule.span ℝ (S : Set E)
    · obtain ⟨q,hq,hA⟩ := h S (Finset.mem_insert_self _ _)
      have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ U ∈ F, p+t • q ∉ Submodule.span ℝ (U : Set E) := by
        refine (Filter.eventually_all_finset F).mpr (fun U hU => ?_)
        have hc : Continuous (fun t : ℝ => p+t • q) := by fun_prop
        exact (hc.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).eventually
          ((Submodule.closed_of_finiteDimensional (Submodule.span ℝ (U : Set E))).isOpen_compl.mem_nhds
            (show (p+(0:ℝ) • q) ∉ Submodule.span ℝ (U : Set E) by simpa using hf U hU))
      obtain ⟨t,ht,ht'⟩ := (he.and self_mem_nhdsWithin).exists
      have ht0 : 0 < t := ht'
      refine ⟨p+t • q, ?_, fun U hU => ?_⟩
      · obtain ⟨C,hC⟩ := hp
        obtain ⟨D,hD⟩ := hA
        refine ⟨C+t*D, fun x hx => ?_⟩
        rw [inner_add_right,real_inner_smul_right]
        linarith only [hC x hx,mul_le_mul_of_nonneg_left (hD x hx) ht0.le]
      · rcases Finset.mem_insert.mp hU with rfl | hu
        · intro hsub
          let L := Submodule.span ℝ (U : Set E)
          have hmul : t • q ∈ L := by simpa using L.sub_mem hsub hs
          exact hq (by simpa [smul_smul,ht0.ne'] using L.smul_mem t⁻¹ hmul)
        · exact ht U hu
    · exact ⟨p,hp,fun U hU => (Finset.mem_insert.mp hU).elim (fun e => e.symm ▸ hs) (hf U)⟩

end Inhomogeneous.Flags
end
