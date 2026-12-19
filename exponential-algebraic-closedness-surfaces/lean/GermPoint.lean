module
public import Lifted7
@[expose] public section
noncomputable section
open Set Topology Filter
namespace EAC.ResultI.Count.HP

/-- The last return to a chosen interior value produces a nonconstant
right germ. Only continuity is used here. -/
theorem last_return {f : ℝ → ℂ} (hc : ContinuousOn f (Icc (0:ℝ) 1))
    {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (he : f b ≠ f 0) :
    ∃ a ∈ Ioo (0:ℝ) 1, ∀ c : ℂ, ¬ (∀ᶠ t in 𝓝[>] a, f t = c) := by
  have hb' : 0 < b := lt_of_le_of_ne hb.1 (fun h => he (congrArg f h.symm))
  have hs : Ioo 0 b ⊆ Icc (0:ℝ) 1 := fun _ ht => ⟨ht.1.le,ht.2.le.trans hb.2⟩
  have ht := (hc 0 (left_mem_Icc.mpr zero_le_one)).tendsto
  have ht' : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    ht.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hb') hs)))
  have hn : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≠ f b :=
    ht'.eventually (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds he.symm)
  obtain ⟨d,hd,hnd⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hb')).and hn).exists
  have hsub : Icc d b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hd.1.le hb.2
  let S := {a | a ∈ Icc d b ∧ f a = f d}
  have hclosed : IsClosed S :=
    isClosed_Icc.isClosed_eq (hc.mono hsub) continuousOn_const
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed (fun _ h => h.1)
  obtain ⟨a,⟨ha,hfa⟩,hmax⟩ := hcomp.exists_isGreatest
    ⟨d,left_mem_Icc.mpr hd.2.le,rfl⟩
  have hab : a < b := lt_of_le_of_ne ha.2 (fun h => hnd (hfa.symm.trans (congrArg f h)))
  have hi : a ∈ Ioo (0:ℝ) 1 := ⟨hd.1.trans_le ha.1,hab.trans_le hb.2⟩
  refine ⟨a,hi,fun c h => ?_⟩
  have htend : Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
    ((hc.continuousAt (Icc_mem_nhds hi.1 hi.2)).tendsto).mono_left nhdsWithin_le_nhds
  have eq : f a = c := tendsto_nhds_unique htend (tendsto_const_nhds.congr' (h.mono (fun _ hh => hh.symm)))
  obtain ⟨x,hx,heq⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hab)).and h).exists
  exact hx.1.not_ge (hmax (show x ∈ S from
    ⟨⟨ha.1.trans hx.1.le,hx.2⟩,heq.trans (eq.symm.trans hfa)⟩))

variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K]
  {q : (Point n → ℂ) →ₐ[ℂ] K} {F : fiberRing q}
  {E : Set (Point n)} {D : Display (q := q) F} {P : Pattern (ExpIndex n)}

/-- All differential or transcendence statements are left out. -/
def WitnessArc (D : Display (q := q) F) (P : Pattern (ExpIndex n)) (E : Set (Point n)) :=
  ∃ (r : ℝ → Space n) (u : ℝ → Output ↥F.support) (p : ℝ → Point n),
    ArcOn (D.incidence E P) r u ∧
    ContinuousOn p (Icc (0:ℝ) 1) ∧
    intervalGraph true (pairVars n) (fun t => (r t,p t)) ∧
    (∀ t ∈ Icc (0:ℝ) 1, D.star E P (p t) ∧
      (∀ j, (p t).1 j = Complex.log ((p t).2 j) + (r t j:ℂ)*turn) ∧
      ratios F.support P (p t).2 = u t) ∧
    ∃ i j : ↥F.support, pair P i.val j.val ∧ ∃ a ∈ Ioo (0:ℝ) 1,
      ∀ c : ℂ, ¬ (∀ᶠ t in 𝓝[>] a, mon (p t).2 i.val / mon (p t).2 j.val = c)

theorem select_pair (h : Lifted D P E) : HasArc (D.incidence E P) ∧ WitnessArc D P E := by
  classical
  obtain ⟨r,u,p,hpath,hc,hg,hl⟩ := h
  refine ⟨⟨r,u,hpath⟩,r,u,p,hpath,hc,hg,hl,?_⟩
  obtain ⟨b,hb,he⟩ := hpath.2.2.2.2.2
  change ¬ ((u b : ↥F.support → ↥F.support → ℂ) = u 0) at he
  simp only [funext_iff] at he
  push Not at he
  obtain ⟨i,j,hd⟩ := he
  have hu := continuousOn_pi.mp (continuousOn_pi.mp hpath.2.1.snd i) j
  obtain ⟨a,ha,hn⟩ := last_return hu hb hd
  have eq (t) (ht : t ∈ Icc (0:ℝ) 1) : ratios F.support P (p t).2 i j = u t i j :=
    congrFun (congrFun (hl t ht).2.2 i) j
  have hp : pair P i.val j.val := by
    by_contra hnot
    apply hd
    rw [← eq b hb,← eq 0 (left_mem_Icc.mpr zero_le_one)]
    simp only [ratios,ite_eq_right hnot]
  refine ⟨i,j,hp,a,ha,fun c h => hn c ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ha.2,h] with t ht he
  rw [← eq t ⟨(ha.1.trans ht.1).le,ht.2.le⟩]
  simpa only [ratios,ite_eq_left hp] using he

end EAC.ResultI.Count.HP
end
