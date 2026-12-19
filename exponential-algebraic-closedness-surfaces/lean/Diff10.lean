module
public import Slope10
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace EAC.ResultI.Count.HP.Path
open Local
variable {f : ℝ → ℝ}

/-- On each such set the function is monotone. No o-minimal
differentiability theorem or analytic lift is used. -/
def rising (f : ℝ → ℝ) (q : ℝ) :=
  {x | x < q ∧ ∀ y : ℝ, x < y → y < q → ¬f y < f x}

theorem RR.rising_bad (u : Unary) (hf : RR f) (q : ℝ) :
    {x ∈ rising f q | ¬DifferentiableAt ℝ f x}.Finite := by
  have h : Simple (fun x => x ∈ rising f q ∧ ¬DifferentiableAt ℝ f x) := by
    intro α U t ht
    refine ((lt ht (lit q)).conj ?_).conj (hf.diff ht).neg
    apply allR (fun a y => t a < y → y < q → ¬f y < f (t a))
    have y := read_tuple U 1 0
    exact impl (lt (wc ht 1) y) (impl (lt y (lit q)) (hf.less y (wc ht 1)).neg)
  apply Simple.finite u h
  have hm : MonotoneOn f (rising f q) := by
    intro x hx y hy he
    rcases he.eq_or_lt with rfl|hlt
    · exact le_rfl
    exact le_of_not_gt (hx.2 y hlt hy.1)
  by_contra hn
  apply (isOpen_interior.measure_pos volume (nonempty_iff_ne_empty.mpr hn)).ne'
  apply measure_mono_null _ (ae_iff.mp hm.ae_differentiableWithinAt_of_mem)
  intro x hx hd
  have hb := interior_subset hx
  exact hb.2 ((hd hb.1).differentiableAt
    (mem_of_superset (mem_interior_iff_mem_nhds.mp hx) (fun _ h => h.1)))

theorem RR.covers (u : Unary) (hf : RR f) (x : ℝ) :
    ∃ q : ℚ, x ∈ rising f q ∨ x ∈ rising (-f) q := by
  have hp : Simple (fun t => f t < f x) := by
    intro α U t ht
    exact hf.less ht (lit x)
  rcases Simple.decideRight (P := fun t => f t < f x) u hp x with h|h
  · obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < b from hb)
    refine ⟨q,.inr ⟨hq,fun y hxy hy => ?_⟩⟩
    exact (neg_lt_neg (show f y < f x from hs ⟨hxy,hy.trans hq'⟩)).not_gt
  obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < b from hb)
  exact ⟨q,.inl ⟨hq,fun _ hxy hy => hs ⟨hxy,hy.trans hq'⟩⟩⟩

theorem RR.eventual (u : Unary) (hf : RR f) (a : ℝ) :
    ∀ᶠ t in 𝓝[>] a, DifferentiableAt ℝ f t := by
  have hn : RR (-f) := by
    simp only [RR,Pi.neg_apply,Complex.ofReal_neg]; exact Read.neg hf
  have hc : {t | ¬DifferentiableAt ℝ f t}.Countable := by
    apply (countable_iUnion fun q : ℚ => ((hf.rising_bad u q).union (hn.rising_bad u q)).countable).mono
    intro t ht
    obtain ⟨q,hq⟩ := hf.covers u t
    refine mem_iUnion.mpr ⟨q,?_⟩
    rcases hq with h|h
    · exact .inl ⟨h,ht⟩
    exact .inr ⟨h,fun hd => ht (by simpa using hd.neg)⟩
  rcases Simple.decideRight u hf.diff a with h|h
  · exact h
  obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact False.elim ((isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (show a < b from hb))).ne'
    ((hc.mono hs).measure_zero _))
end EAC.ResultI.Count.HP.Path
end
