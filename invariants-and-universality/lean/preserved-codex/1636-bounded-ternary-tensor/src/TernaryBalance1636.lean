import TernaryChartUnique1636

/-! The finite support test sums all the signed occurrences of a label
in the coefficient field, including negative target coefficients. -/
noncomputable section
namespace IU.Model1636.Hosts.Ternary.Chart
open Steps IU1632 IU1633 RealCount IU1645 TG
open scoped Classical
variable {A U I M : Type} [CompleteBooleanAlgebra A] {p q : A}
  {r : V → RealName A} (hr : Bijection r)

open Binary.Chart (Page Args Trace pairEq cat BP borel_coincide)
abbrev ZeroClass {I : Type} [Fintype I] (κ : I → NZ) := {f : I → Bool // (∑ j, if f j then (κ j).val else 0) = 0}
def van [Fintype I] (κ : I → NZ) (x : Page A I) : A :=
  ⨅ i, ⨆ f : ZeroClass κ, ⨅ j, lit (pairEq (x i) (x j)) (f.val j)

theorem borel_van [Fintype I] (κ : I → NZ) {x : Args A U → Page A I} (hx : BP x) :
    Borel (fun t => van κ (x t)) := by
  unfold van
  refine Borel.inter _ fun i => Borel.union _ fun f => Borel.inter _ fun j => ?_
  have h : Borel (fun t => pairEq (x t i) (x t j)) :=
    Borel.inter _ fun d => borel_coincide (hx i d) (hx j d)
  unfold lit
  split
  · exact h
  exact h.neg

variable {x : Page A I} {a : I → J}

include hr in
theorem van_exact [Fintype I] (κ : I → NZ) (ha : Trace r p x a) (hn : ⊥ < p) :
    p ≤ van κ x ↔ vec κ a = 0 := by
  constructor
  · intro h
    by_contra ne
    obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr ne
    obtain ⟨i,rfl⟩ := vec_mem hj
    obtain ⟨b,hb,bp,f,hf⟩ := pick hn (le_iInf_iff.mp h i)
    apply (Finsupp.mem_support_iff.mp hj)
    rw [vec_at]
    refine Eq.trans ?_ f.property
    refine Finset.sum_congr rfl fun k _ => ?_
    have g : b ≤ lit (pairEq (x i) (x k)) (f.val k) := le_iInf_iff.mp hf k
    by_cases eq : a k = a i
    · have e := bp.trans (ha.same eq.symm)
      cases d : f.val k
      · rw [d] at g
        exact (hb.not_ge (disjoint_iff_inf_le.mp (le_compl_iff_disjoint_right.mp g)
          |>.trans' (le_inf le_rfl e))).elim
      simp [eq]
    have e := bp.trans (ha.ne hr (Ne.symm eq))
    cases d : f.val k
    · simp [eq]
    rw [d] at g
    exact (hb.not_ge (disjoint_iff_inf_le.mp (le_compl_iff_disjoint_right.mp e)
      |>.trans' (le_inf le_rfl g))).elim
  · intro h
    refine le_iInf fun i => ?_
    let f : ZeroClass κ := ⟨fun j => decide (a j = a i),by
      simp only [decide_eq_true_eq,← vec_at,h,Finsupp.zero_apply]⟩
    refine le_iSup_of_le f (le_iInf fun j => ?_)
    by_cases e : a j = a i
    · simpa [f,e,lit] using ha.same e.symm
    simpa [f,e,lit] using ha.ne hr (Ne.symm e)

theorem vec_cat [Fintype I] [Fintype M] (κ : I → NZ) (σ : M → NZ) (a : I → J) (b : M → J) :
    vec (cat κ σ) (cat a b) = vec κ a + vec σ b := by
  rw [vec,Fintype.sum_sum_type]; rfl

end IU.Model1636.Hosts.Ternary.Chart
