import TensorBorel1636

/-! The sum of a finite list (with repetitions) vanishes exactly when
each equality class occurs with even multiplicity. This is a finite
Boolean combination of Borel equality tests. -/
noncomputable section
namespace IU.Model1636.Hosts.Binary.Chart
open Steps IU1632 IU1633 RealCount IU1645 TG
open scoped Classical
variable {A U I M : Type} [CompleteBooleanAlgebra A] {p q : A}
  {r : V → RealName A} (hr : Bijection r)

def pairEq (x y : Fin 2 → RealName A) := ⨅ d, coincide (x d) (y d)
abbrev EvenClass (I : Type) [Fintype I] := {f : I → Bool // (∑ j, if f j then (1:K) else 0) = 0}
def van [Fintype I] (x : Page A I) : A :=
  ⨅ i, ⨆ f : EvenClass I, ⨅ j, lit (pairEq (x i) (x j)) (f.val j)

theorem borel_van [Fintype I] {x : Args A U → Page A I} (hx : BP x) :
    Borel (fun t => van (x t)) := by
  unfold van
  refine Borel.inter _ fun i => Borel.union _ fun f => Borel.inter _ fun j => ?_
  have h : Borel (fun t => pairEq (x t i) (x t j)) :=
    Borel.inter _ fun d => borel_coincide (hx i d) (hx j d)
  unfold lit
  split
  · exact h
  exact h.neg

variable {x : Page A I} {a : I → J}

theorem Trace.same (ha : Trace r p x a) {i j : I} (h : a i = a j) :
    p ≤ pairEq (x i) (x j) := by
  refine le_iInf fun d => below.mpr ?_
  have e := ha i d
  rw [h] at e
  exact fun n => (e n).trans (ha j d n).symm

include hr in
theorem Trace.ne (ha : Trace r p x a) {i j : I} (h : a i ≠ a j) :
    p ≤ (pairEq (x i) (x j))ᶜ := by
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  by_contra he
  let b := p ⊓ pairEq (x i) (x j)
  have hh (d : Fin 2) : Agree b (row r (a i) d) (row r (a j) d) := by
    have e := below.mp (show b ≤ coincide (x i d) (x j d) from inf_le_right.trans (iInf_le _ d))
    exact fun n => ((ha.down (show b ≤ p from inf_le_left) i d n).symm.trans (e n)).trans
      (ha.down (show b ≤ p from inf_le_left) j d n)
  have sep {v w : V} (e : Agree b (r v) (r w)) : v = w := by
    by_contra ne
    exact he (hr.1 v w ne b e).le
  exact h (Prod.ext (sep (hh 0)) (sep (hh 1)))

include hr in
theorem van_exact [Fintype I] (ha : Trace r p x a) (hn : ⊥ < p) :
    p ≤ van x ↔ vec a = 0 := by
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
    let f : EvenClass I := ⟨fun j => decide (a j = a i),by
      simp only [decide_eq_true_eq,← vec_at,h,Finsupp.zero_apply]⟩
    refine le_iSup_of_le f (le_iInf fun j => ?_)
    by_cases e : a j = a i
    · simpa [f,e,lit] using ha.same e.symm
    simpa [f,e,lit] using ha.ne hr (Ne.symm e)

def cat {D : Type} (a : I → D) (b : M → D) : I ⊕ M → D := Sum.elim a b

theorem BP.cat {x : Args A U → Page A I} {y : Args A U → Page A M}
    (hx : BP x) (hy : BP y) : BP fun t => Chart.cat (x t) (y t) := by
  rintro (i|j)
  · exact hx i
  exact hy j

theorem Trace.cat {y : Page A M} {b : M → J} (hx : Trace r p x a) (hy : Trace r p y b) :
    Trace r p (Chart.cat x y) (Chart.cat a b) := by
  rintro (i|j)
  · exact hx i
  exact hy j

theorem vec_cat [Fintype I] [Fintype M] (a : I → J) (b : M → J) :
    vec (cat a b) = vec a + vec b := by
  rw [vec,Fintype.sum_sum_type]; rfl

end IU.Model1636.Hosts.Binary.Chart
