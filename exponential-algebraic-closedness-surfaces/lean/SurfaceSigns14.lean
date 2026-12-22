module
public import SurfaceGraphGate14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.SurfaceSigns
open Polynomial Path.RealSigns SurfaceCount
variable {I : Type} {n : ℕ}
abbrev Coef (I : Type) (n : ℕ) := MvPolynomial (I ⊕ Fin n) ℝ
abbrev Equation (I : Type) (n : ℕ) := Polynomial (Coef I n)
def sp (q : Equation I n) (x : I → ℝ) (z : Space n) : ℝ[X] :=
  q.map (MvPolynomial.eval (Sum.elim x z))
def val (q : Equation I n) (p : (I → ℝ) × Space (n+1)) :=
  (sp q p.1 (Fin.tail p.2)).eval (p.2 0)
def ringParams (I : Type) (n : ℕ) : Params ((I → ℝ) × Space (n+1)) where
  test f := ∃ q : Equation I n, ∀ a, val q a = f a
  const c := ⟨C (MvPolynomial.C c),fun a => by simp [val,sp]⟩
  add := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun a => by simp [val,sp,← hp a,← hq a]⟩
  mul := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p*q,fun a => by simp [val,sp,← hp a,← hq a]⟩

theorem sign_inputs : Inputs (joint (parameters I) (vars (n+1))) (ringParams I n) id := by
  rintro _ (⟨_,⟨i,rfl⟩,rfl⟩|⟨_,⟨j,rfl⟩,rfl⟩)
  · refine ⟨⟨C (MvPolynomial.X (Sum.inl i)),fun z => ?_⟩,(ringParams I n).const 0⟩
    simp [val,sp]
  refine ⟨?_,(ringParams I n).const 0⟩
  cases j using Fin.cases with
  | zero => exact ⟨X,fun z => by simp [val,sp]⟩
  | succ j => exact ⟨C (MvPolynomial.X (Sum.inr j)),fun z => by simp [val,sp];rfl⟩

theorem sign_list {P : ((I → ℝ) × Space (n+1)) → Prop} (h : Semi (ringParams I n) P) :
    ∃ s : Finset (Equation I n), ∀ a d, (∀ q ∈ s, 0 < val q a ↔ 0 < val q d) →
      (P a ↔ P d) := by
  classical
  induction h with
  | @pos f hf =>
    obtain ⟨q,hq⟩ := hf
    exact ⟨{q},fun a d h => by simpa only [hq] using h q (Finset.mem_singleton_self q)⟩
  | neg _ ih =>
    obtain ⟨s,h⟩ := ih
    exact ⟨s,fun a d e => not_congr (h a d e)⟩
  | conj _ _ ih jh =>
    obtain ⟨s,h⟩ := ih
    obtain ⟨t,j⟩ := jh
    exact ⟨s ∪ t,fun a d e => and_congr (h a d fun _ hm => e _ (Finset.mem_union_left _ hm))
      (j a d fun _ hm => e _ (Finset.mem_union_right _ hm))⟩

/-- If a truth value isolates one height, some polynomial sign in the fixed format must
vanish there without vanishing identically on the entire vertical line. -/
theorem graph_roots {g : (I → ℝ) → Space n → ℝ} (hg : SliceGraph false g) :
    ∃ s : Finset (Equation I n), ∀ x z, z ∈ clippedGraph g x →
      ∃ q ∈ s, sp q x (Fin.tail z) ≠ 0 ∧ (sp q x (Fin.tail z)).eval (z 0) = 0 := by
  classical
  have hf := clipped_format hg
  obtain ⟨s,he⟩ := sign_list (eliminate (projection tarski_query) hf _ id sign_inputs)
  refine ⟨s,fun x z hz => ?_⟩
  by_contra hn
  have H : ∀ᶠ t in 𝓝 (z 0), ∀ q ∈ s,
      0 < (sp q x (Fin.tail z)).eval t ↔ 0 < (sp q x (Fin.tail z)).eval (z 0) := by
    apply (eventually_all_finset s).mpr
    intro q hq
    let p := sp q x (Fin.tail z)
    by_cases h0 : p = 0
    · exact Eventually.of_forall fun t => by change 0 < p.eval t ↔ 0 < p.eval _; simp [h0]
    have hne : p.eval (z 0) ≠ 0 := fun h => hn ⟨q,hq,h0,h⟩
    rcases hne.lt_or_gt with h|h
    · filter_upwards [p.continuous.continuousAt.eventually (gt_mem_nhds h)] with t ht
      exact iff_of_false (not_lt_of_ge ht.le) (not_lt_of_ge h.le)
    filter_upwards [p.continuous.continuousAt.eventually (lt_mem_nhds h)] with t ht
    exact iff_of_true ht h
  have hi : z 0 ∈ interior ({z 0} : Set ℝ) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [H] with t ht
    let w := Local.put t (Fin.tail z)
    have isg : w ∈ clippedGraph g x := (he (x,w) (x,z) ht).mpr hz
    exact isg.2.symm.trans hz.2
  rw [interior_singleton] at hi
  exact hi

/-- Bounded fixed finite list of vertical derivatives covering the complete clipped graph.
In particular, every multiple root is assigned to a *simple* implicit equation. -/
def regular (q : Equation I n) (x : I → ℝ) : Set (Space (n+1)) :=
  {z | Geo.inBox z ∧ val q (x,z) = 0 ∧ val q.derivative (x,z) ≠ 0}

theorem simple_cover {g : (I → ℝ) → Space n → ℝ} (hg : SliceGraph false g) :
    ∃ s : Finset (Equation I n), ∀ x z, z ∈ clippedGraph g x → ∃ q ∈ s, z ∈ regular q x := by
  classical
  obtain ⟨s,h⟩ := graph_roots hg
  let derivs := fun q : Equation I n => (Finset.range (q.natDegree+1)).image
    (fun k => derivative^[k] q)
  refine ⟨s.biUnion derivs,fun x z hz => ?_⟩
  obtain ⟨q,hq,hp,hzero⟩ := h x z hz
  let p := sp q x (Fin.tail z)
  let m := p.rootMultiplicity (z 0)
  have hm : 0 < m := (rootMultiplicity_pos hp).mpr hzero
  let k := m-1
  have hkm : k+1 = m := by unfold k;omega
  have hk : k < q.natDegree+1 := by
    have h₁ : m ≤ p.natDegree := by
      unfold m
      rw [← count_roots p]
      exact (Multiset.count_le_card _ _).trans (card_roots' p)
    have h₂ : p.natDegree ≤ q.natDegree := natDegree_map_le
    omega
  let q' := derivative^[k] q
  refine ⟨q',Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩⟩,
    hz.1,?_,?_⟩
  · change ((derivative^[k] q).map _).eval _ = 0
    rw [← iterate_derivative_map]
    exact isRoot_iterate_derivative_of_lt_rootMultiplicity (p := p) (t := z 0) (by change k < m;omega)
  have h0 : (derivative^[m] p).eval (z 0) ≠ 0 := by
    rw [show m = p.rootMultiplicity (z 0) from rfl,eval_iterate_derivative_rootMultiplicity,nsmul_eq_mul]
    exact mul_ne_zero (by positivity) (eval_divByMonic_pow_rootMultiplicity_ne_zero _ hp)
  change ((derivative (derivative^[k] q)).map _).eval _ ≠ 0
  rw [← Function.iterate_succ_apply' derivative k q,← iterate_derivative_map,show k.succ = m from hkm]
  exact h0

end EAC.ResultI.Count.HP.Uniform.SurfaceSigns
end
