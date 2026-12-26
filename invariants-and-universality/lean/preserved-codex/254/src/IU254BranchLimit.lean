import IU254RankDescent

open Set Filter
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

/-- Read the successive digits of a nested chain of witness words. -/
theorem nested_words_initial (p : ℕ → Word) (h0 : p 0 = emptyWord)
    (hs : ∀ n, ∃ i, p (n+1) = child (p n) i) :
    ∃ w : Witness, ∀ n, p n = initialWord w n := by
  choose w hw using hs
  refine ⟨w,?_⟩
  intro n
  induction n with
  | zero =>
    rw [h0]
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [hw n,ih]
    have he : Extends w (initialWord w n) := fun _ => rfl
    have hc := extends_child he
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact funext fun i => (hc i).symm

variable {Z : Type*} [TopologicalSpace Z]

theorem B0_initial_anti (W : Set (Z × Witness)) (w : Witness) :
    Antitone (fun n => B0 W (initialWord w n)) := by
  intro k n hkn
  apply closure_mono
  rintro z ⟨v,hv,hz⟩
  exact ⟨v,fun i => hv ⟨i.val,i.isLt.trans_le hkn⟩,hz⟩

/-- The rank-zero witnesses eventually satisfy every earlier closed
condition. The nested words determine an actual witness at the limit. -/
theorem witness_of_nested_stage_zero {W : Set (Z × Witness)} (hW : IsClosed W)
    {p : ℕ → Word} (h0 : p 0 = emptyWord) (hs : ∀ n, ∃ i, p (n+1) = child (p n) i)
    {z : ℕ → Z} {q : Z} (hz : Tendsto z atTop (𝓝 q))
    (hm : ∀ n, z n ∈ stage W 0 (p n)) :
    ∃ w : Witness, (∀ n, p n = initialWord w n) ∧ (q,w) ∈ W := by
  obtain ⟨w,hw⟩ := nested_words_initial p h0 hs
  refine ⟨w,hw,witness_of_branch_limits hW hz ?_⟩
  intro k
  filter_upwards [eventually_ge_atTop k] with n hn
  apply B0_initial_anti W w hn
  change z n ∈ B0 W (initialWord w n)
  rw [← hw n,← stage_zero]
  exact hm n

theorem projection_of_nested_stage_zero {W : Set (Z × Witness)} (hW : IsClosed W)
    {p : ℕ → Word} (h0 : p 0 = emptyWord) (hs : ∀ n, ∃ i, p (n+1) = child (p n) i)
    {z : ℕ → Z} {q : Z} (hz : Tendsto z atTop (𝓝 q))
    (hm : ∀ n, z n ∈ stage W 0 (p n)) : q ∈ projectionAt W emptyWord := by
  obtain ⟨w,_,hw⟩ := witness_of_nested_stage_zero hW h0 hs hz hm
  exact ⟨w,fun i => Fin.elim0 i,hw⟩

/-- For a family of branches, the common limiting target belongs to all
the sections of the original relation. The witnesses may vary by branch. -/
theorem common_target_of_branch_limits {B X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {W : Set ((X × Y) × Witness)} (hW : IsClosed W)
    {R : Set (X × Y)} (hR : projectionAt W emptyWord = R)
    (r : B → X) (y : Y)
    (h : ∀ x : B, ∃ (p : ℕ → Word) (z : ℕ → X × Y), p 0 = emptyWord ∧
      (∀ n, ∃ i, p (n+1) = child (p n) i) ∧ Tendsto z atTop (𝓝 (r x,y)) ∧
      ∀ n, z n ∈ stage W 0 (p n)) :
    y ∈ ⋂ x : B, {v : Y | (r x,v) ∈ R} := by
  apply mem_iInter.2
  intro x
  obtain ⟨p,z,h0,hs,hz,hm⟩ := h x
  rw [← hR]
  exact projection_of_nested_stage_zero hW h0 hs hz hm

#print axioms nested_words_initial
#print axioms B0_initial_anti
#print axioms witness_of_nested_stage_zero
#print axioms projection_of_nested_stage_zero
#print axioms common_target_of_branch_limits

end InvariantsUniversality.LeastSupports.IdealField
