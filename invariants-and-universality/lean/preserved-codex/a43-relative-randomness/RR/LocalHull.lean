import FixedPointTheorems.brouwer
import RR.Correspondence
open Set Filter Topology
open scoped Classical
namespace RR.Laws
noncomputable section
variable {Y : Type} [AddCommGroup Y] [Module ℝ Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
  [ContinuousSMul ℝ Y] {C : Set Y}

def simplex (J : Type) [Fintype J] : Set (J → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem simplex_convex (J : Type) [Fintype J] : Convex ℝ (simplex J) := by
  intro x a y b u v hu hv w
  constructor
  · intro i
    exact add_nonneg (mul_nonneg hu (a.1 i)) (mul_nonneg hv (b.1 i))
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    a.2,b.2,mul_one,w]

theorem simplex_compact (J : Type) [Fintype J] : IsCompact (simplex J) := by
  have h : IsClosed (simplex J) := by
    unfold simplex
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  apply (isCompact_Icc (a:=(0:J → ℝ)) (b:=1)).of_isClosed_subset h
  intro x u
  exact ⟨u.1,fun i => (Finset.single_le_sum (f:=x) (fun j _ => u.1 j)
    (Finset.mem_univ i)).trans u.2.le⟩

/-- An approximate Brouwer point for an arbitrary, possibly discontinuous
selection. Every convex constraint valid in its ε-neighborhood holds there. -/
theorem finite_local (c : Convex ℝ C) (a : IsCompact C) (b : C.Nonempty)
    (F : C → C) {ε : ℝ} (p : 0 < ε) :
    ∃ x : C, ∀ Q : Set Y, Convex ℝ Q → (∀ y : C, dist y x < ε → (F y).val ∈ Q) → x.val ∈ Q := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp a
  obtain ⟨s,_,fin,u⟩ := (isCompact_univ (X:=C)).finite_cover_balls p
  let : Fintype s := fin.fintype
  let w (x : C) (i : s) := max (ε - dist x i.val) 0
  have r (x : C) (i : s) : 0 ≤ w x i := le_max_right _ _
  have t (x : C) : 0 < ∑ i : s, w x i := by
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (u (mem_univ x))
    exact Finset.sum_pos' (fun i _ => r x i) ⟨⟨i,hi⟩,Finset.mem_univ _,
      lt_max_of_lt_left (sub_pos.mpr (Metric.mem_ball.mp h))⟩
  let W (x : C) (i : s) := w x i / ∑ j : s, w x j
  have d (x : C) : W x ∈ simplex s := by
    refine ⟨fun i => div_nonneg (r x i) (t x).le,?_⟩
    unfold W
    rw [← Finset.sum_div,div_self (t x).ne']
  have wc (i : s) : Continuous (fun x => w x i) :=
    (continuous_const.sub (continuous_id.dist continuous_const)).max continuous_const
  have hW : Continuous W := continuous_pi fun i =>
    (wc i).div (continuous_finsetSum _ fun j _ => wc j) fun x => (t x).ne'
  let A (z : simplex s) := ∑ i : s, z.val i • (F i.val).val
  have A_in (z : simplex s) : A z ∈ C :=
    c.sum_mem (fun i _ => z.property.1 i) z.property.2 fun i _ => (F i.val).property
  have hA : Continuous A := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
  let B : C → simplex s := fun x => ⟨W x,d x⟩
  let G : ContinuousMap (simplex s) (simplex s) :=
    ⟨fun z => B ⟨A z,A_in z⟩,(hW.subtype_mk d).comp (hA.subtype_mk A_in)⟩
  obtain ⟨x₀,h₀⟩ := b
  obtain ⟨z,h⟩ := brouwer_fixed_point (simplex s) (simplex_convex _)
    (simplex_compact _) ⟨_,d ⟨x₀,h₀⟩⟩ G
  let x : C := ⟨A z,A_in z⟩
  have e : W x = z.val := congrArg Subtype.val h
  refine ⟨x,fun Q q v => ?_⟩
  change ∑ i : s, z.val i • (F i.val).val ∈ Q
  have su : ∑ i ∈ Finset.univ.filter (fun i : s => z.val i ≠ 0), z.val i = 1 := by
    rw [Finset.sum_filter_ne_zero]
    exact z.property.2
  rw [← Finset.sum_filter_of_ne (p:=fun i : s => z.val i ≠ 0)
    (fun i _ h => fun eq => h (by rw [eq,zero_smul]))]
  apply q.sum_mem (fun i _ => z.property.1 i) su
  intro i hi
  apply v
  by_contra! l
  apply (Finset.mem_filter.mp hi).2
  rw [← e]
  unfold W w
  rw [max_eq_right (sub_nonpos.mpr (by rwa [dist_comm])),zero_div]

theorem local_hull (c : Convex ℝ C) (a : IsCompact C) (b : C.Nonempty)
    (F : C → C) :
    ∃ x : C, ∀ Q : Set Y, Convex ℝ Q → IsClosed Q →
      (∀ᶠ y in 𝓝 x, (F y).val ∈ Q) → x.val ∈ Q := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp a
  choose x g using fun n : ℕ => finite_local c a b F (show 0 < 1/((n:ℝ)+1) by positivity)
  obtain ⟨z,φ,m,t⟩ := CompactSpace.tendsto_subseq x
  refine ⟨z,fun Q q k u => k.mem_of_tendsto (continuous_subtype_val.continuousAt.tendsto.comp t) ?_⟩
  obtain ⟨ε,p,w⟩ := Metric.eventually_nhds_iff.mp u
  have h := half_pos p
  have f : Tendsto (fun n => 1/((φ n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp m.tendsto_atTop
  filter_upwards [Metric.tendsto_nhds.mp t (ε/2) h,f.eventually (gt_mem_nhds h)] with n i j
  apply g (φ n) Q q
  intro y l
  apply w
  change dist (x (φ n)) z < ε/2 at i
  linarith [dist_triangle y (x (φ n)) z]
end
end RR.Laws
