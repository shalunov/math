import IU254BranchLimit
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy

open Set Filter
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

/-- One target limit works for every branch. Near the limiting reference
choose a generic parameter at a sufficiently late stage. Its rank-zero
pair lies in every earlier closed prefix condition on that branch. -/
theorem common_limit {X D Y : Type} [TopologicalSpace X] [TopologicalSpace D] [BaireSpace D]
    [MetricSpace Y] [CompleteSpace Y] {W : Set ((X × Y) × Witness)} (hW : IsClosed W)
    {R : Set (X × Y)} (hR : projectionAt W emptyWord = R)
    (r : X → X) (v : ℕ → X → D → X) (d : D) (p : ℕ → X → Word)
    (A : ℕ → Set D) (U : ℕ → Set Y)
    (hA : ∀ n, IsOpen (A n)) (hd : ∀ n, d ∈ A n) (hc : ∀ n x, Continuous (v n x))
    (hlim : ∀ x, Tendsto (fun n => v n x d) atTop (𝓝 (r x)))
    (h0 : ∀ x, p 0 x = emptyWord)
    (hs : ∀ n x, ∃ i, p (n+1) x = child (p n x) i) (hU : ∀ n, U (n+1) ⊆ U n)
    (hsmall : ∀ n, ∀ y ∈ U (n+1), ∀ z ∈ U (n+1), dist y z < 1 / ((n:ℝ)+1))
    (hgen : ∀ n, ∀ᶠ b in residual D, b ∈ A n →
      ∃ y ∈ U n, ∀ x, (v n x b,y) ∈ stage W 0 (p n x)) : ∃ y, ∀ x, (r x,y) ∈ R := by
  have hne (n : ℕ) : (U n).Nonempty := by
    obtain ⟨b,hb,hg⟩ := (dense_of_mem_residual (hgen n)).inter_open_nonempty _ (hA n) ⟨d,hd n⟩
    obtain ⟨y,hy,_⟩ := hg hb
    exact ⟨y,hy⟩
  choose u hu using hne
  have hmono : Antitone U := antitone_nat_of_succ_le hU
  have hC : CauchySeq u := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N+1,fun m hm n hn =>
      (hsmall N _ (hmono hm (hu m)) _ (hmono hn (hu n))).trans hN⟩
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hC
  have hnear (V : Set Y) (oV : IsOpen V) (hyV : y ∈ V) :
      ∀ᶠ n in atTop, U n ⊆ V := by
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 (oV.mem_nhds hyV)
    obtain ⟨N,hN⟩ := exists_nat_one_div_lt (half_pos hε)
    filter_upwards [eventually_ge_atTop (N+1),
      hy.eventually_mem (Metric.ball_mem_nhds y (half_pos hε))] with n hn hun
    intro z hz
    have hzu := (hsmall N _ (hmono hn hz) _ (hmono hn (hu n))).trans hN
    exact hball (Metric.mem_ball.2 ((dist_triangle z (u n) y).trans_lt
      ((add_lt_add hzu (Metric.mem_ball.1 hun)).trans_eq (add_halves ε))))
  refine ⟨y,fun x => ?_⟩
  obtain ⟨w,hw⟩ := nested_words_initial (fun n => p n x) (h0 x) (fun n => hs n x)
  rw [← hR]
  refine ⟨w,fun i => Fin.elim0 i,witness_of_all_closures hW ?_⟩
  intro k
  apply (show IsClosed (B0 W (initialWord w k)) from isClosed_closure).closure_subset
  apply mem_closure_iff.2
  intro O oO hO
  obtain ⟨G,V,oG,hxG,oV,hyV,hsub⟩ := mem_nhds_prod_iff'.1 (oO.mem_nhds hO)
  obtain ⟨n,hn,hG,hV⟩ := ((eventually_ge_atTop k).and
    (((hlim x).eventually_mem (oG.mem_nhds hxG)).and (hnear V oV hyV))).exists
  obtain ⟨b,⟨hb,hbG⟩,hg⟩ := (dense_of_mem_residual (hgen n)).inter_open_nonempty _
    ((hA n).inter (oG.preimage (hc n x))) ⟨d,hd n,hG⟩
  obtain ⟨z,hz,hm⟩ := hg hb
  refine ⟨(v n x b,z),hsub ⟨hbG,hV hz⟩,B0_initial_anti W w hn ?_⟩
  change (v n x b,z) ∈ B0 W (initialWord w n)
  rw [← hw n,← stage_zero]
  exact hm x

#print axioms common_limit

end InvariantsUniversality.LeastSupports.IdealField
