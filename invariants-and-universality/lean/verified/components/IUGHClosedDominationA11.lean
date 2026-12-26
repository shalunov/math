import GH.Profile
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Compactness.Compact

/-! Closed-section eventual domination and restriction of the profile coloring (§A.1.1). -/

open Set MeasureTheory

namespace IUGHClosedDomination

variable {X : Type} [MeasurableSpace X]

def sectionB (F : Set (GH.Par × GH.Par))
    (a : X → GH.Par) (s : GH.Par) : Set X :=
  {v | ¬ ∃ w, (s,w) ∈ F ∧
    ∃ k : ℕ, ∀ n ≥ k, w n ≤ a v n}

/-- Only the first `k` coordinates of `t` are prescribed. The second parameter
of the projected pair supplies all remaining upper bounds. -/
private def prefixTest (F : Set (GH.Par × GH.Par)) (k : ℕ) (t : GH.Par) :
    Set (GH.Par × GH.Par) :=
  {p | ∃ w, (p.1, w) ∈ F ∧ w ∈ PiNat.cylinder t k ∧ ∀ n ≥ k, w n ≤ p.2 n}

private theorem closed_prefixTest {F : Set (GH.Par × GH.Par)} (hF : IsClosed F)
    (k : ℕ) (t : GH.Par) : IsClosed (prefixTest F k t) := by
  apply isSeqClosed_iff_isClosed.mp
  intro p q hp hlim
  change ∀ i, ∃ w, ((p i).1, w) ∈ F ∧ w ∈ PiNat.cylinder t k ∧
    ∀ n ≥ k, w n ≤ (p i).2 n at hp
  choose w hw hpre htail using hp
  -- Each coordinate of the converging bounds has a bounded range over all i.
  have hbd (n : ℕ) : ∃ m : ℕ, ∀ i, (p i).2 n ≤ m := by
    obtain ⟨m, hm⟩ := (tendsto_pi_nhds.mp hlim.snd_nhds n).bddAbove_range
    exact ⟨m, fun i => hm (mem_range_self i)⟩
  choose M hM using hbd
  let K (n : ℕ) : Set ℕ := if n < k then {t n} else Iic (M n)
  have hc : IsCompact (univ.pi K) := by
    apply isCompact_univ_pi
    intro n
    unfold K
    split
    · exact isCompact_singleton
    · exact (finite_Iic _).isCompact
  have hmem (i : ℕ) : w i ∈ univ.pi K := by
    intro n _
    unfold K
    split
    · next hn => exact hpre i n hn
    · next hn => exact (htail i n (le_of_not_gt hn)).trans (hM n i)
  obtain ⟨u, hu, φ, hφ, hsub⟩ := hc.tendsto_subseq hmem
  have hpair := hlim.comp hφ.tendsto_atTop
  refine ⟨u, hF.mem_of_tendsto (hpair.fst_nhds.prodMk_nhds hsub)
    (Filter.Eventually.of_forall fun i => hw (φ i)), ?_, ?_⟩
  · intro n hn
    have hn' := hu n (mem_univ n)
    simpa only [K, ite_eq_left hn, mem_singleton_iff] using hn'
  · intro n hn
    exact le_of_tendsto_of_tendsto' (tendsto_pi_nhds.mp hsub n)
      (tendsto_pi_nhds.mp hpair.snd_nhds n) (fun i => htail (φ i) n hn)

/-- The witness test is a countable union of closed projections. -/
private theorem measurable_witness {F : Set (GH.Par × GH.Par)} (hF : IsClosed F) :
    MeasurableSet {p : GH.Par × GH.Par | ∃ w, (p.1, w) ∈ F ∧
      ∃ k : ℕ, ∀ n ≥ k, w n ≤ p.2 n} := by
  let pad (k : ℕ) (s : Fin k → ℕ) : GH.Par :=
    fun n => if hn : n < k then s ⟨n, hn⟩ else 0
  refine (MeasurableSet.iUnion fun k : ℕ => MeasurableSet.iUnion fun s : Fin k → ℕ =>
    (closed_prefixTest hF k (pad k s)).measurableSet).congr ?_
  ext p
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨k, s, w, hw, _, ht⟩
    exact ⟨w, hw, k, ht⟩
  · rintro ⟨w, hw, k, ht⟩
    refine ⟨k, fun i => w i, w, hw, ?_, ht⟩
    intro n hn
    simp only [pad, dite_eq_left hn]

theorem closed_domination [StandardBorelSpace X]
    (F : Set (GH.Par × GH.Par)) (hF : IsClosed F)
    (a : X → GH.Par) (ha : Measurable a) :
    GH.Joint (sectionB F a) ∧
    (∀ s, (¬ ∃ w, (s,w) ∈ F) →
      sectionB F a s = univ) ∧
    ∀ s w, (s,w) ∈ F →
      sectionB F a s ⊆ GH.D a w := by
  refine ⟨?_, ?_, ?_⟩
  · exact (measurable_witness hF).compl.preimage
      (measurable_fst.prodMk (ha.comp measurable_snd))
  · intro s hs
    exact eq_univ_of_forall fun _ ⟨w, hw, _⟩ => hs ⟨w, hw⟩
  · intro s w hw v hv
    -- If no strict reverse inequality occurs after k, w is a forbidden witness.
    apply Set.infinite_of_forall_exists_gt
    intro k
    by_contra h
    apply hv
    refine ⟨w, hw, k + 1, fun n hn => ?_⟩
    exact le_of_not_gt fun hlt => h ⟨n, hlt.le, hn⟩

theorem positive_induced_partitions [StandardBorelSpace X]
    (G : SimpleGraph X) [G.LocallyFinite]
    (K : GH.Exhaust G) (h : GH.Borels G K) :
    ∃ a : X → GH.Par, Measurable a ∧
      ∀ r : ℕ, 1 ≤ r →
      ∃ c : GH.Par × X → Bool × Bool,
        Measurable c ∧
        ∀ (w : GH.Par) (B : Set X),
          B ⊆ GH.D a w →
          ∀ b (v : B),
            {u | GH.F (G.induce B) r
              {z : B | c (w,z.val) = b} v u}.Finite := by
  obtain ⟨a, ha, _, hr⟩ := GH.profile G K h
  refine ⟨a, ha, fun r hir => ?_⟩
  obtain ⟨c, hc, hfin⟩ := hr r hir
  refine ⟨c, hc, ?_⟩
  intro w B hB b v
  -- The inclusion preserves the length of a shortest walk in the induced graph.
  have liftNear {x y : B} (d : GH.Near (G.induce B) r x y) :
      GH.Near G r x.val y.val := by
    obtain ⟨p, hp⟩ := (GH.near_reach d).exists_walk_length_eq_edist
    refine (p.map (SimpleGraph.Embedding.induce B).toHom).edist_le.trans ?_
    rw [SimpleGraph.Walk.length_map]
    exact hp.trans_le d
  refine ((hfin w b v.val).preimage_embedding (.subtype (· ∈ B))).subset ?_
  intro u hu
  change GH.F (G.induce B) r {z : B | c (w,z.val) = b} v u at hu
  change GH.F G r {z | z ∈ GH.D a w ∧ c (w,z) = b} v.val u.val
  induction hu with
  | start hv => exact .start ⟨hB v.property, hv⟩
  | @step x y _ d hy ih => exact ih.step (liftNear d) ⟨hB y.property, hy⟩

end IUGHClosedDomination
