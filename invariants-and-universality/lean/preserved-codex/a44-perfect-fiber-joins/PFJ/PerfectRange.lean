import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.Perfect
import TauMeagre
import TauKU

/-!
# Incomparable perfect sets in Borel images

The image may merely be analytic. We first split uncountable images in a complete
parameter space. This construction adapts Felix Weilacher's Cantor-scheme proofs
in Mathlib (Apache 2.0). For the pairwise avoidance step we use the category
argument from the public Invariants and Universality development, with a
countable lower section in place of a countable equivalence class.
-/

open Set Function Filter Topology MeasureTheory
open scoped ENNReal

namespace PFJ

namespace PerfectRange
private abbrev Tape := ℕ → Bool

/-- Some coordinate separates two uncountable pieces. Otherwise all but
countably many outputs would agree with one fixed sequence. -/
private theorem bitSplit {E : Set Tape} (h : ¬ E.Countable) :
    ∃ n : ℕ, ∀ b : Bool, ¬ {x ∈ E | x n = b}.Countable := by
  by_contra! hn
  choose b hb using hn
  apply h
  apply ((countable_singleton (fun n => !(b n))).union (countable_iUnion hb)).mono
  intro x hx
  by_cases he : ∃ n, x n = b n
  · obtain ⟨n, hn⟩ := he
    exact Or.inr (mem_iUnion.mpr ⟨n, hx, hn⟩)
  · push Not at he
    left
    apply funext
    intro n
    specialize he n
    cases hx' : x n <;> cases hb' : b n <;> simp_all only [Bool.not_true, Bool.not_false]

section Parameter
variable {X : Type} [MetricSpace X] [SecondCountableTopology X] {g : X → Tape}

private theorem shrink {S : Set X} (hS : IsClosed S) (hu : ¬ (g '' S).Countable)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ D : Set X, IsClosed D ∧ ¬ (g '' D).Countable ∧ D ⊆ S ∧ Metric.ediam D ≤ ε := by
  have he : 0 < ε / 2 := by
    rw [ENNReal.div_pos_iff]
    exact ⟨ne_of_gt hε, by simp⟩
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.countable_cover_nhds
    (fun x : X => Metric.closedEBall_mem_nhds x he)
  have h : ∃ x ∈ t, ¬ (g '' (S ∩ Metric.closedEBall x (ε / 2))).Countable := by
    by_contra! hs
    apply hu
    apply (htc.biUnion hs).mono
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨x, hxt, hxa⟩ := mem_iUnion₂.mp (ht.symm ▸ mem_univ a :
      a ∈ ⋃ x ∈ t, Metric.closedEBall x (ε / 2))
    exact mem_iUnion₂.mpr ⟨x, hxt, a, ⟨ha, hxa⟩, rfl⟩
  obtain ⟨x, -, hx⟩ := h
  refine ⟨_, hS.inter Metric.isClosed_closedEBall, hx, inter_subset_left, ?_⟩
  apply (Metric.ediam_mono inter_subset_right).trans
  apply Metric.ediam_closedEBall_le.trans
  rw [mul_comm, ENNReal.div_mul_cancel] <;> simp

private theorem split {S : Set X} (hg : Continuous g) (hS : IsClosed S)
    (hu : ¬ (g '' S).Countable) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ D₀ D₁ : Set X,
      (IsClosed D₀ ∧ ¬ (g '' D₀).Countable ∧ D₀ ⊆ S ∧ Metric.ediam D₀ ≤ ε) ∧
      (IsClosed D₁ ∧ ¬ (g '' D₁).Countable ∧ D₁ ⊆ S ∧ Metric.ediam D₁ ≤ ε) ∧
      Disjoint (g '' D₀) (g '' D₁) := by
  obtain ⟨n, hn⟩ := bitSplit hu
  have half (b : Bool) : ∃ D : Set X, IsClosed D ∧ ¬ (g '' D).Countable ∧
      D ⊆ S ∩ {x | g x n = b} ∧ Metric.ediam D ≤ ε := by
    refine shrink (hS.inter (isClosed_eq ((continuous_apply n).comp hg) continuous_const)) ?_ hε
    intro hc
    apply hn b
    apply hc.mono
    rintro _ ⟨⟨x, hx, rfl⟩, he⟩
    exact ⟨x, ⟨hx, he⟩, rfl⟩
  obtain ⟨D₀, hcl₀, hu₀, hsub₀, hd₀⟩ := half false
  obtain ⟨D₁, hcl₁, hu₁, hsub₁, hd₁⟩ := half true
  refine ⟨D₀, D₁, ⟨hcl₀, hu₀, hsub₀.trans inter_subset_left, hd₀⟩,
    ⟨hcl₁, hu₁, hsub₁.trans inter_subset_left, hd₁⟩, disjoint_left.mpr ?_⟩
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have h0 : g x n = false := (hsub₀ hx).2
  have h1 : g y n = true := (hsub₁ hy).2
  rw [he, h0] at h1
  contradiction

open CantorScheme

private theorem cantorInRange [CompleteSpace X] (hg : Continuous g)
    (h : ¬ (range g).Countable) :
    ∃ j : Tape → Tape, range j ⊆ range g ∧ Continuous j ∧ Injective j := by
  obtain ⟨u, -, upos', hu⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  have upos := fun n => (upos' n).1
  let P := Subtype fun E : Set X => IsClosed E ∧ ¬ (g '' E).Countable
  choose C0 C1 h0 h1 hdisj using
    fun {S : Set X} (hc : IsClosed S) (hs : ¬ (g '' S).Countable)
      {ε : ℝ≥0∞} (he : 0 < ε) => split hg hc hs he
  let DP : List Bool → P := fun l => by
    induction l with
    | nil => exact ⟨univ, isClosed_univ, by rwa [image_univ]⟩
    | cons a l ih =>
      cases a
      · use C0 ih.property.1 ih.property.2 (upos (l.length + 1))
        exact ⟨(h0 _ _ _).1, (h0 _ _ _).2.1⟩
      use C1 ih.property.1 ih.property.2 (upos (l.length + 1))
      exact ⟨(h1 _ _ _).1, (h1 _ _ _).2.1⟩
  let D : List Bool → Set X := fun l => (DP l).val
  have hanti : ClosureAntitone D := by
    refine Antitone.closureAntitone ?_ fun l => (DP l).property.1
    intro l a
    cases a
    · exact (h0 _ _ _).2.2.1
    exact (h1 _ _ _).2.2.1
  have hdiam : VanishingDiam D := by
    intro x
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · simp
    rw [eventually_atTop]
    refine ⟨1, fun m (hm : 1 ≤ m) => ?_⟩
    rw [Nat.one_le_iff_ne_zero] at hm
    rcases Nat.exists_eq_succ_of_ne_zero hm with ⟨n, rfl⟩
    dsimp
    cases x n
    · convert (h0 _ _ _).2.2.2
      rw [PiNat.res_length]
    convert (h1 _ _ _).2.2.2
    rw [PiNat.res_length]
  have hsep : CantorScheme.Disjoint (fun l => g '' D l) := by
    rintro l (a | a) (b | b) hab <;> try contradiction
    · exact hdisj _ _ _
    exact (hdisj _ _ _).symm
  have hne (l : List Bool) : (D l).Nonempty := by
    by_contra h'
    apply (DP l).property.2
    change (g '' D l).Countable
    simp [not_nonempty_iff_eq_empty.mp h']
  have hdom : ∀ {x : Tape}, x ∈ (inducedMap D).1 := fun {x} => by
    rw [hanti.map_of_vanishingDiam hdiam hne]
    apply mem_univ
  let z : Tape → X := fun x => (inducedMap D).2 ⟨x, hdom⟩
  have cz : Continuous z := by
    apply hdiam.map_continuous.comp
    fun_prop
  refine ⟨g ∘ z, range_comp_subset_range _ _, hg.comp cz, ?_⟩
  intro x y hxy
  apply PiNat.res_injective
  ext n : 1
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [PiNat.res_succ, List.cons.injEq]
    refine ⟨?_, ih⟩
    by_contra hne
    refine (not_disjoint_iff.mpr ⟨g (z x), ?_, ?_⟩) (hsep (PiNat.res x n) hne)
    · rw [← PiNat.res_succ]
      exact ⟨_, map_mem ⟨x, hdom⟩ (n+1), rfl⟩
    · rw [ih, ← PiNat.res_succ]
      exact ⟨_, map_mem ⟨y, hdom⟩ (n+1), hxy.symm⟩

end Parameter

private theorem cantorInAnalytic {E : Set Tape} (ha : AnalyticSet E)
    (hu : ¬ E.Countable) :
    ∃ j : Tape → Tape, range j ⊆ E ∧ Continuous j ∧ Injective j := by
  obtain ⟨X, _, _, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp ha
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  exact cantorInRange hg hu

private theorem approach (a : Tape) : ∃ x : ℕ → Tape, Tendsto x atTop (𝓝 a) ∧ ∀ n, x n ≠ a := by
  let x (n : ℕ) : Tape := fun k => if k = n then !(a k) else a k
  refine ⟨x, tendsto_pi_nhds.mpr ?_, ?_⟩
  · intro k
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (k+1)).mono fun n hn => ?_)
    simp [x, show k ≠ n by omega]
  · intro n h
    have H := congrFun h n
    cases he : a n <;> simp [x, he] at H

private theorem countableMeagre {A : Set Tape} (hA : A.Countable) : IsMeagre A := by
  have single (a : Tape) : IsMeagre ({a} : Set Tape) := by
    obtain ⟨x, hx, hne⟩ := approach a
    apply IsNowhereDense.isMeagre
    change interior (closure ({a} : Set Tape)) = ∅
    rw [isClosed_singleton.closure_eq]
    apply interior_eq_empty_iff_dense_compl.mpr
    intro y
    by_cases h : y = a
    · subst y
      exact mem_closure_of_tendsto hx (Eventually.of_forall hne)
    · exact subset_closure h
  have H := isMeagre_biUnion hA (fun x (_ : x ∈ A) => single x)
  have he : (⋃ x ∈ A, ({x} : Set Tape)) = A := by ext z; simp
  rwa [he] at H

private theorem perfectImage {p : Tape → Tape} (hp : Continuous p) (hi : Injective p) :
    Perfect (range p) := by
  refine ⟨(isCompact_range hp).isClosed, preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨a, rfl⟩ U hU
  obtain ⟨x, hx, hne⟩ := approach a
  obtain ⟨n, hn⟩ := ((hp.continuousAt.tendsto.comp hx).eventually hU).exists
  exact ⟨p (x n), ⟨hn, mem_range_self _⟩, fun h => hne n (hi h)⟩

/-- Miller's fusion tests the open set indexed by each differing input bit.
Repeat input bit i at all positions (i,k), so every test fires for every
pair of distinct inputs. -/
private theorem avoid {S : Set (Tape × Tape)} (hm : IsMeagre S) :
    ∃ q : Tape → Tape, Continuous q ∧ ∀ x y, x ≠ y → (q x, q y) ∉ S := by
  obtain ⟨T, sub, hT, dT⟩ := mem_residual.mp hm
  obtain ⟨U, hU, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hT
  let D (n : ℕ) := U (Nat.unpair n).2
  have ho (n : ℕ) : IsOpen (D n) := hU _
  have hd (n : ℕ) : Dense (D n) := dT.mono (iInter_subset U _)
  obtain ⟨ψ, cψ, hit, -⟩ := TauCeti.exists_continuous_odometerRel_hom_orientedHJ
    (J := univ) (fun r => ⟨r, mem_univ _, List.prefix_rfl, List.prefix_rfl⟩) ho hd
  let r (x : Tape) (n : ℕ) := x (Nat.unpair n).1
  refine ⟨ψ ∘ r, cψ.comp (continuous_pi fun n => continuous_apply (Nat.unpair n).1), ?_⟩
  intro x y hne
  refine sub (a := (ψ (r x), ψ (r y))) (mem_iInter.mpr fun k => ?_)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have h : r x (Nat.pair i k) ≠ r y (Nat.pair i k) := by
    simpa only [r, Nat.unpair_pair] using hi
  simpa only [D, Nat.unpair_pair] using hit (Nat.pair i k) (r x) (r y) h

end PerfectRange

open PerfectRange

/-- A Borel relation with countable lower sections admits a nonempty
perfect antichain in every uncountable Borel image. Both orderings of
distinct points are excluded. -/
theorem perfectRange (R : (ℕ → Bool) → (ℕ → Bool) → Prop)
    (hR : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | R p.1 p.2})
    (hr : ∀ x, R x x) (hcount : ∀ x, {y | R y x}.Countable)
    (f : (ℕ → Bool) → (ℕ → Bool)) (hf : Measurable f)
    (A : Set (ℕ → Bool)) (hA : MeasurableSet A) (hu : ¬ (f '' A).Countable) :
    ∃ P ⊆ f '' A, P.Nonempty ∧ Perfect P ∧ ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ¬ R x y := by
  obtain ⟨j, hjA, cj, ij⟩ := cantorInAnalytic (hA.analyticSet_image hf) hu
  let S := {p : Tape × Tape | R (j p.1) (j p.2)}
  have hS : MeasurableSet S := (cj.prodMap cj).measurable hR
  have hm : IsMeagre S :=
    hS.baireMeasurableSet.isMeagre_of_forall_isMeagre_curry_right
      (fun y => countableMeagre ((hcount (j y)).preimage ij))
  obtain ⟨q, cq, hq⟩ := avoid hm
  have hi : Injective (j ∘ q) := by
    intro x y he
    by_contra hne
    have h : R ((j ∘ q) x) ((j ∘ q) y) := he ▸ hr ((j ∘ q) x)
    exact hq x y hne h
  refine ⟨range (j ∘ q), (range_comp_subset_range _ _).trans hjA, range_nonempty _,
    perfectImage (cj.comp cq) hi, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  exact hq x y (fun h => hxy (congrArg _ h))

end PFJ
