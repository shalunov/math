import PrintedAvilesUnitCubeBanachLattice
import Mathlib.MeasureTheory.Measure.Support

/-!
# Dales–Plebanek, §11.9.8, lines 36–39

Use the cited binary compact-set construction on the support of a
diffuse Radon probability. The compact graph records a point and its
branch in the successive disjoint closures.
-/

open MeasureTheory Set Filter Function Topology
open InvariantsAndUniversality.MeasureGeometry
open scoped Topology

namespace DP45

variable {H : Type} [TopologicalSpace H]

/-- No point of the closed support is isolated. -/
theorem perfect_support_of_radon [MeasurableSpace H] (μ : Measure H)
    [IsProbabilityMeasure μ] [μ.Regular] [NullSingletonClass μ] :
    Perfect μ.support ∧ μ.support.Nonempty := by
  have hn : μ μ.supportᶜ = 0 := μ.measure_compl_support_of_regular
  refine ⟨⟨μ.isClosed_support, preperfect_iff_nhds.mpr ?_⟩, ?_⟩
  · intro x hx U hU
    by_contra he
    have hsub : U ⊆ μ.supportᶜ ∪ {x} := by
      intro y hy
      by_cases hs : y ∈ μ.support
      · exact Or.inr (by_contra fun h => he ⟨y, ⟨hy, hs⟩, h⟩)
      · exact Or.inl hs
    exact ((Measure.mem_support_iff_forall x).mp hx U hU).ne'
      (measure_mono_null hsub (measure_union_null hn (measure_singleton x)))
  · by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, compl_empty, measure_univ] at hn
    exact one_ne_zero hn

variable [CompactSpace H] [T2Space H]

/-- The compact graph of branch readout on the intersection of level
unions. Every binary branch occurs, and every point there has exactly
one branch. -/
theorem perfect_branch_graph {P : Set H} (hp : Perfect P) (hne : P.Nonempty) :
    ∃ A : Set ((ℕ → Bool) × H), IsCompact A ∧ InjOn Prod.snd A ∧
      ∀ b : ℕ → Bool, ∃ x : H, (b, x) ∈ A := by
  let T := {C : Set H // Perfect C ∧ C.Nonempty}
  -- Perfect.splitting takes closures of relatively open neighborhoods.
  have split : ∀ C : T, ∃ u : Bool → T, (∀ i, (u i).val ⊆ C.val) ∧
      Disjoint (u false).val (u true).val := by
    intro C
    obtain ⟨U, V, ⟨hu, hu', hU⟩, ⟨hv, hv', hV⟩, hd⟩ :=
      C.property.1.splitting C.property.2
    exact ⟨fun i => if i then ⟨V, hv, hv'⟩ else ⟨U, hu, hu'⟩,
      fun i => by cases i; exact hU; exact hV, hd⟩
  choose step hsub hd using split
  let node : ℕ → (ℕ → Bool) → T :=
    Nat.rec (fun _ => ⟨P, hp, hne⟩) (fun n prev b => step (prev b) (b n))
  have succ (n : ℕ) (b : ℕ → Bool) :
      node (n + 1) b = step (node n b) (b n) := rfl
  let F (n : ℕ) := {p : (ℕ → Bool) × H | p.2 ∈ (node n p.1).val}
  have stable (n : ℕ) (p : (ℕ → Bool) × H) :
      ∀ᶠ q in 𝓝 p, node n q.1 = node n p.1 := by
    induction n with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ n ih =>
      have ht : Continuous (fun q : (ℕ → Bool) × H => q.1 n) := by fun_prop
      have hopen : IsOpen {q : (ℕ → Bool) × H | q.1 n = p.1 n} :=
        (isOpen_discrete {p.1 n}).preimage ht
      filter_upwards [ih, hopen.mem_nhds (show p ∈ _ from rfl)] with q hq he
      rw [succ, succ, hq, show q.1 n = p.1 n from he]
  have closed (n : ℕ) : IsClosed (F n) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_eventually.mpr
    intro p hp'
    have ho : IsOpen (Prod.snd ⁻¹' (node n p.1).valᶜ : Set ((ℕ → Bool) × H)) :=
      (node n p.1).property.1.closed.isOpen_compl.preimage continuous_snd
    filter_upwards [stable n p, ho.mem_nhds hp'] with q hq hq'
    change q.2 ∉ (node n q.1).val
    rw [hq]
    exact hq'
  refine ⟨⋂ n, F n, (isClosed_iInter closed).isCompact, ?_, ?_⟩
  · rintro ⟨b, x⟩ hb ⟨c, y⟩ hc (hxy : x = y)
    subst y
    have eqbit (n : ℕ) (h : node n b = node n c) : b n = c n := by
      have hu : x ∈ (node (n + 1) b).val := mem_iInter.mp hb (n + 1)
      have hv : x ∈ (node (n + 1) c).val := mem_iInter.mp hc (n + 1)
      rw [succ, h] at hu
      rw [succ] at hv
      cases h₁ : b n <;> cases h₂ : c n <;> try rfl
      · rw [h₁] at hu
        rw [h₂] at hv
        exact (Set.disjoint_left.mp (hd _) hu hv).elim
      · rw [h₁] at hu
        rw [h₂] at hv
        exact (Set.disjoint_left.mp (hd _) hv hu).elim
    have hn (n : ℕ) : node n b = node n c := by
      induction n with
      | zero => rfl
      | succ n ih => rw [succ, succ, ih, eqbit n ih]
    exact Prod.ext (funext fun n => eqbit n (hn n)) rfl
  · intro b
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => (node n b).val) (fun n => hsub (node n b) (b n))
      (fun n => (node n b).property.2) hp.closed.isCompact
      (fun n => (node n b).property.1.closed)
    exact ⟨x, mem_iInter.mpr fun n => mem_iInter.mp hx n⟩

/-- Read the branch continuously on a compact subspace, take its binary
expansion, and use the cited coordinatewise Tietze extension. -/
theorem interval_surjection_of_radon [MeasurableSpace H] (μ : Measure H)
    [IsProbabilityMeasure μ] [μ.Regular] [NullSingletonClass μ] :
    ∃ f : C(H, unitInterval), Surjective f := by
  obtain ⟨hp, hne⟩ := perfect_support_of_radon μ
  obtain ⟨A, hA, hi, hall⟩ := perfect_branch_graph hp hne
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let q : A → H := fun p => p.val.2
  have hq : Continuous q := continuous_snd.comp continuous_subtype_val
  have hqi : Injective q := fun x y h => Subtype.ext (hi x.property y.property h)
  let e : A ≃ₜ range q := (hq.isClosedEmbedding hqi).isEmbedding.toHomeomorph
  let read : C(range q, ℕ → Bool) :=
    ⟨fun x => (e.symm x).val.1,
      continuous_fst.comp (continuous_subtype_val.comp e.symm.continuous)⟩
  have hr : Surjective read := by
    intro b
    obtain ⟨x, hx⟩ := hall b
    refine ⟨e ⟨(b, x), hx⟩, ?_⟩
    change (e.symm (e ⟨(b, x), hx⟩)).val.1 = b
    rw [e.symm_apply_apply]
  obtain ⟨f, hf⟩ := boolCantor_onto_countable_unitCube (Γ := Unit)
  obtain ⟨g, hg⟩ := unitCube_closed_subspace_onto_extends (isCompact_range hq)
    (f.comp read) (hf.comp hr)
  refine ⟨⟨fun x => g x (), (continuous_apply ()).comp g.continuous⟩, fun t => ?_⟩
  obtain ⟨x, hx⟩ := hg (fun _ => t)
  exact ⟨x, congrFun hx ()⟩

#print axioms perfect_support_of_radon
#print axioms perfect_branch_graph
#print axioms interval_surjection_of_radon

end DP45
