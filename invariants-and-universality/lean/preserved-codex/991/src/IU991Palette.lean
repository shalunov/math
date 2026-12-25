import IU991Base
import HostApprox

/-! Theorem 9.9.1, tuple palettes. A real at a given depth records all
atomic tests and all previously named one-place extension types. -/
namespace InvariantsUniversality.StructuralCollision
noncomputable section
open Set MeasureTheory HomogeneousHost.Scott
open scoped Classical

namespace Palette

variable {I : Type*} [LinearOrder I] [WellFoundedLT I]

/-- A common list of names for all tuples on an invariant Borel domain.
Repeated entries are harmless, and allow even a null law. -/
structure Level (η : Measure Diagram) (i : I) where
  label : Diagram → Word → ℝ
  measurable : ∀ u, Measurable fun M => label M u
  names : ℕ → ℝ
  dom : Set Diagram
  borel : MeasurableSet dom
  full : dom ∈ ae η
  invariant : ∀ M N, Isomorphic M N → (M ∈ dom ↔ N ∈ dom)
  named : ∀ M ∈ dom, ∀ u, label M u ∈ range names
  classify : ∀ M ∈ dom, ∀ N ∈ dom, ∀ u v, label M u = label N v ↔ Approx i M u N v

variable {η : Measure Diagram} {i : I} (P : ∀ j : Iio i, Level η j.val)

/-- Simultaneously restrict to all earlier domains, including at limits. -/
def prior : Set Diagram := {M | ∀ j, M ∈ (P j).dom}

theorem prior_inv (M N : Diagram) (h : Isomorphic M N) :
    M ∈ prior P ↔ N ∈ prior P :=
  forall_congr' fun j => (P j).invariant M N h

abbrev Index (i : I) := Probe ⊕ (Iio i × ℕ)

def query (M : Diagram) (u : Word) : Index i → Prop
  | .inl z => test M u z
  | .inr (j,k) => ∃ a : ℕ, (P j).label M (a::u) = (P j).names k

theorem measurable_query (u : Word) (z : Index i) :
    MeasurableSet {M | query P M u z} := by
  rcases z with z | ⟨j,k⟩
  · exact test_borel measurable_id u z
  · exact exB fun a => (P j).measurable (a::u) (measurableSet_singleton _)

/-- Agreement on the tests is exactly the public Scott comparison.
Both directions use that every earlier tuple already has a name. -/
theorem same_queries (M : Diagram) (hM : M ∈ prior P) (N : Diagram) (hN : N ∈ prior P)
    (u v : Word) :
    (∀ z, query P M u z ↔ query P N v z) ↔ Approx i M u N v := by
  rw [approx_eq]
  constructor
  · intro h
    refine ⟨fun z => h (.inl z), fun j => ⟨?_,?_⟩⟩
    · intro a
      obtain ⟨k,hk⟩ := (P j).named M (hM j) (a::u)
      obtain ⟨b,hb⟩ := (h (.inr (j,k))).mp ⟨a,hk.symm⟩
      exact ⟨b, ((P j).classify M (hM j) N (hN j) _ _).mp (hk.symm.trans hb.symm)⟩
    · intro b
      obtain ⟨k,hk⟩ := (P j).named N (hN j) (b::v)
      obtain ⟨a,ha⟩ := (h (.inr (j,k))).mpr ⟨b,hk.symm⟩
      exact ⟨a, ((P j).classify M (hM j) N (hN j) _ _).mp (ha.trans hk)⟩
  · rintro ⟨atomic,ext⟩ (z | ⟨j,k⟩)
    · exact atomic z
    · constructor
      · rintro ⟨a,ha⟩
        obtain ⟨b,hb⟩ := (ext j).1 a
        have eq := ((P j).classify M (hM j) N (hN j) _ _).mpr hb
        exact ⟨b,eq.symm.trans ha⟩
      · rintro ⟨b,hb⟩
        obtain ⟨a,ha⟩ := (ext j).2 b
        have eq := ((P j).classify M (hM j) N (hN j) _ _).mpr ha
        exact ⟨a,eq.trans hb⟩

variable [Countable I]

theorem prior_borel : MeasurableSet (prior P) :=
  allB fun j => (P j).borel

theorem prior_full : prior P ∈ ae η :=
  ae_all_iff.mpr fun j => (P j).full

def bits (M : Diagram) (u : Word) : Index i → Bool :=
  fun z => if query P M u z then true else false

def code (M : Diagram) (u : Word) : ℝ :=
  if M ∈ prior P then embeddingReal (Index i → Bool) (bits P M u) else 0

theorem measurable_code (u : Word) : Measurable fun M => code P M u := by
  have hm : Measurable fun M => bits P M u :=
    measurable_pi_iff.mpr fun z =>
      Measurable.ite (measurable_query P u z) measurable_const measurable_const
  exact Measurable.ite (prior_borel P) ((measurable_embeddingReal _).comp hm) measurable_const

theorem same_code (M : Diagram) (hM : M ∈ prior P) (N : Diagram) (hN : N ∈ prior P)
    (u v : Word) :
    code P M u = code P N v ↔ Approx i M u N v := by
  rw [code, code, ite_eq_left hM, ite_eq_left hN,
    (measurableEmbedding_embeddingReal _).injective.eq_iff, funext_iff,
    ← same_queries P M hM N hN u v]
  apply forall_congr'
  intro z
  by_cases a : query P M u z <;> by_cases b : query P N v z <;> simp [bits,a,b]

theorem code_transport (M N : Diagram) (h : Isomorphic M N) (u : Word) :
    ∃ v, code P M u = code P N v := by
  have hei := prior_inv P M N h
  obtain ⟨e,he⟩ := h
  refine ⟨u.map e, ?_⟩
  by_cases hM : M ∈ prior P
  · exact (same_code P M hM N (hei.mp hM) _ _).mpr (approx_iso i e he u)
  · simp only [code, ite_eq_right hM, ite_eq_right (mt hei.mpr hM)]

/-- Intersect the earlier domains with the requirement that every tuple
has one of the common names. Isomorphic diagrams transport all tuples in
both directions, even when defaults are used. -/
theorem step (P : ∀ j : Iio i, Level η j.val) (h : CountableOrbitLaw η) : Nonempty (Level η i) := by
  obtain ⟨S,hS,hs⟩ := h (code P) (measurable_code P) (code_transport P)
  obtain ⟨names,hn⟩ := countable_iff_exists_subset_range.mp hS
  let D := prior P ∩ {M | ∀ u, code P M u ∈ range names}
  have transfer (M N : Diagram) (he : Isomorphic M N) (hM : M ∈ D) : N ∈ D := by
    refine ⟨(prior_inv P M N he).mp hM.1,fun u => ?_⟩
    obtain ⟨v,hv⟩ := code_transport P N M (iso_symm he) u
    rw [hv]
    exact hM.2 v
  refine ⟨⟨code P, measurable_code P, names, D, ?_, ?_, ?_,
    fun _ hM => hM.2, fun M hM N hN => same_code P M hM.1 N hN.1⟩⟩
  · exact (prior_borel P).inter
      (allB fun u => (measurable_code P u) (countable_range names).measurableSet)
  · filter_upwards [prior_full P, hs] with M hM hM'
    exact ⟨hM,fun u => hn (hM' u)⟩
  · exact fun M N e => ⟨transfer M N e, transfer N M (iso_symm e)⟩

theorem levels (h : CountableOrbitLaw η) (i : I) : Nonempty (Level η i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    exact step (i := i) (fun j => Classical.choice (ih j.val j.property)) h

end Palette

/-- The empty tuple at the selected depth has countably many names almost
surely, and names distinguish its types on one conull Borel domain. -/
theorem empty_palette {η : Measure Diagram} [IsFiniteMeasure η] (h : CountableOrbitLaw η)
    {I : Type*} [LinearOrder I] [WellFoundedLT I] [Countable I] (i : I) :
    ∃ f : Diagram → ℝ, Measurable f ∧
      (∃ S : Set ℝ, S.Countable ∧ ∀ᵐ M ∂η, f M ∈ S) ∧
      ∃ D : Set Diagram, MeasurableSet D ∧ D ∈ ae η ∧
        ∀ M ∈ D, ∀ N ∈ D, f M = f N ↔ Approx i M [] N [] := by
  obtain ⟨p⟩ := Palette.levels h i
  refine ⟨fun M => p.label M [], p.measurable [], ⟨_,countable_range p.names,?_⟩,
    p.dom,p.borel,p.full,fun M hm N hn => p.classify M hm N hn [] []⟩
  filter_upwards [p.full] with M hM
  exact p.named M hM []

#print axioms empty_palette
end
end InvariantsUniversality.StructuralCollision
