import IU211Mix

/-! Category quantification and the Borel candidates of Least-Supports.tex, lines 98–106. -/
open Set Function Filter Topology TopologicalSpace
open InvariantsUniversality.RowPermutation InvariantsUniversality.BorelCategory
open scoped Classical
noncomputable section
namespace InvariantsUniversality.RowCore

lemma cat_quant (p : (Ω × C) × Ω → Prop) (m : MeasurableSet {z | p z}) :
    MeasurableSet {x | ∀ᶠ y in residual Ω, p (x,y)} := by
  have e : {x | ∀ᵇ y, p (x,y)} = (largeParameters {z | p z}ᶜ univ)ᶜ := by
    ext x
    simp [largeParameters,Section,IsMeagre,Filter.Eventually]
  rw [e]
  let : BorelSpace ((Ω × C) × Ω) := Prod.borelSpace
  exact (measurableSet_largeParameters m.compl isOpen_univ).compl

/-- One candidate per basic open set. A bit is read as true if it is true
nonmeagrely there. For a nonmeagre fibre there is a basic open set on which
every bit is determined, so the corresponding candidate recovers the value. -/
lemma cat_atoms : ∀ k : Ω × Ω → C, Measurable k → ∃ b : ℕ → Ω → C,
    (∀ n, Measurable (b n)) ∧ ∀ x v, (∃ᶠ y in residual Ω, k (x,y) = v) → ∃ n, b n x = v := by
  intro k m
  obtain ⟨B,c,_,hb⟩ := exists_countable_basis Ω
  obtain ⟨W,w,_,_⟩ := hb.exists_subset_of_mem_open (mem_univ (default : Ω)) isOpen_univ
  obtain ⟨U,rfl⟩ := c.exists_eq_range ⟨W,w⟩
  let Q (n j : ℕ) := largeParameters {z | k z j = true} (U n)
  have o (n) := hb.isOpen (Set.mem_range_self n)
  have mq (n j) : MeasurableSet (Q n j) :=
    measurableSet_largeParameters ((m.eval (a := j)) (measurableSet_singleton true)) (o n)
  refine ⟨fun n x j => if x ∈ Q n j then true else false,
    fun n => .of_eval fun j => Measurable.ite (mq n j) measurable_const measurable_const,?_⟩
  intro x v freq
  have mv : MeasurableSet {y | k (x,y) = v} :=
    (m.comp measurable_prodMk_left) (measurableSet_singleton v)
  obtain ⟨V,vo,ev⟩ := mv.residualEq_isOpen
  have ne : V.Nonempty := by
    by_contra nn
    apply freq
    filter_upwards [ev.mem_iff] with y hy
    exact fun e => nn ⟨y,hy.mp e⟩
  obtain ⟨y,yv⟩ := ne
  obtain ⟨_,⟨n,rfl⟩,yn,sub⟩ := hb.exists_subset_of_mem_open yv vo
  refine ⟨n,funext fun j => ?_⟩
  have e : x ∈ Q n j ↔ v j = true := by
    constructor
    · intro q
      by_contra t
      apply q
      filter_upwards [ev.mem_iff] with z hz
      rintro ⟨bit,u⟩
      exact t ((congrFun (show k (x,z) = v from hz.mpr (sub u)) j).symm.trans bit)
    · intro t small
      apply not_isMeagre_of_isOpen (o n) ⟨y,yn⟩
      filter_upwards [ev.mem_iff,small] with z hz he
      intro u
      exact he ⟨(congrFun (show k (x,z) = v from hz.mpr (sub u)) j).trans t,u⟩
  cases hj : v j <;> simp [e,hj]

end InvariantsUniversality.RowCore
