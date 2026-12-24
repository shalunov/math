module
public import BookLookup
public import UniversalSmoothFiberEnvelope
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section
set_option warningAsError true
open Set Function Topology TopologicalSpace Filter
namespace InvariantsUniversality.PolishPermutation

/-- Joint evaluation in a product of discrete-indexed functions. -/
theorem continuous_choice_eval {S A B : Type*} [TopologicalSpace S] [TopologicalSpace A]
    [DiscreteTopology A] [TopologicalSpace B] {c : S → A} {f : S → A → B}
    (hc : Continuous c) (hf : ∀ a, Continuous (fun s => f s a)) :
    Continuous (fun s => f s (c s)) := by
  rw [continuous_def]
  intro U oU
  have he : (fun s => f s (c s)) ⁻¹' U = ⋃ a : A, c ⁻¹' {a} ∩ (fun s => f s a) ⁻¹' U := by
    ext s
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    constructor
    · intro h
      exact ⟨c s,rfl,h⟩
    · rintro ⟨a,ha,h⟩
      exact ha.symm ▸ h
  rw [he]
  exact isOpen_iUnion (fun a => ((isOpen_discrete ({a} : Set A)).preimage hc).inter
    (oU.preimage (hf a)))

def pairCode (p : Equiv.Perm ℕ) : (ℕ → ℕ) × (ℕ → ℕ) :=
  (p,p.symm)

def inversePairs : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
  {w | (∀ n, w.1 (w.2 n) = n) ∧ (∀ n, w.2 (w.1 n) = n)}

@[instance_reducible] def permTopology : TopologicalSpace (Equiv.Perm ℕ) := TopologicalSpace.induced pairCode inferInstance

theorem pairCode_injective : Injective pairCode :=
  fun _ _ h => Equiv.ext (congrFun (congrArg Prod.fst h))

theorem pairCode_range : range pairCode = inversePairs := by
  ext w
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.apply_symm_apply,p.symm_apply_apply⟩
  · rintro ⟨h,j⟩
    exact ⟨⟨w.1,w.2,j,h⟩,rfl⟩

theorem inversePairs_closed : IsClosed inversePairs := by
  have he : inversePairs =
      (⋂ n : ℕ, {w : (ℕ → ℕ) × (ℕ → ℕ) | w.1 (w.2 n) = n}) ∩
      ⋂ n : ℕ, {w : (ℕ → ℕ) × (ℕ → ℕ) | w.2 (w.1 n) = n} := by
    ext w; simp [inversePairs]
  rw [he]
  refine (isClosed_iInter (fun n => ?_)).inter (isClosed_iInter (fun n => ?_))
  · exact isClosed_eq (continuous_choice_eval ((continuous_apply n).comp continuous_snd)
      (fun a => (continuous_apply a).comp continuous_fst)) continuous_const
  · exact isClosed_eq (continuous_choice_eval ((continuous_apply n).comp continuous_fst)
      (fun a => (continuous_apply a).comp continuous_snd)) continuous_const

theorem pairCode_closedEmbedding : @IsClosedEmbedding _ _ permTopology _ pairCode := by
  let : TopologicalSpace (Equiv.Perm ℕ) := permTopology
  exact ⟨⟨⟨rfl⟩,pairCode_injective⟩,pairCode_range.symm ▸ inversePairs_closed⟩

theorem permTopology_polish : @PolishSpace (Equiv.Perm ℕ) permTopology := by
  let : TopologicalSpace (Equiv.Perm ℕ) := permTopology
  exact pairCode_closedEmbedding.polishSpace

section
local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology

theorem continuous_perm_apply (n : ℕ) : Continuous (fun p : Equiv.Perm ℕ => p n) :=
  (continuous_apply n).comp (continuous_fst.comp pairCode_closedEmbedding.continuous)

theorem continuous_perm_symm_apply (n : ℕ) : Continuous (fun p : Equiv.Perm ℕ => p.symm n) :=
  (continuous_apply n).comp (continuous_snd.comp pairCode_closedEmbedding.continuous)

theorem permTopology_group : IsTopologicalGroup (Equiv.Perm ℕ) := by
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · apply pairCode_closedEmbedding.isEmbedding.isInducing.continuous_iff.2
    apply Continuous.prodMk
    · apply continuous_pi
      intro n
      change Continuous (fun p : Equiv.Perm ℕ × Equiv.Perm ℕ => p.1 (p.2 n))
      exact continuous_choice_eval ((continuous_perm_apply n).comp continuous_snd)
        (fun j => (continuous_perm_apply j).comp continuous_fst)
    · apply continuous_pi
      intro n
      change Continuous (fun p : Equiv.Perm ℕ × Equiv.Perm ℕ => p.2.symm (p.1.symm n))
      exact continuous_choice_eval ((continuous_perm_symm_apply n).comp continuous_fst)
        (fun j => (continuous_perm_symm_apply j).comp continuous_snd)
  · apply pairCode_closedEmbedding.isEmbedding.isInducing.continuous_iff.2
    apply Continuous.prodMk
    · exact continuous_pi continuous_perm_symm_apply
    · exact continuous_pi continuous_perm_apply

def tupleCylinder {n : ℕ} (v : Fin n → ℕ) : Set (Equiv.Perm ℕ) :=
  {g | ∀ i, g (v i) = (i : ℕ)}

theorem isOpen_tupleCylinder {n : ℕ} (v : Fin n → ℕ) : IsOpen (tupleCylinder v) := by
  rw [show tupleCylinder v = ⋂ i : Fin n, (fun g : Equiv.Perm ℕ => g (v i)) ⁻¹' {(i : ℕ)} by
    ext g; simp [tupleCylinder]]
  exact isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (continuous_perm_apply (v i))

theorem tupleCylinder_inversePrefix (g : Equiv.Perm ℕ) (n : ℕ) :
    tupleCylinder (fun i : Fin n => g.symm i) = {p | ∀ i : Fin n, p.symm i = g.symm i} := by
  ext p
  change (∀ i : Fin n, p (g.symm i) = i) ↔ _
  constructor
  · intro h i
    exact (congrArg p.symm (h i)).symm.trans (p.symm_apply_apply _)
  · intro h i
    rw [← h i,p.apply_symm_apply]

/-- The cylinders specifying the inverse initial-segment values are a basis.
They are precisely the finite ordered-preimage cylinders in the book. -/
theorem tupleCylinder_basis :
    IsTopologicalBasis {U : Set (Equiv.Perm ℕ) | ∃ (n : ℕ) (v : Fin n → ℕ), U = tupleCylinder v} := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro U ⟨n,v,rfl⟩
    exact isOpen_tupleCylinder v
  · intro g U hg hU
    obtain ⟨V,oV,rfl⟩ := pairCode_closedEmbedding.isEmbedding.isInducing.isOpen_iff.1 hU
    have hV : pairCode g ∈ V := hg
    obtain ⟨A,B,oA,oB,mA,mB,sub⟩ := isOpen_prod_iff.1 oV (pairCode g).1 (pairCode g).2 hV
    obtain ⟨I,U,hI,sI⟩ := isOpen_pi_iff.1 oA (pairCode g).1 mA
    obtain ⟨J,W,hJ,sJ⟩ := isOpen_pi_iff.1 oB (pairCode g).2 mB
    obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range (I.image g ∪ J)
    let v (i : Fin n) := g.symm i
    refine ⟨tupleCylinder v,⟨n,v,rfl⟩,?_,?_⟩
    · exact fun i => g.apply_symm_apply i
    · intro p hp
      have hv : ∀ i : Fin n, p.symm i = g.symm i :=
        (show p ∈ _ from tupleCylinder_inversePrefix g n ▸ hp)
      apply sub
      constructor
      · apply sI
        intro i hi
        change p i ∈ U i
        have hip : g i < n := Finset.mem_range.1 (hn
          (Finset.mem_union_left _ (Finset.mem_image_of_mem g hi)))
        have he := hp ⟨g i,hip⟩
        change p (g.symm (g i)) = g i at he
        rw [g.symm_apply_apply] at he
        rw [he]
        exact (hI i hi).2
      · apply sJ
        intro j hj
        change p.symm j ∈ W j
        have hjp : j < n := Finset.mem_range.1 (hn (Finset.mem_union_right _ hj))
        rw [hv ⟨j,hjp⟩]
        exact (hJ j hj).2

end
end InvariantsUniversality.PolishPermutation

#print axioms InvariantsUniversality.PolishPermutation.permTopology_polish
#print axioms InvariantsUniversality.PolishPermutation.permTopology_group

#print axioms InvariantsUniversality.PolishPermutation.tupleCylinder_basis

open Set Function MeasureTheory Topology TopologicalSpace Filter
open scoped Topology

namespace InvariantsUniversality.GraphEnvelope
open InvariantsUniversality.SmoothEnvelope
open InvariantsUniversality.PolishPermutation
open InvariantsUniversality.AnchorLookup

abbrev G := Equiv.Perm ℕ
abbrev Graph := ℕ → ℕ → Bool
abbrev Predicates := (n : ℕ) → ℕ → (Fin n → ℕ) → Bool

instance graphAction : MulAction G Graph where
  smul g A i j := A (g.symm i) (g.symm j)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance predicatesAction : MulAction G Predicates where
  smul g A n k v := A n k (fun i => g.symm (v i))
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : TopologicalSpace G := permTopology
instance : PolishSpace G := permTopology_polish
instance : IsTopologicalGroup G := permTopology_group
instance : MeasurableSpace G := borel G
instance : BorelSpace G := ⟨rfl⟩

theorem continuous_graph_action : Continuous (fun u : G × Graph => u.1 • u.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun u : G × Graph => u.2 (u.1.symm i) (u.1.symm j))
  have cI : Continuous (fun u : G × Graph => u.1.symm i) :=
    (continuous_perm_symm_apply i).comp continuous_fst
  have cJ : Continuous (fun u : G × Graph => u.1.symm j) :=
    (continuous_perm_symm_apply j).comp continuous_fst
  have cI' : Continuous (fun u : G × Graph => u.2 (u.1.symm i)) :=
    continuous_choice_eval cI (fun a => (continuous_apply a).comp continuous_snd)
  exact continuous_choice_eval cJ (fun a => (continuous_apply a).comp cI')

theorem continuous_predicates_action : Continuous (fun u : G × Predicates => u.1 • u.2) := by
  apply continuous_pi
  intro n
  apply continuous_pi
  intro k
  apply continuous_pi
  intro v
  change Continuous (fun u : G × Predicates => u.2 n k (fun i => u.1.symm (v i)))
  have cV : Continuous (fun u : G × Predicates => (fun i => u.1.symm (v i))) :=
    continuous_pi (fun i => (continuous_perm_symm_apply (v i)).comp continuous_fst)
  exact continuous_choice_eval cV (fun w => (continuous_apply w).comp
    ((continuous_apply k).comp ((continuous_apply n).comp continuous_snd)))

section
variable {C : Set Graph}

def GraphInvariant (C : Set Graph) : Prop :=
  ∀ (g : G) (x : Graph), x ∈ C → g • x ∈ C

variable (iC : GraphInvariant C)

@[instance_reducible] def graphClassAction : MulAction G C where
  smul g A := ⟨g • A.val,iC g A.val A.property⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)

theorem measurable_graphClass_action :
    let _ := graphClassAction iC
    Measurable (fun u : G × C => u.1 • u.2) := by
  let := graphClassAction iC
  exact (continuous_graph_action.measurable.comp
    (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))).subtype_mk

def expansionSet : Set (C × Predicates) :=
  let _ := graphClassAction iC
  {p | ∀ g : G, g • p.1 = p.1 → g • p.2 = p.2}

abbrev Expansion := ↥(expansionSet iC)

def expGraph (z : Expansion iC) : C := z.val.1

instance expansionAction : MulAction G (Expansion iC) :=
  let _ := graphClassAction iC
  { smul := fun g p => ⟨(g • p.val.1, g • p.val.2),by
      intro h he
      have q : (g⁻¹*h*g) • p.val.1 = p.val.1 := by
        rw [mul_smul,mul_smul,he,inv_smul_smul]
      change h • (g • p.val.2) = g • p.val.2
      rw [← mul_smul,show h*g = g*(g⁻¹*h*g) by simp [mul_assoc],mul_smul,p.property _ q]⟩
    one_smul := fun p => Subtype.ext (Prod.ext (one_smul _ _) (one_smul _ _))
    mul_smul := fun g h p => Subtype.ext (Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)) }

theorem measurable_expansion_action : Measurable (fun u : G × Expansion iC => u.1 • u.2) := by
  let := graphClassAction iC
  have m₁ : Measurable (fun u : G × Expansion iC => (u.2.val).1) :=
    measurable_fst.comp (measurable_subtype_coe.comp measurable_snd)
  have m₂ : Measurable (fun u : G × Expansion iC => (u.2.val).2) :=
    measurable_snd.comp (measurable_subtype_coe.comp measurable_snd)
  exact (((measurable_graphClass_action iC).comp (measurable_fst.prodMk m₁)).prodMk
    (continuous_predicates_action.measurable.comp (measurable_fst.prodMk m₂))).subtype_mk

theorem expGraph_equivariant (g : G) (x : Expansion iC) :
    let _ := graphClassAction iC
    expGraph iC (g • x) = g • expGraph iC x := rfl

theorem expGraph_orbit_injective (d e f : Expansion iC)
    (he : orbital (G := G) d e) (hf : orbital (G := G) d f)
    (h : expGraph iC e = expGraph iC f) : e = f := by
  let := graphClassAction iC
  obtain ⟨s,rfl⟩ := he
  obtain ⟨t,rfl⟩ := hf
  change s • d.val.1 = t • d.val.1 at h
  have hv : (t⁻¹*s) • d.val.1 = d.val.1 := by rw [mul_smul,h,inv_smul_smul]
  apply Subtype.ext
  refine Prod.ext h ?_
  change s • d.val.2 = t • d.val.2
  rw [show s=t*(t⁻¹*s) by simp,mul_smul,d.property _ hv]

/-- All predicate systems invariant under every actual graph automorphism:
the whole expansion domain (not just the image of a chosen coding) is Borel. -/
theorem measurableSet_expansionSet [StandardBorelSpace C]
    (mF : let _ := graphClassAction iC
      MeasurableSet {p : C × C | orbital (G := G) p.1 p.2}) :
    MeasurableSet (expansionSet iC) := by
  let := graphClassAction iC
  obtain ⟨e,me,he,hd⟩ := dense_stabilizer_bank_from_open_hits
    (measurable_graphClass_action iC)
    (measurable_stabilizer_hits_of_borel_orbit (measurable_graphClass_action iC) mF)
  let A (k : ℕ) : Set (C × Predicates) := {p | e p.1 k • p.2 = p.2}
  have mA (k : ℕ) : MeasurableSet (A k) := by
    apply measurableSet_eq_fun _ measurable_snd
    exact continuous_predicates_action.measurable.comp
      (((me k).comp measurable_fst).prodMk measurable_snd)
  rw [show expansionSet iC = ⋂ k, A k by
    ext p
    simp only [mem_iInter]
    constructor
    · intro hp k
      exact hp _ (he p.1 k)
    · intro hp g hg
      have hC : IsClosed {t : G | t • p.2 = p.2} := isClosed_eq
        (continuous_predicates_action.comp (continuous_id.prodMk continuous_const)) continuous_const
      exact (closure_minimal (range_subset_iff.2 hp) hC) (hd p.1 hg)]
  exact MeasurableSet.iInter mA

end
end InvariantsUniversality.GraphEnvelope

#print axioms InvariantsUniversality.GraphEnvelope.measurableSet_expansionSet

open Set Function MeasureTheory Topology TopologicalSpace Filter
open scoped Topology
namespace InvariantsUniversality.GraphEnvelope
open InvariantsUniversality.SmoothEnvelope InvariantsUniversality.PolishPermutation
open InvariantsUniversality.AnchorLookup

noncomputable section

abbrev Profiles (m : ProfileMetric G) := ProfileArray m

noncomputable def readActualProfiles (m : ProfileMetric G) (q : ℕ → ℚ)
    (b : Profiles m) : Predicates :=
  fun n k v => @decide (∃ g : G, g ∈ @tupleCylinder n v ∧
    (((b (Nat.unpair k).1).val g).val < (q (Nat.unpair k).2 : ℝ))) (Classical.propDecidable _)

theorem readActualProfiles_true (m : ProfileMetric G) (q : ℕ → ℚ) (b : Profiles m)
    (n k : ℕ) (v : Fin n → ℕ) :
    readActualProfiles m q b n k v = true ↔ ∃ g : G, g ∈ tupleCylinder v ∧
      ((b (Nat.unpair k).1).val g).val < (q (Nat.unpair k).2 : ℝ) := by
  simp only [readActualProfiles,decide_eq_true_eq]

theorem continuous_profile_eval (m : ProfileMetric G) (g : G) :
    Continuous (fun b : LipschitzProfile m.d => (b.val g).val) :=
  continuous_subtype_val.comp ((continuous_apply g).comp continuous_subtype_val)

theorem continuous_profile_arg (m : ProfileMetric G) (b : LipschitzProfile m.d) :
    Continuous (fun g : G => (b.val g).val) := by
  exact continuous_lipschitzProfile_value m.ball b

theorem measurable_readActualProfiles (m : ProfileMetric G) (q : ℕ → ℚ)
    [MeasurableSpace (LipschitzProfile m.d)] [BorelSpace (LipschitzProfile m.d)] :
    Measurable (readActualProfiles m q) := by
  obtain ⟨a,ha⟩ := exists_dense_seq G
  apply measurable_pi_iff.2
  intro n
  apply measurable_pi_iff.2
  intro k
  apply measurable_pi_iff.2
  intro v
  let U := tupleCylinder v
  let q₀ : ℝ := q (Nat.unpair k).2
  let f (b : Profiles m) (j : ℕ) : ℝ := ((b (Nat.unpair k).1).val (a j)).val
  have mA : MeasurableSet {b : Profiles m | ∃ j, a j ∈ U ∧ f b j < q₀} := by
    rw [show {b : Profiles m | ∃ j, a j ∈ U ∧ f b j < q₀} =
      ⋃ j : ℕ, {b : Profiles m | a j ∈ U} ∩ {b : Profiles m | f b j < q₀} by
        ext b; simp]
    apply MeasurableSet.iUnion
    intro j
    have hC : MeasurableSet {b : Profiles m | a j ∈ U} := by
      by_cases h : a j ∈ U <;> simp [h]
    exact hC.inter (measurableSet_lt
      ((continuous_profile_eval m (a j)).measurable.comp (measurable_pi_apply _)) measurable_const)
  have he (b : Profiles m) : (∃ g : G, g ∈ U ∧ (((b (Nat.unpair k).1).val g).val < q₀)) ↔
      ∃ j, a j ∈ U ∧ f b j < q₀ := by
    constructor
    · rintro ⟨g,hg₁,hg₂⟩
      let V : Set G := {g | ((b (Nat.unpair k).1).val g).val < q₀}
      have oV : IsOpen V := isOpen_lt (continuous_profile_arg m _) continuous_const
      obtain ⟨j,hj⟩ := ha.exists_mem_open
        ((isOpen_tupleCylinder v).inter oV) ⟨g,hg₁,hg₂⟩
      exact ⟨j,hj.1,hj.2⟩
    · rintro ⟨j,hj₁,hj₂⟩
      exact ⟨a j,hj₁,hj₂⟩
  have pe : ∀ b : Profiles m, readActualProfiles m q b n k v = true ↔
      ∃ j, a j ∈ U ∧ f b j < q₀ := fun b => (readActualProfiles_true m q b n k v).trans (he b)
  apply measurable_to_bool
  have ht : (fun b : Profiles m => readActualProfiles m q b n k v) ⁻¹' {true} =
      {b : Profiles m | ∃ j, a j ∈ U ∧ f b j < q₀} := by
    ext b
    exact pe b
  exact ht.symm ▸ mA

theorem profile_readout_equivariant (m : ProfileMetric G) (q : ℕ → ℚ) (s : G)
    (b : Profiles m) : readActualProfiles m q (moveProfile m s b) = s • readActualProfiles m q b := by
  funext n k v
  apply Bool.eq_iff_iff.2
  change (readActualProfiles m q (moveProfile m s b) n k v = true) ↔
    (readActualProfiles m q b n k (fun i => s.symm (v i)) = true)
  rw [readActualProfiles_true, readActualProfiles_true]
  change (∃ g : G, (∀ i : Fin n, g (v i) = i) ∧
      ((b (Nat.unpair k).1).val (g*s)).val < (q (Nat.unpair k).2 : ℝ)) ↔
    (∃ g : G, (∀ i : Fin n, g (s.symm (v i)) = i) ∧
      ((b (Nat.unpair k).1).val g).val < (q (Nat.unpair k).2 : ℝ))
  constructor
  · rintro ⟨g,hg,hh⟩
    refine ⟨g*s,fun i => ?_,hh⟩
    change g (s (s.symm (v i))) = i
    rw [Equiv.apply_symm_apply]
    exact hg i
  · rintro ⟨g,hg,hh⟩
    refine ⟨g*s⁻¹,hg,?_⟩
    simpa only [inv_mul_cancel_right] using hh

theorem readActualProfiles_injective (m : ProfileMetric G) (q : ℕ → ℚ)
    (hq : Surjective q) : Injective (readActualProfiles m q) := by
  intro b b' hh
  have noLess (b b' : Profiles m) (H : readActualProfiles m q b = readActualProfiles m q b')
      (k : ℕ) (g : G) :
      ¬ ((b k).val g).val < ((b' k).val g).val := by
    intro h
    obtain ⟨r,hr₁,hr₂⟩ := exists_rat_btwn h
    obtain ⟨j,rfl⟩ := hq r
    let U : Set G := {a | ((b k).val a).val < (q j:ℝ) ∧ (q j:ℝ) < ((b' k).val a).val}
    have oU : IsOpen U := (isOpen_lt (continuous_profile_arg m _) continuous_const).inter
      (isOpen_lt continuous_const (continuous_profile_arg m _))
    obtain ⟨W,⟨n,v,rfl⟩,hg,hW⟩ := tupleCylinder_basis.mem_nhds_iff.1 (oU.mem_nhds ⟨hr₁,hr₂⟩)
    have hp : readActualProfiles m q b n (Nat.pair k j) v = true := by
      rw [readActualProfiles_true, Nat.unpair_pair]
      exact ⟨g,hg,hr₁⟩
    rw [H,readActualProfiles_true,Nat.unpair_pair] at hp
    obtain ⟨w,hw,hq⟩ := hp
    exact (not_lt_of_ge (hW hw).2.le) hq
  funext k
  apply Subtype.ext
  funext g
  apply Subtype.ext
  exact le_antisymm (le_of_not_gt (noLess b' b hh.symm k g)) (le_of_not_gt (noLess b b' hh k g))

end
end InvariantsUniversality.GraphEnvelope

#print axioms InvariantsUniversality.GraphEnvelope.readActualProfiles_injective
#print axioms InvariantsUniversality.GraphEnvelope.measurable_readActualProfiles

open Set Function MeasureTheory Topology TopologicalSpace Filter
open scoped Topology
namespace InvariantsUniversality.GraphEnvelope
open InvariantsUniversality.SmoothEnvelope InvariantsUniversality.PolishPermutation
open InvariantsUniversality.AnchorLookup

universe w
section
variable {C : Set Graph} (iC : GraphInvariant C)

theorem readExpansion_reduction (m : ProfileMetric G)
    [MeasurableSpace (LipschitzProfile m.d)] [BorelSpace (LipschitzProfile m.d)]
    (q : ℕ → ℚ) (hq : Surjective q) :
    let _ := graphClassAction iC
    ∃ v : (ProfileEnvelope (X := C) m) → Expansion iC,
      Measurable v ∧ (∀ d, expGraph iC (v d) = profileBase m d) ∧
      ∀ d e, orbital (G := G) d e ↔ orbital (G := G) (v d) (v e) := by
  let := graphClassAction iC
  let v (d : ProfileEnvelope (X := C) m) : Expansion iC :=
    ⟨(d.val.1,readActualProfiles m q d.val.2),by
      intro s hs
      exact (profile_readout_equivariant m q s d.val.2).symm.trans
        (congrArg (readActualProfiles m q) (d.property _ hs))⟩
  have mev : Measurable v := ((measurable_fst.comp measurable_subtype_coe).prodMk
    ((measurable_readActualProfiles m q).comp
      (measurable_snd.comp measurable_subtype_coe))).subtype_mk
  have eqv (s : G) (d : ProfileEnvelope (X := C) m) : v (s • d) = s • v d := by
    apply Subtype.ext
    exact Prod.ext rfl (profile_readout_equivariant m q s d.val.2)
  have inj : Injective v := by
    intro d e he
    apply Subtype.ext
    exact Prod.ext (congrArg (fun x : Expansion iC => x.val.1) he)
      (readActualProfiles_injective m q hq (congrArg (fun x : Expansion iC => x.val.2) he))
  refine ⟨v,mev,fun _ => rfl,fun d e => ?_⟩
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s,(eqv s d).symm⟩
  · rintro ⟨s,hs⟩
    exact ⟨s,inj ((eqv s d).trans hs)⟩

/-- The orbit comparison is graph isomorphism on the literal vertex set. -/
theorem graphClass_orbit_iff (x y : C) :
    let _ := graphClassAction iC
    orbital (G := G) x y ↔ ∃ g : G, ∀ i j, x.val i j = y.val (g i) (g j) := by
  let := graphClassAction iC
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨g,fun i j => ?_⟩
    change _ = x.val (g.symm (g i)) (g.symm (g j))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  · rintro ⟨g,hg⟩
    refine ⟨g,Subtype.ext ?_⟩
    funext i j
    change x.val (g.symm i) (g.symm j) = y.val i j
    simpa only [Equiv.apply_symm_apply] using hg (g.symm i) (g.symm j)

/-- The comparison of expansions uses the same graph isomorphism for every
arity and every predicate. There is no independent reindexing of colors. -/
theorem expansion_orbit_iff (d e : Expansion iC) :
    orbital (G := G) d e ↔
      ∃ g : G, (∀ i j, d.val.1.val i j = e.val.1.val (g i) (g j)) ∧
        ∀ n k v, d.val.2 n k v = e.val.2 n k (fun i => g (v i)) := by
  let := graphClassAction iC
  constructor
  · rintro ⟨g,rfl⟩
    refine ⟨g,fun i j => ?_,fun n k v => ?_⟩
    · change _ = d.val.1.val (g.symm (g i)) (g.symm (g j))
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    · change _ = d.val.2 n k (fun i => g.symm (g (v i)))
      simp only [Equiv.symm_apply_apply]
  · rintro ⟨g,hG,hR⟩
    refine ⟨g,Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)⟩
    · funext i j
      change d.val.1.val (g.symm i) (g.symm j) = e.val.1.val i j
      simpa only [Equiv.apply_symm_apply] using hG (g.symm i) (g.symm j)
    · funext n k v
      change d.val.2 n k (fun i => g.symm (v i)) = e.val.2 n k v
      simpa only [Equiv.apply_symm_apply] using hR n k (fun i => g.symm (v i))

/-- The actual automorphism-invariant expansion of the same graph is a
universal smooth-fiber target. This asserts the degree comparison at
unchanged base as well as Borelness of the entire expansion space. -/
theorem printed_same_graph_envelope (mC : MeasurableSet C)
    (mF : let _ := graphClassAction iC
      MeasurableSet {p : C × C | orbital (G := G) p.1 p.2}) :
    let _ := graphClassAction iC
    StandardBorelSpace (Expansion iC) ∧
    MeasurableSet (expansionSet iC) ∧
    Measurable (fun w : G × Expansion iC => w.1 • w.2) ∧
    Measurable (expGraph iC) ∧
    MeasurableSet {v : Expansion iC × Expansion iC | orbital (G := G) v.1 v.2} ∧
    (∀ d : Expansion iC, ∀ y, orbital (G := G) (expGraph iC d) y →
      ∃! e : Expansion iC, orbital (G := G) d e ∧ expGraph iC e = y) ∧
    ∀ {P : Type w} [MeasurableSpace P] [StandardBorelSpace P] (E : P → P → Prop),
      Equivalence E → MeasurableSet {v : P × P | E v.1 v.2} →
      ∀ (h : P → C), Measurable h → (∀ p q, E p q → orbital (G := G) (h p) (h q)) →
      (FiberSmooth {v : C × P | orbital (G := G) v.1 (h v.2)} E ↔
        ∃ u : P → Expansion iC, Measurable u ∧ (∀ p, expGraph iC (u p) = h p) ∧
          ∀ p q, E p q ↔ orbital (G := G) (u p) (u q)) := by
  let := graphClassAction iC
  let : StandardBorelSpace C := mC.standardBorel
  have mD := measurableSet_expansionSet iC mF
  let : StandardBorelSpace (Expansion iC) := mD.standardBorel
  have mπ : Measurable (expGraph iC) := measurable_fst.comp measurable_subtype_coe
  have mA := measurable_expansion_action iC
  obtain ⟨mOrb,hSmooth⟩ := borel_and_smooth_fibers_of_class_bijective_projection
    (expGraph iC) mπ mA mF (expGraph_equivariant iC) (expGraph_orbit_injective iC)
  refine ⟨inferInstance,mD,mA,mπ,mOrb,?_,?_⟩
  · intro d y hh
    obtain ⟨s,hs⟩ := hh
    refine ⟨s • d,⟨⟨s,rfl⟩,(expGraph_equivariant iC s d).trans hs⟩,?_⟩
    rintro e ⟨he,hπ⟩
    exact expGraph_orbit_injective iC d e (s • d) he ⟨s,rfl⟩
      (hπ.trans ((expGraph_equivariant iC s d).trans hs).symm)
  · intro P _ _ E eqE mE h mh hHom
    constructor
    · intro hs
      obtain ⟨m,_,_,_,_,_,_,_,hUniv⟩ := universal_smooth_fiber_envelope
        (measurable_graphClass_action iC) mF
      let : MeasurableSpace (LipschitzProfile m.d) := borel _
      let : BorelSpace (LipschitzProfile m.d) := ⟨rfl⟩
      obtain ⟨u,mu,hu,cu⟩ := (hUniv E eqE mE h mh hHom).1 hs
      obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
      obtain ⟨v,mv,hv,cv⟩ := readExpansion_reduction iC m q hq
      exact ⟨v ∘ u,mv.comp mu,fun p => (hv (u p)).trans (hu p),
        fun p q => (cu p q).trans (cv (u p) (u q))⟩
    · rintro ⟨u,mu,hu,hRed⟩ y
      obtain ⟨c,mc,hc⟩ := hSmooth y
      obtain ⟨encode,me,ie⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
        (α := Expansion iC)
      let f (p : Fiber {v : C × P | orbital (G := G) v.1 (h v.2)} y) :
          fiberDomain (G := G) (expGraph iC) y :=
        ⟨u p.val,by
          change orbital (G := G) (expGraph iC (u p.val)) y
          rw [hu]
          have hp : orbital (G := G) y (h p.val) := p.property
          obtain ⟨g,hg⟩ := hp
          exact ⟨g⁻¹,by rw [← hg,inv_smul_smul]⟩⟩
      have mf : Measurable f := (mu.comp measurable_subtype_coe).subtype_mk
      exact ⟨encode ∘ c ∘ f,me.comp (mc.comp mf),
        fun p q => ie.eq_iff.trans ((hc (f p) (f q)).trans (hRed p.val q.val).symm)⟩

end
end InvariantsUniversality.GraphEnvelope

#print axioms InvariantsUniversality.GraphEnvelope.printed_same_graph_envelope

#print axioms InvariantsUniversality.GraphEnvelope.expansion_orbit_iff
