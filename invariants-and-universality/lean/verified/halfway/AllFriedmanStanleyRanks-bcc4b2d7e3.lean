import BookLookup
import UniversalSmoothFiberEnvelope
import IUInstantiatedPrintedIntervalTheorem
import IUPrintedInjectivePrefixTail
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Algebra.Group.Basic


set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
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

open Set Function Topology TopologicalSpace Filter
open InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.SmoothDiagramAction

/-- A family of bijections on successive address words extends to a
homeomorphism of the actual infinite address space exactly when the
bijections preserve their parent. -/
def linkedPath (g : ∀ n, Word (n+1) ≃ Word (n+1)) (x : ℕ → ℕ) (n : ℕ) : ℕ :=
  g n (pathPrefix (n+1) x) (Fin.last n)

theorem linkedPath_prefix (g : ∀ n, Word (n+1) ≃ Word (n+1))
    (hg : ∀ n (w : Word (n+2)), Fin.init (g (n+1) w) = g n (Fin.init w))
    (x : ℕ → ℕ) (n : ℕ) :
    pathPrefix (n+1) (linkedPath g x) = g n (pathPrefix (n+1) x) := by
  induction n with
  | zero =>
    funext i
    exact Fin.lastCases rfl (fun j => Fin.elim0 j) i
  | succ n ih =>
    rw [pathPrefix_snoc (n+1) (linkedPath g x), ih]
    change Fin.snoc (g n (pathPrefix (n+1) x))
      (g (n+1) (pathPrefix (n+2) x) (Fin.last (n+1))) =
      g (n+1) (pathPrefix (n+2) x)
    have he : Fin.init (pathPrefix (n+2) x) = pathPrefix (n+1) x := rfl
    rw [← he,← hg]
    exact Fin.snoc_init_self _

theorem linkedPath_inverse_coherent (g : ∀ n, Word (n+1) ≃ Word (n+1))
    (hg : ∀ n (w : Word (n+2)), Fin.init (g (n+1) w) = g n (Fin.init w)) :
    ∀ n (w : Word (n+2)), Fin.init ((g (n+1)).symm w) = (g n).symm (Fin.init w) := by
  intro n w
  apply (g n).injective
  rw [Equiv.apply_symm_apply, ← hg, Equiv.apply_symm_apply]

theorem linkedPath_continuous (g : ∀ n, Word (n+1) ≃ Word (n+1)) :
    Continuous (linkedPath g) := by
  apply continuous_pi
  intro n
  let e (w : Word (n+1)) := g n w (Fin.last n)
  have ce : Continuous e := continuous_of_discreteTopology
  exact ce.comp (continuous_pi fun i => continuous_apply i.val)

def linkedPathHomeomorph (g : ∀ n, Word (n+1) ≃ Word (n+1))
    (hg : ∀ n (w : Word (n+2)), Fin.init (g (n+1) w) = g n (Fin.init w)) :
    (ℕ → ℕ) ≃ₜ (ℕ → ℕ) where
  toFun := linkedPath g
  invFun := linkedPath (fun n => (g n).symm)
  left_inv := by
    intro x
    funext n
    change (g n).symm (pathPrefix (n+1) (linkedPath g x)) (Fin.last n) = x n
    rw [linkedPath_prefix g hg,Equiv.symm_apply_apply]
    rfl
  right_inv := by
    intro x
    funext n
    change g n (pathPrefix (n+1) (linkedPath (fun k => (g k).symm) x)) (Fin.last n) = x n
    rw [linkedPath_prefix _ (linkedPath_inverse_coherent g hg),Equiv.apply_symm_apply]
    rfl
  continuous_toFun := linkedPath_continuous _
  continuous_invFun := linkedPath_continuous _

end InvariantsUniversality.SmoothDiagramAction

#print axioms InvariantsUniversality.SmoothDiagramAction.linkedPathHomeomorph

open Set Function Topology TopologicalSpace Filter Ordinal Order
open InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.SmoothDiagramAction
open InvariantsUniversality.PolishPermutation
universe u

section
variable {a : Ordinal.{u}} (D : DiagramSpec a)

def isParentCoherent (g : Rank a → Equiv.Perm ℕ) : Prop :=
  ∀ r (p : ParentSpec r), parentSpec (D.shape r) = some p → ∀ i,
    p.parent (g r i) = g p.rank.1 (p.parent i)

def parentSubgroup : Subgroup (Rank a → Equiv.Perm ℕ) where
  carrier := {g | isParentCoherent D g}
  one_mem' := fun _ _ _ _ => rfl
  mul_mem' := by
    intro g h hg hh r p hp i
    change p.parent (g r (h r i)) = g p.rank.1 (h p.rank.1 (p.parent i))
    rw [show p.parent (g r (h r i)) = g p.rank.1 (p.parent (h r i)) from hg r p hp _,
      show p.parent (h r i) = h p.rank.1 (p.parent i) from hh r p hp _]
  inv_mem' := by
    intro g hg r p hp i
    change p.parent ((g r).symm i) = (g p.rank.1).symm (p.parent i)
    apply (g p.rank.1).injective
    rw [Equiv.apply_symm_apply,← hg r p hp ((g r).symm i),Equiv.apply_symm_apply]

local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group
local instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish

/-- The full parent guard is closed in the actual coordinatewise
permutation topology (no bound on the number of kinds of parents). -/
theorem parentSubgroup_closed :
    IsClosed ((parentSubgroup D : Subgroup _) : Set (Rank a → Equiv.Perm ℕ)) := by
  let I := {z : Σ r : Rank a, ParentSpec r // parentSpec (D.shape z.1) = some z.2}
  let C (z : I) (i : ℕ) : Set (Rank a → Equiv.Perm ℕ) :=
    {g | z.val.2.parent (g z.val.1 i) = g z.val.2.rank.1 (z.val.2.parent i)}
  have he : ((parentSubgroup D : Subgroup _) : Set (Rank a → Equiv.Perm ℕ)) =
      ⋂ z : I, ⋂ i : ℕ, C z i := by
    ext g
    simp only [mem_iInter]
    exact ⟨fun h z i => h z.val.1 z.val.2 z.property i,
      fun h r p e i => h ⟨⟨r,p⟩,e⟩ i⟩
  rw [he]
  exact isClosed_iInter fun z => isClosed_iInter fun i =>
    isClosed_eq ((continuous_of_discreteTopology : Continuous z.val.2.parent).comp
      ((continuous_perm_apply i).comp (continuous_apply z.val.1)))
      ((continuous_perm_apply (z.val.2.parent i)).comp (continuous_apply z.val.2.rank.1))

theorem parentSubgroup_polish [Countable (Rank a)] : PolishSpace (parentSubgroup D) :=
  (parentSubgroup_closed D).polishSpace

end

section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)

def rankWordPerm (g : parentSubgroup (printedDiagramSpec S)) (r : Rank a) (hl : IsSuccLimit r.1)
    (n : ℕ) : Word (n+1) ≃ Word (n+1) :=
  (S.words r n).trans ((g.val (scheduleLadder L r hl n).1).trans (S.words r n).symm)

theorem rankWordPerm_coherent (g : parentSubgroup (printedDiagramSpec S))
    (r : Rank a) (hl : IsSuccLimit r.1) (n : ℕ) (w : Word (n+2)) :
    Fin.init (rankWordPerm S g r hl (n+1) w) =
      rankWordPerm S g r hl n (Fin.init w) := by
  let d := (scheduleLadder L r hl (n+1)).1
  obtain ⟨hn,hNode⟩ := scheduleNode_limitLater S r hl n
  let N : NodeChart d := .later n ⟨(scheduleLadder L r hl n).1,hn⟩ (S.words r (n+1)) (S.words r n)
  have hNode' : scheduleNode S d = N := hNode
  have e := (printedDiagramAddressData S).nodeParent d
  change parentSpec ((printedDiagramSpec S).shape d) = (scheduleNode S d).parent at e
  rw [hNode'] at e
  let p : ParentSpec d := ⟨⟨(scheduleLadder L r hl n).1,hn⟩,
    fun j => S.words r n (Fin.init ((S.words r (n+1)).symm j))⟩
  have hN : N.parent = some p := rfl
  rw [hN] at e
  have H := g.property d p e (S.words r (n+1) w)
  apply (S.words r n).injective
  simpa only [rankWordPerm,Equiv.trans_apply,p,Equiv.symm_apply_apply,Equiv.apply_symm_apply] using H

/-- A genuine action-ready raw reindexing: all paths are recovered from
the closed parent subgroup, using the actual scheduled address code. -/
def subgroupReindexing (g : parentSubgroup (printedDiagramSpec S)) :
    RawReindexing (printedDiagramSpec S) where
  perm := g.val
  parent := g.property
  paths := fun r hl _ _ _ => linkedPathHomeomorph (rankWordPerm S g r hl) (rankWordPerm_coherent S g r hl)
  path := by
    intro r hl l c h x n
    change scheduleShape S r = .limit hl l c at h
    rw [scheduleShape_limit S r hl] at h
    cases h
    change S.words r n (pathPrefix (n+1) (linkedPath (rankWordPerm S g r hl) x)) =
      g.val (scheduleLadder L r hl n).1 (S.words r n (pathPrefix (n+1) x))
    rw [linkedPath_prefix _ (rankWordPerm_coherent S g r hl)]
    simp only [rankWordPerm,Equiv.trans_apply,Equiv.apply_symm_apply]

end
end InvariantsUniversality.SmoothDiagramAction

#print axioms InvariantsUniversality.SmoothDiagramAction.parentSubgroup_polish
#print axioms InvariantsUniversality.SmoothDiagramAction.subgroupReindexing

open Set Function Topology TopologicalSpace Filter Ordinal Order
open InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.SmoothDiagramAction
open InvariantsUniversality.PolishPermutation
universe u
section

variable {a : Ordinal.{u}} {D : DiagramSpec a}

theorem entry_eq_of_equal_address_prefix {x y : ℕ → ℕ}
    (C : ∀ n, (Fin (n+1) → ℕ) ≃ ℕ)
    (h : ∀ n, prefixRead n (C n) x = prefixRead n (C n) y) : x = y := by
  funext n
  exact congrFun ((C n).injective (h n)) (Fin.last n)

theorem reindex_entry_one (F : RawReindexing D)
    (h : ∀ r i, F.perm r i = i)
    (r : Rank a) (s : Shape r) (hs : D.shape r = s) (x : s.Entry) :
    F.entry r s hs x = x := by
  cases s with
  | base => rfl
  | successor p ho addr =>
    funext n
    change x ((F.perm p.val).symm n) = x n
    exact congrArg x ((F.perm p.val).injective ((Equiv.apply_symm_apply _ _).trans (h _ _).symm))
  | limit l ls code =>
    apply entry_eq_of_equal_address_prefix code
    intro n
    exact (F.path r l ls code hs x n).trans (h _ _)

theorem reindex_entry_mul (F H B : RawReindexing D)
    (h : ∀ r i, B.perm r i = F.perm r (H.perm r i))
    (r : Rank a) (s : Shape r) (hs : D.shape r = s) (x : s.Entry) :
    B.entry r s hs x = F.entry r s hs (H.entry r s hs x) := by
  cases s with
  | base => rfl
  | successor p ho addr =>
    funext n
    change x ((B.perm p.val).symm n) = x ((H.perm p.val).symm ((F.perm p.val).symm n))
    apply congrArg x
    apply (B.perm p.val).injective
    rw [Equiv.apply_symm_apply,h,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  | limit l ls code =>
    apply entry_eq_of_equal_address_prefix code
    intro n
    change prefixRead n (code n) (B.paths r l ls code hs x) =
      prefixRead n (code n) (F.paths r l ls code hs (H.paths r l ls code hs x))
    rw [B.path,F.path,H.path,h]

theorem rawMap_preserves_distinct (F : RawReindexing D) {x : Diagram D}
    (hx : x ∈ printedGenericDiagrams D) : F.map x ∈ printedGenericDiagrams D := by
  intro r
  exact (Function.LeftInverse.injective (F.entryInverse r (D.shape r) rfl)).comp
    ((hx r).comp (F.perm r).symm.injective)

end

section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)

abbrev InjectiveDiagram := ↥(printedGenericDiagrams (printedDiagramSpec S))

noncomputable instance actualDiagramAction : MulAction (parentSubgroup (printedDiagramSpec S)) (InjectiveDiagram S) where
  smul g x := ⟨(subgroupReindexing S g).map x.val,
    rawMap_preserves_distinct _ x.property⟩
  one_smul x := by
    apply Subtype.ext
    funext r i
    change (subgroupReindexing S 1).entry r ((printedDiagramSpec S).shape r) rfl (x.val r i) = x.val r i
    exact reindex_entry_one _ (fun _ _ => rfl) _ _ _ _
  mul_smul g h x := by
    apply Subtype.ext
    funext r i
    let F := subgroupReindexing S g
    let H := subgroupReindexing S h
    let B := subgroupReindexing S (g*h)
    let D := printedDiagramSpec S
    change B.entry r (D.shape r) rfl (x.val r ((B.perm r).symm i)) =
      F.entry r (D.shape r) rfl
        (H.entry r (D.shape r) rfl (x.val r ((H.perm r).symm ((F.perm r).symm i))))
    exact reindex_entry_mul F H B (fun _ _ => rfl) _ _ _ _

/-- Every literal injective top-prefix class is one actual orbit. No
arbitrary enumeration or independent address-depth permutation is used. -/
theorem actualDiagram_orbit_iff (hc : Countable (Iio a)) (x y : InjectiveDiagram S) :
    (∃ g : parentSubgroup (printedDiagramSpec S), g • x = y) ↔
      Prefix (printedDiagramSpec S) a x.val y.val := by
  constructor
  · rintro ⟨g,rfl⟩
    exact (subgroupReindexing S g).prefixRelated x.val a
  · intro h
    let D := printedDiagramSpec S
    let M := injectivePrefixMatching L hc D a x.val y.val
      (printedGenericDiagrams_injective D a x.property)
      (printedGenericDiagrams_injective D a y.property) h
    let T := printedPrefixReindexing M
    let g : parentSubgroup D := ⟨T.perm,T.parent⟩
    let V := subgroupReindexing S g
    have agrees : ∀ r hr, V.perm r = M.perm r hr := printedPrefixReindexing_extends M
    refine ⟨g,Subtype.ext ?_⟩
    exact funext fun r => V.agreesOnPrefix M agrees r r.property

end
end InvariantsUniversality.SmoothDiagramAction

#print axioms InvariantsUniversality.SmoothDiagramAction.actualDiagramAction
#print axioms InvariantsUniversality.SmoothDiagramAction.actualDiagram_orbit_iff

open Set Function Topology TopologicalSpace Filter Ordinal Order MeasureTheory
open InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.SmoothDiagramAction
open InvariantsUniversality.PolishPermutation
universe u

section
local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group
local instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)

theorem reindex_joint_entry (r : Rank a) (s : Shape r) (h : (printedDiagramSpec S).shape r = s) :
    Continuous (fun z : parentSubgroup (printedDiagramSpec S) × s.Entry =>
      (subgroupReindexing S z.1).entry r s h z.2) := by
  cases s with
  | base => exact continuous_snd
  | successor p e parent =>
    apply continuous_pi
    intro i
    let Base := parentSubgroup (printedDiagramSpec S) × (ℕ → Bool)
    change Continuous (fun w : Base => w.2 ((w.1.val p.val).symm i))
    have cq : Continuous (fun w : Base => w.1.val p.val) :=
      (continuous_apply p.val).comp (continuous_subtype_val.comp continuous_fst)
    exact continuous_choice_eval ((continuous_perm_symm_apply i).comp cq)
      (fun j => (continuous_apply j).comp continuous_snd)
  | limit hl ladder code =>
    apply continuous_pi
    intro n
    let Base := parentSubgroup (printedDiagramSpec S) × (ℕ → ℕ)
    let k (w : Base) : ℕ := prefixRead n (code n) w.2
    have cPrefix : Continuous (pathPrefix (n+1)) :=
      continuous_pi fun i => continuous_apply i.val
    have ck : Continuous k := ((continuous_of_discreteTopology :
      Continuous (code n)).comp cPrefix).comp continuous_snd
    let q (w : Base) : ℕ := w.1.val (ladder n).val (k w)
    have cq : Continuous q :=
      continuous_choice_eval ck (fun i => (continuous_perm_apply i).comp
        ((continuous_apply (ladder n).val).comp (continuous_subtype_val.comp continuous_fst)))
    have H (w : Base) :
        ((subgroupReindexing S w.1).entry r (.limit hl ladder code) h w.2) n =
          (code n).symm (q w) (Fin.last n) := by
      have hp := (subgroupReindexing S w.1).path r hl ladder code h w.2 n
      apply_fun fun k => (code n).symm k (Fin.last n) at hp
      change ((subgroupReindexing S w.1).paths r hl ladder code h w.2) n =
        (code n).symm ((subgroupReindexing S w.1).perm (ladder n).val
          (prefixRead n (code n) w.2)) (Fin.last n)
      simpa only [prefixRead,Equiv.symm_apply_apply,Fin.val_last] using hp
    rw [show (fun w : Base => ((subgroupReindexing S w.1).entry r
      (.limit hl ladder code) h w.2) n) = (fun w => (code n).symm (q w) (Fin.last n)) from funext H]
    exact (continuous_of_discreteTopology : Continuous (fun j : ℕ => (code n).symm j (Fin.last n))).comp cq

theorem continuous_subgroup_raw_action :
    Continuous (fun w : parentSubgroup (printedDiagramSpec S) × Diagram (printedDiagramSpec S) =>
      (subgroupReindexing S w.1).map w.2) := by
  apply continuous_pi
  intro r
  apply continuous_pi
  intro i
  let Q := parentSubgroup (printedDiagramSpec S) × Diagram (printedDiagramSpec S)
  let k (w : Q) : ℕ := (w.1.val r).symm i
  have ck : Continuous k :=
    (continuous_perm_symm_apply i).comp ((continuous_apply r).comp
      (continuous_subtype_val.comp continuous_fst))
  let ev (w : Q) := w.2 r (k w)
  have ce : Continuous ev := continuous_choice_eval ck (fun j =>
    (continuous_apply j).comp ((continuous_apply r).comp continuous_snd))
  exact (reindex_joint_entry S r _ rfl).comp (continuous_fst.prodMk ce)

theorem continuous_actual_diagram_action :
    Continuous (fun w : parentSubgroup (printedDiagramSpec S) × InjectiveDiagram S =>
      w.1 • w.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subgroup_raw_action S).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem actualDiagram_orbit_borel (hc : Countable (Iio a)) :
    MeasurableSet {p : InjectiveDiagram S × InjectiveDiagram S |
      ∃ g : parentSubgroup (printedDiagramSpec S), g • p.1 = p.2} := by
  have h := prefixBorel L hc (printedDiagramSpec S) a
  have h₁ : Measurable (fun p : InjectiveDiagram S × InjectiveDiagram S => p.1.val) :=
    measurable_subtype_coe.comp measurable_fst
  have h₂ : Measurable (fun p : InjectiveDiagram S × InjectiveDiagram S => p.2.val) :=
    measurable_subtype_coe.comp measurable_snd
  have he : {p : InjectiveDiagram S × InjectiveDiagram S |
      ∃ g : parentSubgroup (printedDiagramSpec S), g • p.1 = p.2} =
      (fun p : InjectiveDiagram S × InjectiveDiagram S => (p.1.val,p.2.val)) ⁻¹'
      {p : Diagram (printedDiagramSpec S) × Diagram (printedDiagramSpec S) |
        Prefix (printedDiagramSpec S) a p.1 p.2} := by
    ext p
    exact actualDiagram_orbit_iff S hc p.1 p.2
  rw [he]
  exact h.preimage (h₁.prodMk h₂)

end
end InvariantsUniversality.SmoothDiagramAction

#print axioms InvariantsUniversality.SmoothDiagramAction.continuous_actual_diagram_action
#print axioms InvariantsUniversality.SmoothDiagramAction.actualDiagram_orbit_borel

open Set Function Topology TopologicalSpace Filter Ordinal Order MeasureTheory
open InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.SmoothDiagramAction
open InvariantsUniversality.PolishPermutation
universe u

section
local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group

variable {a : Ordinal.{u}} (D : DiagramSpec a)

def semanticInjectiveSet : Set (Diagram D) :=
  {x | injectivePrefixValues D a x}

abbrev SemInjectiveDiagram := ↥(semanticInjectiveSet D)

theorem semanticInjective_borel (L : LadderSystem.{u}) (hc : Countable (Iio a)) :
    MeasurableSet (semanticInjectiveSet D) := by
  let : Countable (Rank a) := hc
  let A (r : Rank a) (i j : ℕ) : Set (Diagram D) :=
    {x | vertexEq D x x r i j → i = j}
  have mA (r : Rank a) (i j : ℕ) : MeasurableSet (A r i j) := by
    by_cases he : i=j
    · simp [A,he]
    · obtain ⟨f,mf,hf⟩ := readsFullVertex L hc D r
      have mE := fsBorel L r.val
      have mi : Measurable (fun x : Diagram D => f (x,i)) :=
        mf.comp (measurable_id.prodMk measurable_const)
      have mj : Measurable (fun x : Diagram D => f (x,j)) :=
        mf.comp (measurable_id.prodMk measurable_const)
      have mk := mE.preimage (mi.prodMk mj)
      have H : A r i j = ((fun x : Diagram D => (f (x,i),f (x,j))) ⁻¹'
          {p | (FS L r.val).rel p.1 p.2})ᶜ := by
        ext x
        change (vertexEq D x x r i j → i = j) ↔ ¬ (FS L r.val).rel (f (x,i)) (f (x,j))
        exact ⟨fun h h' => he (h ((hf _ _).2 h')),fun h h' => (h ((hf _ _).1 h')).elim⟩
      rw [H]
      exact mk.compl
  have he : semanticInjectiveSet D = ⋂ r : Rank a, ⋂ i : ℕ, ⋂ j : ℕ, A r i j := by
    ext x
    simp only [mem_iInter]
    exact ⟨fun h r i j => h r r.property i j,fun h r _ i j => h r i j⟩
  rw [he]
  exact MeasurableSet.iInter fun r =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => mA r i j

theorem rawMap_preserves_semanticInjective (L : LadderSystem.{u}) (hc : Countable (Iio a))
    (F : RawReindexing D) {x : Diagram D}
    (hx : x ∈ semanticInjectiveSet D) : F.map x ∈ semanticInjectiveSet D := by
  intro r hr i j h
  let A := (readsFullVertex L hc D r).equivalence
  let u := (F.perm r).symm i
  let v := (F.perm r).symm j
  have hu : VertexComparison D id r (x,u) (F.map x,i) := by
    have he := F.matchVertex x r u
    change vertexEq D x (F.map x) r u i
    simpa only [u,Equiv.apply_symm_apply] using he
  have hv : VertexComparison D id r (x,v) (F.map x,j) := by
    have he := F.matchVertex x r v
    change vertexEq D x (F.map x) r v j
    simpa only [v,Equiv.apply_symm_apply] using he
  have h' : VertexComparison D id r (F.map x,i) (F.map x,j) := h
  exact (F.perm r).symm.injective (hx r hr u v (A.trans (A.trans hu h') (A.symm hv)))

end

section
local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group
local instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish
variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
variable [hc : Countable (Rank a)]

abbrev RealizedInjectiveDiagram := SemInjectiveDiagram (printedDiagramSpec S)

noncomputable instance semanticDiagramAction :
    MulAction (parentSubgroup (printedDiagramSpec S)) (RealizedInjectiveDiagram S) where
  smul g x := ⟨(subgroupReindexing S g).map x.val,
    rawMap_preserves_semanticInjective _ L hc _ x.property⟩
  one_smul x := by
    apply Subtype.ext
    funext r i
    change (subgroupReindexing S 1).entry r ((printedDiagramSpec S).shape r) rfl (x.val r i) = x.val r i
    exact reindex_entry_one _ (fun _ _ => rfl) _ _ _ _
  mul_smul g h x := by
    apply Subtype.ext
    funext r i
    let F := subgroupReindexing S g
    let H := subgroupReindexing S h
    let B := subgroupReindexing S (g*h)
    let D := printedDiagramSpec S
    change B.entry r (D.shape r) rfl (x.val r ((B.perm r).symm i)) =
      F.entry r (D.shape r) rfl
        (H.entry r (D.shape r) rfl (x.val r ((H.perm r).symm ((F.perm r).symm i))))
    exact reindex_entry_mul F H B (fun _ _ => rfl) _ _ _ _

theorem semanticDiagram_orbit_iff (x y : RealizedInjectiveDiagram S) :
    (∃ g : parentSubgroup (printedDiagramSpec S), g • x = y) ↔
      Prefix (printedDiagramSpec S) a x.val y.val := by
  constructor
  · rintro ⟨g,rfl⟩
    exact (subgroupReindexing S g).prefixRelated x.val a
  · intro th
    let D := printedDiagramSpec S
    let M := injectivePrefixMatching L hc D a x.val y.val x.property y.property th
    let T := printedPrefixReindexing M
    let g : parentSubgroup D := ⟨T.perm,T.parent⟩
    let V := subgroupReindexing S g
    have agrees : ∀ r hr, V.perm r = M.perm r hr := printedPrefixReindexing_extends M
    refine ⟨g,Subtype.ext ?_⟩
    exact funext fun r => V.agreesOnPrefix M agrees r r.property

theorem continuous_semanticDiagram_action :
    Continuous (fun w : parentSubgroup (printedDiagramSpec S) × RealizedInjectiveDiagram S =>
      w.1 • w.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subgroup_raw_action S).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem semanticDiagram_standardBorel : StandardBorelSpace (RealizedInjectiveDiagram S) := by
  let : StandardBorelSpace (Diagram (printedDiagramSpec S)) := diagramStandard _
  exact (semanticInjective_borel (printedDiagramSpec S) L hc).standardBorel

theorem semanticDiagram_orbit_borel :
    MeasurableSet {p : RealizedInjectiveDiagram S × RealizedInjectiveDiagram S |
      ∃ g : parentSubgroup (printedDiagramSpec S), g • p.1 = p.2} := by
  have h := prefixBorel L hc (printedDiagramSpec S) a
  have h₁ : Measurable (fun p : RealizedInjectiveDiagram S × RealizedInjectiveDiagram S => p.1.val) :=
    measurable_subtype_coe.comp measurable_fst
  have h₂ : Measurable (fun p : RealizedInjectiveDiagram S × RealizedInjectiveDiagram S => p.2.val) :=
    measurable_subtype_coe.comp measurable_snd
  have he : {p : RealizedInjectiveDiagram S × RealizedInjectiveDiagram S |
      ∃ g : parentSubgroup (printedDiagramSpec S), g • p.1 = p.2} =
      (fun p : RealizedInjectiveDiagram S × RealizedInjectiveDiagram S => (p.1.val,p.2.val)) ⁻¹'
      {p : Diagram (printedDiagramSpec S) × Diagram (printedDiagramSpec S) |
        Prefix (printedDiagramSpec S) a p.1 p.2} := by
    ext p
    exact semanticDiagram_orbit_iff S p.1 p.2
  rw [he]
  exact h.preimage (h₁.prodMk h₂)

end
end InvariantsUniversality.SmoothDiagramAction

#print axioms InvariantsUniversality.SmoothDiagramAction.semanticDiagram_orbit_iff
#print axioms InvariantsUniversality.SmoothDiagramAction.semanticDiagram_standardBorel
#print axioms InvariantsUniversality.SmoothDiagramAction.continuous_semanticDiagram_action

open Set Function MeasureTheory Ordinal Order
open InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.NormalizeSemanticRoster

/-- Rewrite a raw bit row under the chosen, class-surjective list of
predecessors. Multiple true/false occurrences of one old semantic
value count as present if and only if some old occurrence was true. -/
noncomputable def compressedBits (R : ℕ → ℕ → Prop) (rep : ℕ → ℕ)
    (b : ℕ → Bool) (j : ℕ) : Bool :=
  @decide (∃ i, b i = true ∧ R i (rep j)) (Classical.propDecidable _)

theorem compressedBits_true (R : ℕ → ℕ → Prop) (rep : ℕ → ℕ)
    (b : ℕ → Bool) (j : ℕ) :
    compressedBits R rep b j = true ↔ ∃ i, b i = true ∧ R i (rep j) := by
  simp only [compressedBits,decide_eq_true_eq]

theorem neighborEq_compress_right {R : ℕ → ℕ → Prop} (eqR : Equivalence R)
    (rep : ℕ → ℕ) (cover : ∀ i, ∃ j, R i (rep j)) (x y : ℕ → Bool) :
    neighborEq (fun i j => R i (rep j)) x (compressedBits R rep y) ↔ neighborEq R x y := by
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨j,hj,hi'⟩ := h.1 i hi
      obtain ⟨k,hk,hk'⟩ := (compressedBits_true R rep y j).1 hj
      exact ⟨k,hk,eqR.trans hi' (eqR.symm hk')⟩
    · intro k hk
      obtain ⟨j,hj⟩ := cover k
      obtain ⟨i,hi,hi'⟩ := h.2 j ((compressedBits_true R rep y j).2 ⟨k,hk,hj⟩)
      exact ⟨i,hi,eqR.trans hi' (eqR.symm hj)⟩
  · intro h
    constructor
    · intro i hi
      obtain ⟨k,hk,hik⟩ := h.1 i hi
      obtain ⟨j,hkj⟩ := cover k
      exact ⟨j,(compressedBits_true R rep y j).2 ⟨k,hk,hkj⟩,eqR.trans hik hkj⟩
    · intro j hj
      obtain ⟨k,hk,hkj⟩ := (compressedBits_true R rep y j).1 hj
      obtain ⟨i,hi,hik⟩ := h.2 k hk
      exact ⟨i,hi,eqR.trans hik hkj⟩

theorem measurable_compressedBits {P : Type*} [MeasurableSpace P]
    (R : P → ℕ → ℕ → Prop) (rep : P → ℕ → ℕ) (b : P → ℕ → Bool)
    (mR : ∀ i j, MeasurableSet {p | R p i j})
    (mRep : ∀ j, Measurable (fun p => rep p j)) (mb : ∀ i, Measurable (fun p => b p i)) :
    Measurable (fun p => compressedBits (R p) (rep p) (b p)) := by
  apply measurable_pi_iff.2
  intro j
  apply measurable_to_bool
  have he : (fun p => compressedBits (R p) (rep p) (b p) j) ⁻¹' {true} =
      ⋃ i : ℕ, ⋃ k : ℕ, {p | b p i = true} ∩ ({p | R p i k} ∩ {p | rep p j = k}) := by
    ext p
    rw [Set.mem_preimage,Set.mem_singleton_iff,compressedBits_true]
    simp only [mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    constructor
    · rintro ⟨i,hi,hR⟩
      exact ⟨i,rep p j,hi,hR,rfl⟩
    · rintro ⟨i,k,hi,hk,rfl⟩
      exact ⟨i,hi,hk⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun k =>
    ((mb i) (measurableSet_singleton true)).inter
      ((mR i k).inter ((mRep j) (measurableSet_singleton k)))

end InvariantsUniversality.NormalizeSemanticRoster

#print axioms InvariantsUniversality.NormalizeSemanticRoster.neighborEq_compress_right
#print axioms InvariantsUniversality.NormalizeSemanticRoster.measurable_compressedBits

open Set Function Topology TopologicalSpace Filter Ordinal Order MeasureTheory
open InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.NormalizeSemanticRoster
universe u

section
variable {a : Ordinal.{u}} {r : Rank a}

theorem node_slot_unique (N : NodeChart r) (i j : ℕ)
    (hp : N.parent.map (fun p => p.parent i) = N.parent.map (fun p => p.parent j))
    (hslot : N.slot i = N.slot j) : i = j := by
  cases N with
  | plain => exact hslot
  | first code =>
    apply code.symm.injective
    funext d
    exact Fin.lastCases hslot (fun k => Fin.elim0 k) d
  | later d p code oldCode =>
    have hi : Fin.init (code.symm i) = Fin.init (code.symm j) :=
      oldCode.injective (Option.some.inj hp)
    change code.symm i (Fin.last (d+1)) = code.symm j (Fin.last (d+1)) at hslot
    have h := congrArg₂ (@Fin.snoc (d+1) (fun _ => ℕ)) hi hslot
    rw [Fin.snoc_init_self, Fin.snoc_init_self] at h
    exact code.symm.injective h

theorem address_slot_unique {L : LadderSystem.{u}} (S : PrintedSchedule L a)
    (r : Rank a) (i j : ℕ) (hP : parentRef (printedDiagramSpec S) r i =
      parentRef (printedDiagramSpec S) r j)
    (hSlot : (printedDiagramAddressData S).atlas.slot r i =
      (printedDiagramAddressData S).atlas.slot r j) : i = j := by
  apply node_slot_unique (scheduleNode S r) i j _ hSlot
  have h := congrArg (Option.map Prod.snd) hP
  unfold parentRef at h
  have E := (printedDiagramAddressData S).nodeParent r
  change parentSpec ((printedDiagramSpec S).shape r) = (scheduleNode S r).parent at E
  rw [E,Option.map_map,Option.map_map] at h
  exact h

end

section
variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)

theorem encoded_distinct_marker_bank (x : (FS L a).carrier) (r : Rank a) :
    let D := printedDiagramSpec S
    let A := (printedDiagramAddressData S).atlas
    let z := encodeDiagrams L D A x
    ∃ f : ℕ → ℕ, ∀ i j, i ≠ j → ¬ vertexEq D z z r (f i) (f j) := by
  intro D A z
  let f (n : ℕ) := A.canon r (symbolEquiv (marker n))
  refine ⟨f,fun i j hij he => hij ?_⟩
  exact markerEq.1 ((encodeVertexNormalForm L D A (printedDiagramAlign S) x x r).2 _ _ |>.1 he)

theorem encoded_distinct_marker_bank_under_parent (x : (FS L a).carrier)
    (r : Rank a) (p : ParentSpec r) (e : parentSpec ((printedDiagramSpec S).shape r) = some p) (i : ℕ) :
    let D := printedDiagramSpec S
    let A := (printedDiagramAddressData S).atlas
    let z := encodeDiagrams L D A x
    ∃ f : ℕ → ℕ, (∀ n, p.parent (f n) = i) ∧
      ∀ n m, n ≠ m → ¬ vertexEq D z z r (f n) (f m) := by
  intro D A z
  have hex (n : ℕ) := A.under r p e i (symbolEquiv (marker n))
  choose f hs hp using hex
  refine ⟨f,?_,?_⟩
  · intro n
    have h := hp n
    unfold parentRef at h
    rw [e] at h
    exact congrArg Prod.snd (Option.some.inj h)
  · intro n m hn hEq
    have h := ((encodeVertexNormalForm L D A (printedDiagramAlign S) x x r).1 _ _ |>.1 hEq).1
    rw [hs,hs,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h
    exact hn (markerEq.1 h)

end
end InvariantsUniversality.NormalizeSemanticRoster

#print axioms InvariantsUniversality.NormalizeSemanticRoster.address_slot_unique
#print axioms InvariantsUniversality.NormalizeSemanticRoster.encoded_distinct_marker_bank_under_parent

open Set Function Topology TopologicalSpace Filter Ordinal Order MeasureTheory
open InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.NormalizeSemanticRoster

noncomputable section
variable {P : Type*} [MeasurableSpace P]

def firstOfClass (guard : ℕ → Prop) (R : ℕ → ℕ → Prop) (i : ℕ) : Prop :=
  guard i ∧ ∀ j < i, guard j → ¬ R i j

theorem firstOfClass_spec {guard : ℕ → Prop} {R : ℕ → ℕ → Prop}
    (E : Equivalence R) {i : ℕ} (hi : guard i) :
    ∃ j, firstOfClass guard R j ∧ R i j := by
  classical
  let h : ∃ j, guard j ∧ R i j := ⟨i,hi,E.refl i⟩
  let j := Nat.find h
  obtain ⟨hj,hR⟩ := Nat.find_spec h
  refine ⟨j,⟨hj,?_⟩,hR⟩
  intro k hk hk' hr
  exact Nat.find_min h hk ⟨hk',E.trans hR hr⟩

theorem firstOfClass_unique {guard : ℕ → Prop} {R : ℕ → ℕ → Prop}
    (E : Equivalence R) {i j : ℕ} (hi : firstOfClass guard R i)
    (hj : firstOfClass guard R j) (he : R i j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hj.2 _ h hi.1 (E.symm he)).elim
  · exact h
  · exact (hi.2 _ h hj.1 he).elim

theorem firstOfClass_infinite {guard : ℕ → Prop} {R : ℕ → ℕ → Prop}
    (E : Equivalence R) (f : ℕ → ℕ) (hg : ∀ k, guard (f k))
    (hF : ∀ n m, n ≠ m → ¬ R (f n) (f m)) :
    (Set.ofPred (firstOfClass guard R)).Infinite := by
  choose d hD hR using (fun k => firstOfClass_spec E (hg k))
  let e (n : ℕ) : Set.ofPred (firstOfClass guard R) := ⟨d n,hD n⟩
  have he : Injective e := by
    intro i j h
    by_contra hh
    have h₀ := congrArg (fun p : Set.ofPred (firstOfClass guard R) => p.val) h
    change d i = d j at h₀
    exact hF i j hh (E.trans (hR i) (E.symm (h₀.symm ▸ hR j)))
  exact Set.infinite_coe_iff.1 (Infinite.of_injective e he)

theorem measurableSet_firstOfClass (guard : P → ℕ → Prop) (R : P → ℕ → ℕ → Prop)
    (hg : ∀ i, MeasurableSet {p | guard p i}) (hR : ∀ i j, MeasurableSet {p | R p i j})
    (i : ℕ) : MeasurableSet {p | firstOfClass (guard p) (R p) i} := by
  have he : {p | firstOfClass (guard p) (R p) i} =
      {p | guard p i} ∩ ⋂ j : Fin i, ({p | guard p j.val} ∩ {p | R p i j.val})ᶜ := by
    ext p
    simp only [firstOfClass,mem_inter_iff,mem_iInter,mem_compl_iff,mem_ofPred_eq]
    exact and_congr_right' ⟨fun h j hw => h j.val j.isLt hw.1 hw.2,
      fun h j hj hg' hr => h ⟨j,hj⟩ ⟨hg',hr⟩⟩
  rw [he]
  exact (hg i).inter (MeasurableSet.iInter fun j => ((hg j.val).inter (hR i j.val)).compl)

noncomputable def leastGood (p : P → ℕ → Prop) (h : ∀ x, ∃ k,p x k) (x : P) : ℕ := by
  classical
  exact Nat.find (h x)

theorem leastGood_mem (p : P → ℕ → Prop) (h : ∀ x, ∃ k,p x k) (x : P) :
    p x (leastGood p h x) := by
  classical
  exact Nat.find_spec (h x)

theorem leastGood_min (p : P → ℕ → Prop) (h : ∀ x, ∃ k,p x k) (x : P)
    {k : ℕ} (hk : p x k) : leastGood p h x ≤ k := by
  classical
  exact Nat.find_min' (h x) hk

theorem measurable_leastGood (p : P → ℕ → Prop) (h : ∀ x, ∃ k,p x k)
    (m : ∀ k, MeasurableSet {x | p x k}) : Measurable (leastGood p h) := by
  classical
  apply measurable_to_countable'
  intro k
  have he : leastGood p h ⁻¹' {k} = {x | p x k} ∩ ⋂ j : Fin k,{x | ¬ p x j.val} := by
    ext x
    change Nat.find (h x) = k ↔ _
    rw [Nat.find_eq_iff]
    simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq]
    exact and_congr_right' ⟨fun H j => H j.val j.isLt,fun H j hj => H ⟨j,hj⟩⟩
  rw [he]
  exact (m k).inter (MeasurableSet.iInter fun j => (m j.val).compl)

def goodnessBounds (p : P → ℕ → Prop) :=
  ∀ x k, ∃ j, k ≤ j ∧ p x j

noncomputable def enumGood (p : P → ℕ → Prop) (h : goodnessBounds p) : ℕ → P → ℕ
  | 0 => leastGood p (fun x => (h x 0).imp fun _ he => he.2)
  | n+1 => leastGood (fun x j => enumGood p h n x < j ∧ p x j) (fun x => h x (enumGood p h n x + 1))

theorem enumGood_mem (p : P → ℕ → Prop) (h : goodnessBounds p) (n : ℕ) (x : P) :
    p x (enumGood p h n x) := by
  cases n with
  | zero => exact leastGood_mem p _ x
  | succ n =>
    have hmem := leastGood_mem (fun x j => enumGood p h n x < j ∧ p x j)
      (fun x => h x (enumGood p h n x + 1)) x
    exact hmem.2

theorem enumGood_strictMono (p : P → ℕ → Prop) (h : goodnessBounds p) (x : P) :
    StrictMono (fun n => enumGood p h n x) :=
  strictMono_nat_of_lt_succ fun n =>
    (leastGood_mem (fun x j => enumGood p h n x < j ∧ p x j)
      (fun x => h x (enumGood p h n x + 1)) x).1

theorem enumGood_cover (p : P → ℕ → Prop) (h : goodnessBounds p) (x : P) (k : ℕ)
    (hk : p x k) : ∃ n, enumGood p h n x = k := by
  have H (n : ℕ) : k ≤ enumGood p h n x → ∃ j, enumGood p h j x = k := by
    induction n with
    | zero => intro he; exact ⟨0,le_antisymm (leastGood_min _ _ _ hk) he⟩
    | succ n ih =>
      intro he
      by_cases hh : k ≤ enumGood p h n x
      · exact ih hh
      · exact ⟨n+1,le_antisymm (leastGood_min _ _ _ ⟨lt_of_not_ge hh,hk⟩) he⟩
  exact H k ((enumGood_strictMono p h x).id_le k)

theorem measurable_enumGood (p : P → ℕ → Prop) (h : goodnessBounds p)
    (m : ∀ k, MeasurableSet {x | p x k}) (n : ℕ) : Measurable (enumGood p h n) := by
  induction n with
  | zero => exact measurable_leastGood p _ m
  | succ n ih => exact measurable_leastGood _ _ (fun j =>
      (measurableSet_lt ih measurable_const).inter (m j))

end
end InvariantsUniversality.NormalizeSemanticRoster

#print axioms InvariantsUniversality.NormalizeSemanticRoster.measurable_enumGood
#print axioms InvariantsUniversality.NormalizeSemanticRoster.enumGood_cover
#print axioms InvariantsUniversality.NormalizeSemanticRoster.firstOfClass_infinite

open Set Function MeasureTheory Ordinal Order
open InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.NormalizeSemanticRoster

noncomputable section
variable {P : Type*} [MeasurableSpace P]

/-- Countable-index reanchoring for a Borel test; unlike selection
of a quotient representative, the indices here are raw naturals. -/
theorem measurableSet_variableIndex {R : P → ℕ → Prop}
    (hR : ∀ i, MeasurableSet {p | R p i}) {g : P → ℕ} (mg : Measurable g) :
    MeasurableSet {p | R p (g p)} := by
  rw [show {p | R p (g p)} = ⋃ i : ℕ, {p | g p = i} ∩ {p | R p i} by
    ext p
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun h => ⟨g p,rfl,h⟩,fun ⟨i,hi,h⟩ => hi.symm ▸ h⟩]
  exact MeasurableSet.iUnion fun i => (mg (measurableSet_singleton i)).inter (hR i)

theorem measurable_variableIndex {A : Type*} [MeasurableSpace A] {u : P → ℕ → A}
    (mu : ∀ i, Measurable (fun p => u p i)) {g : P → ℕ} (mg : Measurable g) :
    Measurable (fun p => u p (g p)) := by
  intro C mC
  exact measurableSet_variableIndex (R := fun p i => u p i ∈ C) (fun i => mu i mC) mg

structure RepresentativeBank (R : P → ℕ → ℕ → Prop) (guard : P → ℕ → Prop) where
  rep : P → ℕ → ℕ
  measurable : ∀ j, Measurable (fun p => rep p j)
  included : ∀ p j, guard p (rep p j)
  unique : ∀ p i j, R p (rep p i) (rep p j) → i = j
  exhaustive : ∀ p i, guard p i → ∃ j, R p i (rep p j)

/-- Actual jointly Borel canonical first-occurrence enumeration,
with one selected index per guarded semantic class, never a selector
on the quotient space of input presentations. -/
def representativeBank (R : P → ℕ → ℕ → Prop) (guard : P → ℕ → Prop)
    (eqR : ∀ p, Equivalence (R p))
    (mg : ∀ i, MeasurableSet {p | guard p i})
    (mR : ∀ i j, MeasurableSet {p | R p i j})
    (supply : ∀ p, ∃ f : ℕ → ℕ, (∀ n, guard p (f n)) ∧
      ∀ i j, i ≠ j → ¬ R p (f i) (f j)) :
    RepresentativeBank R guard := by
  let good (p : P) := firstOfClass (guard p) (R p)
  have hinf (p : P) : (Set.ofPred (good p)).Infinite := by
    obtain ⟨f,hf,hs⟩ := supply p
    exact firstOfClass_infinite (eqR p) f hf hs
  have hb : goodnessBounds good := by
    intro p k
    obtain ⟨j,hj,hjk⟩ := (hinf p).exists_notMem_finset (Finset.range k)
    exact ⟨j,Nat.le_of_not_gt (fun hj' => hjk (Finset.mem_range.2 hj')),hj⟩
  let f (p : P) (j : ℕ) := enumGood good hb j p
  have hf (p : P) (j : ℕ) : good p (f p j) := enumGood_mem good hb j p
  refine ⟨f,fun j => measurable_enumGood good hb
    (measurableSet_firstOfClass guard R mg mR) j,fun p j => (hf p j).1,?_,?_⟩
  · intro p i j h
    exact (enumGood_strictMono good hb p).injective (firstOfClass_unique (eqR p) (hf p i) (hf p j) h)
  · intro p i hi
    obtain ⟨j,hj,h⟩ := firstOfClass_spec (eqR p) hi
    obtain ⟨k,hk⟩ := enumGood_cover good hb p j hj
    refine ⟨k,?_⟩
    change R p i (enumGood good hb k p)
    rw [hk]
    exact h

end
end InvariantsUniversality.NormalizeSemanticRoster

#print axioms InvariantsUniversality.NormalizeSemanticRoster.representativeBank

open Set Function Topology TopologicalSpace Filter Ordinal Order MeasureTheory
open InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.NormalizeSemanticRoster

universe u v
noncomputable section
variable {P : Type v} [MeasurableSpace P] {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (raw : P → Diagram (printedDiagramSpec S))

abbrev ND := printedDiagramSpec S
abbrev NA := (printedDiagramAddressData S).atlas

def oldVertex (r : Rank a) (x : P) (i j : ℕ) : Prop :=
  vertexEq (ND S) (raw x) (raw x) r i j

theorem oldVertex_equiv (hc : Countable (Iio a)) (r : Rank a) (x : P) :
    Equivalence (oldVertex S raw r x) := by
  let H := (readsFullVertex L hc (ND S) r).equivalence
  let f (i : ℕ) := (raw x,i)
  have he : ∀ i j, oldVertex S raw r x i j ↔ VertexComparison (ND S) id r (f i) (f j) :=
    fun _ _ => Iff.rfl
  exact ⟨fun i => (he _ _).2 (H.refl (f i)),
    fun h => (he _ _).2 (H.symm ((he _ _).1 h)),
    fun h h' => (he _ _).2 (H.trans ((he _ _).1 h) ((he _ _).1 h'))⟩

theorem oldVertex_measurable (mr : Measurable raw) (hc : Countable (Iio a))
    (r : Rank a) (i j : ℕ) :
    MeasurableSet {x : P | oldVertex S raw r x i j} := by
  obtain ⟨f,mf,hf⟩ := readsFullVertex L hc (ND S) r
  have he : {x : P | oldVertex S raw r x i j} =
      (fun x : P => (f (raw x,i),f (raw x,j))) ⁻¹'
        {y : (FS L r.val).carrier × (FS L r.val).carrier | (FS L r.val).rel y.1 y.2} := by
    ext x
    exact hf (raw x,i) (raw x,j)
  rw [he]
  exact (fsBorel L r.val).preimage ((mf.comp (mr.prodMk measurable_const)).prodMk
    (mf.comp (mr.prodMk measurable_const)))

theorem shapeEq_implies_parent {r : Rank a} (s : Shape r)
    {E : ∀ _ : Before r, ℕ → ℕ → Prop} {x y : s.Entry} {i j : ℕ}
    (h : shapeEq s E x y i j) : parentEq E (parentSpec s) i j := by
  cases s with
  | base => trivial
  | limit => trivial
  | successor => exact h.2

theorem oldVertex_parent (r : Rank a) (p : ParentSpec r)
    (e : parentSpec ((ND S).shape r) = some p) (x : P) (i j : ℕ)
    (h : oldVertex S raw r x i j) :
    oldVertex S raw p.rank.val x (p.parent i) (p.parent j) := by
  have H := shapeEq_implies_parent ((ND S).shape r)
    ((vertexEq_unfold (ND S) (raw x) (raw x) r i j).1 h)
  rw [e] at H
  exact H

structure RawMarkerSupply where
  allRanks : ∀ x r, ∃ f : ℕ → ℕ, ∀ i j, i ≠ j → ¬ oldVertex S raw r x (f i) (f j)
  under : ∀ x r (p : ParentSpec r), parentSpec ((ND S).shape r) = some p → ∀ i,
    ∃ f : ℕ → ℕ, (∀ n, p.parent (f n) = i) ∧
      ∀ j k, j ≠ k → ¬ oldVertex S raw r x (f j) (f k)

theorem encoded_marker_supply : RawMarkerSupply S
    (encodeDiagrams (source := a) L (ND S) (NA S)) where
  allRanks := fun x r => encoded_distinct_marker_bank S x r
  under := fun x r p e i => encoded_distinct_marker_bank_under_parent S x r p e i

structure StageRead (r : Rank a) where
  rep : P → ℕ → ℕ
  measurable : ∀ j, Measurable (fun p => rep p j)
  unique : ∀ x i j, oldVertex S raw r x (rep x i) (rep x j) → i = j
  exhaustive : ∀ x i, ∃ j, oldVertex S raw r x i (rep x j)

def ParentFits (r : Rank a) (older : ∀ d : Rank a, d.val < r.val → StageRead S raw d)
    (curr : StageRead S raw r) : Prop :=
  ∀ (p : ParentSpec r), parentSpec ((ND S).shape r) = some p →
    ∀ (x : P) (i : ℕ), oldVertex S raw p.rank.val x
      (p.parent (curr.rep x i)) ((older p.rank.val p.rank.property).rep x (p.parent i))

theorem parentRef_of_parent {r : Rank a} {p : ParentSpec r}
    (e : parentSpec ((ND S).shape r) = some p) (j : ℕ) :
    parentRef (ND S) r j = some (p.rank.val,p.parent j) := by
  simp [parentRef,e]

def makeStage (mr : Measurable raw) (hc : Countable (Iio a)) (M : RawMarkerSupply S raw)
    (r : Rank a) (older : ∀ d : Rank a, d.val < r.val → StageRead S raw d) :
    {res : StageRead S raw r // ParentFits S raw r older res} := by
  cases E : parentSpec ((ND S).shape r) with
  | none =>
    let G := representativeBank (oldVertex S raw r) (fun _ _ => True)
      (oldVertex_equiv S raw hc r) (fun _ => by simp) (oldVertex_measurable S raw mr hc r)
      (fun x => by
        obtain ⟨f,hf⟩ := M.allRanks x r
        exact ⟨f,fun _ => trivial,hf⟩)
    let f (x : P) (i : ℕ) := G.rep x ((NA S).slot r i)
    have unique (x : P) (i j : ℕ) (h : oldVertex S raw r x (f x i) (f x j)) : i=j :=
      address_slot_unique S r i j (by simp [parentRef,E]) (G.unique _ _ _ h)
    have cover (x : P) (i : ℕ) : ∃ j, oldVertex S raw r x i (f x j) := by
      obtain ⟨k,hk⟩ := G.exhaustive x i trivial
      refine ⟨(NA S).canon r k,?_⟩
      change oldVertex S raw r x i (G.rep x ((NA S).slot r ((NA S).canon r k)))
      simpa only [(NA S).readCanon] using hk
    exact ⟨⟨f,fun i => G.measurable ((NA S).slot r i),unique,cover⟩,
      fun p ep => (by simp [E] at ep : False).elim⟩
  | some p =>
    let B := older p.rank.val p.rank.property
    let guard (y : P × ℕ) (i : ℕ) :=
      oldVertex S raw p.rank.val y.1 (p.parent i) (B.rep y.1 y.2)
    let Y (y : P × ℕ) (i j : ℕ) := oldVertex S raw r y.1 i j
    have mB : Measurable (fun y : P × ℕ => B.rep y.1 y.2) :=
      measurable_variableIndex (fun j => (B.measurable j).comp measurable_fst) measurable_snd
    have mG₀ (i j : ℕ) : MeasurableSet {y : P × ℕ |
        oldVertex S raw p.rank.val y.1 (p.parent i) j} := by
      change MeasurableSet ((Prod.fst : P × ℕ → P) ⁻¹'
        {x | oldVertex S raw p.rank.val x (p.parent i) j})
      exact (oldVertex_measurable S raw mr hc p.rank.val (p.parent i) j).preimage measurable_fst
    have mg (i : ℕ) : MeasurableSet {y : P × ℕ | guard y i} :=
      measurableSet_variableIndex (R := fun (y : P × ℕ) j =>
        oldVertex S raw p.rank.val y.1 (p.parent i) j) (mG₀ i) mB
    have mY (i j : ℕ) : MeasurableSet {y : P × ℕ | Y y i j} :=
      (oldVertex_measurable S raw mr hc r i j).preimage measurable_fst
    have supp (y : P × ℕ) :
        ∃ f : ℕ → ℕ, (∀ i, guard y (f i)) ∧ ∀ i j, i ≠ j → ¬ Y y (f i) (f j) := by
      obtain ⟨f,hd,hf⟩ := M.under y.1 r p E (B.rep y.1 y.2)
      refine ⟨f,fun n => ?_,hf⟩
      change oldVertex S raw p.rank.val y.1 (p.parent (f n)) (B.rep y.1 y.2)
      rw [hd]
      exact (oldVertex_equiv S raw hc _ _).refl _
    let G := representativeBank Y guard (fun y => oldVertex_equiv S raw hc r y.1) mg mY supp
    let f (x : P) (i : ℕ) := G.rep (x,p.parent i) ((NA S).slot r i)
    have guardF (x : P) (i : ℕ) :
        oldVertex S raw p.rank.val x (p.parent (f x i)) (B.rep x (p.parent i)) :=
      G.included (x,p.parent i) _
    have unique (x : P) (i j : ℕ) (h : oldVertex S raw r x (f x i) (f x j)) : i=j := by
      have E0 := oldVertex_equiv S raw hc p.rank.val x
      have he := oldVertex_parent S raw r p E x _ _ h
      have hp := B.unique x _ _ (E0.trans (E0.symm (guardF x i)) (E0.trans he (guardF x j)))
      apply address_slot_unique S r i j
      · rw [parentRef_of_parent S E, parentRef_of_parent S E,hp]
      · apply G.unique (x,p.parent j) _ _
        change oldVertex S raw r x (G.rep (x,p.parent j) ((NA S).slot r i)) (f x j)
        rw [← hp]
        exact h
    have cover (x : P) (i : ℕ) : ∃ j, oldVertex S raw r x i (f x j) := by
      obtain ⟨k,hk⟩ := B.exhaustive x (p.parent i)
      obtain ⟨n,hn⟩ := G.exhaustive (x,k) i hk
      obtain ⟨j,hj,hs⟩ := (NA S).under r p E k n
      rw [parentRef_of_parent S E] at hs
      have hpar : p.parent j = k := congrArg Prod.snd (Option.some.inj hs)
      refine ⟨j,?_⟩
      change oldVertex S raw r x i (G.rep (x,p.parent j) ((NA S).slot r j))
      rw [hpar,hj]
      exact hn
    refine ⟨⟨f,fun i => (G.measurable _).comp (measurable_id.prodMk measurable_const),
      unique,cover⟩,?_⟩
    intro p' e x i
    have hp := Option.some.inj (E.symm.trans e)
    subst p'
    exact guardF x i

theorem stageWF : WellFounded (fun r d : Rank a => r.val < d.val) :=
  InvImage.wf Subtype.val wellFounded_lt

def allRepresentativeStages (mr : Measurable raw) (hc : Countable (Iio a))
    (M : RawMarkerSupply S raw) : ∀ r, StageRead S raw r :=
  stageWF.fix (fun r older => (makeStage S raw mr hc M r older).val)

theorem allRepresentativeStages_parent (mr : Measurable raw) (hc : Countable (Iio a))
    (M : RawMarkerSupply S raw) (r : Rank a) :
    ParentFits S raw r (fun d _ => allRepresentativeStages S raw mr hc M d)
      (allRepresentativeStages S raw mr hc M r) := by
  have e : allRepresentativeStages S raw mr hc M r =
      (makeStage S raw mr hc M r (fun d _ => allRepresentativeStages S raw mr hc M d)).val := by
    conv_lhs => unfold allRepresentativeStages; rw [WellFounded.fix_eq]
    rfl
  rw [e]
  exact (makeStage S raw mr hc M r _).property

end
end InvariantsUniversality.NormalizeSemanticRoster

#print axioms InvariantsUniversality.NormalizeSemanticRoster.allRepresentativeStages
#print axioms InvariantsUniversality.NormalizeSemanticRoster.allRepresentativeStages_parent

open Set Function Topology TopologicalSpace Filter Ordinal Order MeasureTheory
open InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.NormalizeSemanticRoster
universe u v
noncomputable section

variable {P : Type v} [MeasurableSpace P] {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (raw : P → Diagram (ND S))
    (mr : Measurable raw) (hc : Countable (Iio a)) (M : RawMarkerSupply S raw)

abbrev RS := allRepresentativeStages S raw mr hc M

def classIndex (r : Rank a) (x : P) (i : ℕ) : ℕ :=
  ((RS S raw mr hc M r).exhaustive x i).choose

theorem classIndex_matches (r : Rank a) (x : P) (i : ℕ) :
    oldVertex S raw r x i
      ((RS S raw mr hc M r).rep x (classIndex S raw mr hc M r x i)) :=
  ((RS S raw mr hc M r).exhaustive x i).choose_spec

theorem classIndex_exact (r : Rank a) (x : P) (i j : ℕ) :
    classIndex S raw mr hc M r x i = j ↔
      oldVertex S raw r x i ((RS S raw mr hc M r).rep x j) := by
  constructor
  · intro h
    rw [← h]
    exact classIndex_matches S raw mr hc M r x i
  · intro h
    let E := oldVertex_equiv S raw hc r x
    exact (RS S raw mr hc M r).unique x _ _ (E.trans
      (E.symm (classIndex_matches S raw mr hc M r x i)) h)

theorem measurable_classIndex (r : Rank a) (i : P → ℕ) (mi : Measurable i) :
    Measurable (fun x => classIndex S raw mr hc M r x (i x)) := by
  apply measurable_to_countable'
  intro k
  have h (j : ℕ) : MeasurableSet {x | oldVertex S raw r x j ((RS S raw mr hc M r).rep x k)} :=
    measurableSet_variableIndex (oldVertex_measurable S raw mr hc r j)
      ((RS S raw mr hc M r).measurable k)
  have he : (fun x => classIndex S raw mr hc M r x (i x)) ⁻¹' {k} =
      {x | oldVertex S raw r x (i x) ((RS S raw mr hc M r).rep x k)} := by
    ext x
    exact classIndex_exact S raw mr hc M r x (i x) k
  rw [he]
  exact measurableSet_variableIndex h mi

theorem classIndex_parent (r : Rank a) (p : ParentSpec r)
    (e : parentSpec ((ND S).shape r) = some p) (x : P) (i : ℕ) :
    p.parent (classIndex S raw mr hc M r x i) =
      classIndex S raw mr hc M p.rank.val x (p.parent i) := by
  symm
  apply (classIndex_exact S raw mr hc M p.rank.val x _ _).2
  exact (oldVertex_equiv S raw hc p.rank.val x).trans
    (oldVertex_parent S raw r p e x _ _ (classIndex_matches S raw mr hc M r x i))
    (allRepresentativeStages_parent S raw mr hc M r p e x (classIndex S raw mr hc M r x i))

def remapAddress (r : Rank a) (l : ℕ → Before r)
    (c : ∀ n, (Fin (n+1) → ℕ) ≃ ℕ) (x : P) (old : ℕ → ℕ) (n : ℕ) : ℕ :=
  (c n).symm (classIndex S raw mr hc M (l n).val x (prefixRead n (c n) old)) (Fin.last n)

theorem remapAddress_reads (r : Rank a) (hl : IsSuccLimit r.val) (l : ℕ → Before r)
    (c : ∀ n, (Fin (n+1) → ℕ) ≃ ℕ) (h : (ND S).shape r = .limit hl l c)
    (x : P) (old : ℕ → ℕ) (n : ℕ) :
    prefixRead n (c n) (remapAddress S raw mr hc M r l c x old) =
      classIndex S raw mr hc M (l n).val x (prefixRead n (c n) old) := by
  have H (n : ℕ) :
      pathPrefix (n+1) (remapAddress S raw mr hc M r l c x old) =
        (c n).symm (classIndex S raw mr hc M (l n).val x (prefixRead n (c n) old)) := by
    induction n with
    | zero =>
      funext i
      exact Fin.lastCases rfl (fun j => Fin.elim0 j) i
    | succ n ih =>
      obtain ⟨hn,hn'⟩ := (printedDiagramAddressData S).limitLater r hl l c h n
      let p : ParentSpec (l (n+1)).val :=
        ⟨⟨(l n).val,hn⟩,fun i => c n (Fin.init ((c (n+1)).symm i))⟩
      have e := (printedDiagramAddressData S).nodeParent (l (n+1)).val
      change parentSpec ((ND S).shape (l (n+1)).val) = (scheduleNode S (l (n+1)).val).parent at e
      change scheduleNode S (l (n+1)).val = _ at hn'
      rw [hn'] at e
      have ep : parentSpec ((ND S).shape (l (n+1)).val) = some p := e
      have oldParent : p.parent (prefixRead (n+1) (c (n+1)) old) =
          prefixRead n (c n) old := by
        change c n (Fin.init ((c (n+1)).symm ((c (n+1)) (fun i => old i.val)))) =
          c n (fun i => old i.val)
        rw [Equiv.symm_apply_apply]
        rfl
      have par := classIndex_parent S raw mr hc M (l (n+1)).val p ep x
        (prefixRead (n+1) (c (n+1)) old)
      change c n (Fin.init ((c (n+1)).symm
        (classIndex S raw mr hc M (l (n+1)).val x (prefixRead (n+1) (c (n+1)) old)))) =
        classIndex S raw mr hc M (l n).val x (p.parent (prefixRead (n+1) (c (n+1)) old)) at par
      rw [oldParent] at par
      have par' := congrArg (c n).symm par
      rw [Equiv.symm_apply_apply] at par'
      rw [pathPrefix_snoc (n+1),ih,← par']
      exact Fin.snoc_init_self _
  change c n (pathPrefix (n+1) (remapAddress S raw mr hc M r l c x old)) = _
  rw [H n,Equiv.apply_symm_apply]

theorem measurable_remapAddress (r : Rank a) (l : ℕ → Before r)
    (c : ∀ n, (Fin (n+1) → ℕ) ≃ ℕ) {old : P → ℕ → ℕ} (mOld : Measurable old) :
    Measurable (fun x => remapAddress S raw mr hc M r l c x (old x)) := by
  apply measurable_pi_iff.2
  intro n
  exact (measurable_of_countable (fun j : ℕ => (c n).symm j (Fin.last n))).comp
    (measurable_classIndex S raw mr hc M (l n).val _
      ((prefixRead_measurable n (c n)).comp mOld))

end
end InvariantsUniversality.NormalizeSemanticRoster

#print axioms InvariantsUniversality.NormalizeSemanticRoster.classIndex_parent
#print axioms InvariantsUniversality.NormalizeSemanticRoster.remapAddress_reads

open Set Function Topology TopologicalSpace Filter Ordinal Order MeasureTheory
open InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.NormalizeSemanticRoster
universe u v
noncomputable section

variable {P : Type v} [MeasurableSpace P] {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (raw : P → Diagram (ND S))
    (mr : Measurable raw) (hc : Countable (Iio a)) (M : RawMarkerSupply S raw)

def normalizedEntry (r : Rank a) (s : Shape r) (hs : (ND S).shape r = s)
    (x : P) (b : s.Entry) : s.Entry :=
  match s with
  | .base _ => b
  | .successor p _ _ =>
    compressedBits (oldVertex S raw p.val x) ((RS S raw mr hc M p.val).rep x) b
  | .limit _ l c => remapAddress S raw mr hc M r l c x b

theorem measurable_normalizedEntry (r : Rank a) (s : Shape r) (hs : (ND S).shape r = s)
    {b : P → s.Entry} (mb : Measurable b) :
    Measurable (fun x => normalizedEntry S raw mr hc M r s hs x (b x)) := by
  cases s with
  | base => exact mb
  | successor p e parent =>
    exact measurable_compressedBits (oldVertex S raw p.val) ((RS S raw mr hc M p.val).rep)
      b (oldVertex_measurable S raw mr hc p.val) (RS S raw mr hc M p.val).measurable
      (fun i => (measurable_pi_apply i).comp mb)
  | limit hl l c => exact measurable_remapAddress S raw mr hc M r l c mb

def normalize (x : P) : Diagram (ND S) :=
  fun r i => normalizedEntry S raw mr hc M r ((ND S).shape r) rfl x
    (raw x r ((RS S raw mr hc M r).rep x i))

theorem measurable_normalize : Measurable (normalize S raw mr hc M) := by
  apply measurable_pi_iff.2
  intro r
  apply measurable_pi_iff.2
  intro j
  apply measurable_normalizedEntry
  apply measurable_variableIndex
  · intro i
    exact (measurable_pi_apply i).comp ((measurable_pi_apply r).comp mr)
  · exact (RS S raw mr hc M r).measurable j

theorem normalizedEntry_compare (r : Rank a) (s : Shape r) (hs : (ND S).shape r = s)
    (x : P) (b c : s.Entry) (i j : ℕ)
    (hp : ParentFits S raw r (fun d _ => RS S raw mr hc M d) (RS S raw mr hc M r)) :
    shapeEq s (fun p i j => oldVertex S raw p.val x i ((RS S raw mr hc M p.val).rep x j))
      b (normalizedEntry S raw mr hc M r s hs x c) i j ↔
    shapeEq s (fun p => oldVertex S raw p.val x) b c i ((RS S raw mr hc M r).rep x j) := by
  cases s with
  | base => rfl
  | successor p e parent =>
    change (neighborEq _ b (compressedBits (oldVertex S raw p.val x)
      ((RS S raw mr hc M p.val).rep x) c) ∧ parentEq _ parent i j) ↔
        (neighborEq _ b c ∧ parentEq _ parent i ((RS S raw mr hc M r).rep x j))
    apply and_congr (neighborEq_compress_right (oldVertex_equiv S raw hc p.val x) _
      ((RS S raw mr hc M p.val).exhaustive x) b c)
    cases parent with
    | none => exact Iff.rfl
    | some q =>
      have he : parentSpec ((ND S).shape r) = some q := by rw [hs]; rfl
      have h := hp q he x j
      let E := oldVertex_equiv S raw hc q.rank.val x
      exact ⟨fun hh => E.trans hh (E.symm h),fun hh => E.trans hh h⟩
  | limit hl l C =>
    apply forall_congr'
    intro n
    change oldVertex S raw (l n).val x (prefixRead n (C n) b)
        ((RS S raw mr hc M (l n).val).rep x (prefixRead n (C n)
          (remapAddress S raw mr hc M r l C x c))) ↔
      oldVertex S raw (l n).val x (prefixRead n (C n) b) (prefixRead n (C n) c)
    rw [remapAddress_reads S raw mr hc M r hl l C hs]
    have h := classIndex_matches S raw mr hc M (l n).val x (prefixRead n (C n) c)
    let E := oldVertex_equiv S raw hc (l n).val x
    exact ⟨fun h' => E.trans h' (E.symm h),fun h' => E.trans h' h⟩

theorem normalize_vertex (x : P) (r : Rank a) (i j : ℕ) :
    vertexEq (ND S) (raw x) (normalize S raw mr hc M x) r i j ↔
      oldVertex S raw r x i ((RS S raw mr hc M r).rep x j) := by
  let wf : WellFounded (fun r d : Rank a => r.val < d.val) := stageWF
  induction r using wf.induction generalizing i j with
  | h r ih =>
    rw [vertexEq_unfold]
    change shapeEq ((ND S).shape r)
      (fun q => vertexEq (ND S) (raw x) (normalize S raw mr hc M x) q.val)
      (raw x r i) (normalize S raw mr hc M x r j) i j ↔ _
    have he : (fun q : Before r => vertexEq (ND S) (raw x) (normalize S raw mr hc M x) q.val) =
        (fun q i j => oldVertex S raw q.val x i ((RS S raw mr hc M q.val).rep x j)) := by
      funext q i j
      exact propext (ih q.val q.property i j)
    rw [he]
    change shapeEq ((ND S).shape r) _
        (raw x r i) (normalizedEntry S raw mr hc M r _ rfl x
          (raw x r ((RS S raw mr hc M r).rep x j))) i j ↔ _
    exact (normalizedEntry_compare S raw mr hc M r _ rfl x _ _ i j
      (allRepresentativeStages_parent S raw mr hc M r)).trans
      (vertexEq_unfold (ND S) (raw x) (raw x) r i ((RS S raw mr hc M r).rep x j)).symm

theorem normalize_semanticInjective (x : P) :
    normalize S raw mr hc M x ∈ SmoothDiagramAction.semanticInjectiveSet (ND S) := by
  intro r _ i j h
  let E := (readsFullVertex L hc (ND S) r).equivalence
  let f := (RS S raw mr hc M r).rep x
  have hi : VertexComparison (ND S) id r (raw x,f i) (normalize S raw mr hc M x,i) :=
    (normalize_vertex S raw mr hc M x r (f i) i).2 ((oldVertex_equiv S raw hc r x).refl _)
  have hj : VertexComparison (ND S) id r (raw x,f j) (normalize S raw mr hc M x,j) :=
    (normalize_vertex S raw mr hc M x r (f j) j).2 ((oldVertex_equiv S raw hc r x).refl _)
  have h' : VertexComparison (ND S) id r (normalize S raw mr hc M x,i)
      (normalize S raw mr hc M x,j) := h
  exact (RS S raw mr hc M r).unique x _ _ (E.trans (E.trans hi h') (E.symm hj))

theorem normalize_prefix_matches (x : P) :
    Prefix (ND S) a (raw x) (normalize S raw mr hc M x) := by
  intro r _
  constructor
  · intro i
    obtain ⟨j,hj⟩ := (RS S raw mr hc M r).exhaustive x i
    exact ⟨j,(normalize_vertex S raw mr hc M x r i j).2 hj⟩
  · intro j
    refine ⟨(RS S raw mr hc M r).rep x j,(normalize_vertex S raw mr hc M x r _ j).2 ?_⟩
    exact (oldVertex_equiv S raw hc _ _).refl _

end

theorem exact_injective_jump_base {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (ha : 0 < a) (hc : Countable (Iio a)) :
    ∃ e : (FS L a).carrier → SmoothDiagramAction.RealizedInjectiveDiagram S, Measurable e ∧
      ∀ p q, (FS L a).rel p q ↔ Prefix (ND S) a (e p).val (e q).val := by
  let raw : (FS L a).carrier → Diagram (ND S) := encodeDiagrams L (ND S) (NA S)
  have mr : Measurable raw := encodeDiagrams_measurable L _ _
  let M : RawMarkerSupply S raw := encoded_marker_supply S
  let n := normalize S raw mr hc M
  let e (p : (FS L a).carrier) : SmoothDiagramAction.RealizedInjectiveDiagram S :=
    ⟨n p,normalize_semanticInjective S raw mr hc M p⟩
  refine ⟨e,(measurable_normalize S raw mr hc M).subtype_mk,fun p q => ?_⟩
  let E := prefixEquivalence L hc (ND S) a
  have hp := normalize_prefix_matches S raw mr hc M p
  have hq := normalize_prefix_matches S raw mr hc M q
  have H := ((bankPrefix_top ha p q).symm).trans
    (encodePreservesPrefix L hc (ND S) (NA S) (printedDiagramAlign S) a le_rfl le_rfl p q)
  exact H.trans ⟨fun h => E.trans (E.symm hp) (E.trans h hq),
    fun h => E.trans hp (E.trans h (E.symm hq))⟩

end InvariantsUniversality.NormalizeSemanticRoster

#print axioms InvariantsUniversality.NormalizeSemanticRoster.normalize_vertex
#print axioms InvariantsUniversality.NormalizeSemanticRoster.exact_injective_jump_base

open Set Function Topology TopologicalSpace Filter Ordinal Order MeasureTheory
open InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.SmoothDiagramAction
open InvariantsUniversality.PolishPermutation
universe u

section
local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group

variable {a : Ordinal.{u}} (D : DiagramSpec a)

/-- The chosen list of target slots is a finite union of initial
segments of the rankwise rosters. It gives a cofinal basis of
the finite assignment cylinders in the printed proof. -/
structure RosterHead (a : Ordinal.{u}) where
  ranks : Finset (Rank a)
  width : ranks → ℕ

abbrev HeadValues (H : RosterHead a) := (r : H.ranks) → Fin (H.width r) → ℕ

theorem countable_rosterHead [Countable (Rank a)] : Countable (RosterHead a) := by
  let f (H : RosterHead a) : Σ r : Finset (Rank a), (r → ℕ) := ⟨H.ranks,H.width⟩
  exact Function.Injective.countable (f := f) (by
    rintro ⟨r,w⟩ ⟨r',w'⟩ hh
    cases hh
    rfl)

theorem countable_headValues (H : RosterHead a) : Countable (HeadValues H) := inferInstance

def rosterHeadCylinder (H : RosterHead a) (v : HeadValues H) :
    Set (parentSubgroup D) :=
  {g | ∀ (r : H.ranks) (i : Fin (H.width r)), g.val r.val (v r i) = (i : ℕ)}

theorem isOpen_rosterHeadCylinder (H : RosterHead a) (v : HeadValues H) :
    IsOpen (rosterHeadCylinder D H v) := by
  have he : rosterHeadCylinder D H v =
      ⋂ r : H.ranks, (fun g : parentSubgroup D => g.val r.val) ⁻¹' tupleCylinder (v r) := by
    ext g
    rw [mem_iInter]
    rfl
  rw [he]
  exact isOpen_iInter_of_finite fun r =>
    (isOpen_tupleCylinder (v r)).preimage ((continuous_apply r.val).comp continuous_subtype_val)

theorem rosterHeadCylinder_basis :
    IsTopologicalBasis {U : Set (parentSubgroup D) |
      ∃ (H : RosterHead a) (v : HeadValues H), U = rosterHeadCylinder D H v} := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro U ⟨H,v,rfl⟩
    exact isOpen_rosterHeadCylinder D H v
  · intro g U hg oU
    obtain ⟨V,oV,rfl⟩ := IsInducing.subtypeVal.isOpen_iff.1 oU
    have hg' : g.val ∈ V := hg
    obtain ⟨A,AA,ha⟩ := (isTopologicalBasis_pi (fun _ : Rank a => tupleCylinder_basis)).mem_nhds_iff.1
      (oV.mem_nhds hg')
    obtain ⟨O,R,hOR,rfl⟩ := AA
    classical
    have chooseWord (r : R) : ∃ (n : ℕ) (v : Fin n → ℕ), O r.val = tupleCylinder v := hOR r.val r.property
    choose n v hv using chooseWord
    let H : RosterHead a := ⟨R,n⟩
    refine ⟨rosterHeadCylinder D H v,⟨H,v,rfl⟩,?_,?_⟩
    · intro r
      change g.val r.val ∈ tupleCylinder (v r)
      rw [← hv r]
      exact ha.1 r.val r.property
    · intro t ht
      apply ha.2
      intro r hr
      rw [hv ⟨r,hr⟩]
      exact ht ⟨r,hr⟩

def translateHeadValues (s : parentSubgroup D) (H : RosterHead a) (v : HeadValues H) :
    HeadValues H := fun r i => (s.val r.val).symm (v r i)

theorem rosterHeadCylinder_right (s g : parentSubgroup D) (H : RosterHead a) (v : HeadValues H) :
    g ∈ rosterHeadCylinder D H v ↔
      g*s ∈ rosterHeadCylinder D H (translateHeadValues D s H v) := by
  change (∀ r i, g.val r.val (v r i) = (i : ℕ)) ↔
    (∀ r i, g.val r.val (s.val r.val ((s.val r.val).symm (v r i))) = (i : ℕ))
  simp only [Equiv.apply_symm_apply]

theorem finite_head_cap (ha : 0 < a) (H : RosterHead a) :
    ∃ b < a, ∀ r : H.ranks, r.val.val ≤ b := by
  classical
  suffices hs : ∀ R : Finset (Rank a), ∃ b < a, ∀ r ∈ R, r.val ≤ b by
    obtain ⟨b,hb,h⟩ := hs H.ranks
    exact ⟨b,hb,fun r => h _ r.property⟩
  intro R
  induction R using Finset.induction_on with
  | empty => exact ⟨0,ha,by simp⟩
  | @insert r R hr ih =>
    obtain ⟨b,hb,h⟩ := ih
    refine ⟨max r.val b,max_lt r.property hb,?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with e | e
    · subst x
      exact le_max_left _ _
    · exact (h x e).trans (le_max_right _ _)

end
end InvariantsUniversality.SmoothDiagramAction

#print axioms InvariantsUniversality.SmoothDiagramAction.rosterHeadCylinder_basis
#print axioms InvariantsUniversality.SmoothDiagramAction.finite_head_cap

open Set Function Topology TopologicalSpace Filter Ordinal Order MeasureTheory
open InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.SmoothDiagramAction
universe u

section
variable {a : Ordinal.{u}} {L : LadderSystem.{u}}
  (S : PrintedSchedule L a) (H : RosterHead a)

local instance : MeasurableSpace (HeadValues H) := ⊤
local instance : DiscreteMeasurableSpace (HeadValues H) := ⟨fun _ => trivial⟩

def sameHeadValue (p q : RealizedInjectiveDiagram S × HeadValues H) : Prop :=
  ∀ (r : H.ranks) (i : Fin (H.width r)),
    vertexEq (printedDiagramSpec S) p.1.val q.1.val r.val (p.2 r i) (q.2 r i)

/-- Reading a finite addressed tuple costs its largest actual rank,
including if that rank is a limit. No coding of a countable raw
prefix at the rank of one of its vertices is used. -/
theorem readsHeadAtBound (hc : Countable (Iio a)) (b : Ordinal.{u})
    (hb : b ≤ a) (cap : ∀ r : H.ranks, r.val.val ≤ b) :
    Reads (sameHeadValue S H) (FS L b) := by
  classical
  let J := Σ r : H.ranks, Fin (H.width r)
  let : Countable J := inferInstance
  by_cases h : Nonempty J
  · let : Nonempty J := h
    obtain ⟨j, hj⟩ := exists_surjective_nat J
    let R (k : ℕ) (p q : RealizedInjectiveDiagram S × HeadValues H) :=
      vertexEq (printedDiagramSpec S) p.1.val q.1.val (j k).1.val
        (p.2 (j k).1 (j k).2) (q.2 (j k).1 (j k).2)
    let F (k : ℕ) := FS L (j k).1.val.val
    have hf (k : ℕ) : Reads (R k) (F k) := by
      let fn (p : RealizedInjectiveDiagram S × HeadValues H) :=
        (p.1.val,p.2 (j k).1 (j k).2)
      have m₂ : Measurable (fun v : HeadValues H => v (j k).1 (j k).2) :=
        fun _ _ => trivial
      have mF : Measurable fn := (measurable_subtype_coe.comp measurable_fst).prodMk
        (m₂.comp measurable_snd)
      exact (readsFullVertex L hc (printedDiagramSpec S) (j k).1.val).comp fn mF
    have hb' := countableOrdinalDown hc hb
    have H := (readsProduct R F hf).trans
      (product_into_fs L b hb' (fun k => (j k).1.val.val) (fun k => cap (j k).1))
    apply H.congr
    intro p q
    constructor
    · intro hh r i
      obtain ⟨k,hk⟩ := hj ⟨r,i⟩
      have he := hh k
      change vertexEq _ _ _ (j k).1.val (p.2 (j k).1 (j k).2) (q.2 (j k).1 (j k).2) at he
      rw [hk] at he
      exact he
    · intro hh k
      exact hh (j k).1 (j k).2
  · refine ⟨fun _ => (FS L b).point,measurable_const,fun p q => ?_⟩
    exact ⟨fun _ => (FS L b).equiv.refl _,fun _ r i => (h ⟨⟨r,i⟩⟩).elim⟩

end

end InvariantsUniversality.SmoothDiagramAction

#print axioms InvariantsUniversality.SmoothDiagramAction.readsHeadAtBound

open Set Function Topology TopologicalSpace Filter Ordinal Order MeasureTheory
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.SmoothEnvelope

namespace InvariantsUniversality.SmoothDiagramAction
open InvariantsUniversality.PolishPermutation
universe u

section
local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group
local instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
noncomputable abbrev Motion := parentSubgroup (printedDiagramSpec S)
variable [Countable (Rank a)]

theorem sameHeadValue_translate (s : Motion S) (x : RealizedInjectiveDiagram S)
    (H : RosterHead a) (w : HeadValues H) :
    sameHeadValue S H (x,translateHeadValues (printedDiagramSpec S) s H w) (s • x,w) := by
  intro r i
  set G := subgroupReindexing S s
  have h := G.matchVertex x.val r.val ((G.perm r.val).symm (w r i))
  rw [Equiv.apply_symm_apply] at h
  exact h

theorem sameHeadValue_unique_left (hc : Countable (Iio a)) (s : Motion S)
    (x : RealizedInjectiveDiagram S) (H : RosterHead a) (v w : HeadValues H)
    (h : sameHeadValue S H (x,v) (s • x,w)) :
    v = translateHeadValues (printedDiagramSpec S) s H w := by
  funext r i
  exact crossVertex_uniqueLeft L hc
    (x.property r.val r.val.property)
    (h r i) (sameHeadValue_translate S s x H w r i)

variable (m : ProfileMetric (Motion S))

def rosterHit (H : RosterHead a) (k : ℕ) (r : ℚ) (f : ProfileArray m) (v : HeadValues H) : Prop :=
  ∃ g : Motion S, g ∈ rosterHeadCylinder (printedDiagramSpec S) H v ∧
    ((f k).val g).val < (r : ℝ)

theorem rosterHit_translate (s : Motion S) (H : RosterHead a)
    (k : ℕ) (r : ℚ) (f : ProfileArray m) (v : HeadValues H) :
    rosterHit S m H k r (moveProfile m s f) v ↔
      rosterHit S m H k r f (translateHeadValues (printedDiagramSpec S) s H v) := by
  constructor
  · rintro ⟨g,hg,hv⟩
    exact ⟨g*s,(rosterHeadCylinder_right _ s g H v).1 hg,hv⟩
  · rintro ⟨g,hg,hv⟩
    refine ⟨g*s⁻¹,(rosterHeadCylinder_right _ s (g*s⁻¹) H v).2 ?_,?_⟩
    · simpa only [inv_mul_cancel_right] using hg
    · change ((f k).val (g*s⁻¹*s)).val < (r : ℝ)
      simpa only [inv_mul_cancel_right] using hv

theorem rosterHit_recover (f f' : ProfileArray m)
    (H : ∀ (R : RosterHead a) (k : ℕ) (r : ℚ) (v : HeadValues R),
      rosterHit S m R k r f v ↔ rosterHit S m R k r f' v) : f = f' := by
  have noLess (f f' : ProfileArray m)
      (he : ∀ (R : RosterHead a) k r (v : HeadValues R),
        rosterHit S m R k r f v ↔ rosterHit S m R k r f' v)
      (k : ℕ) (g : Motion S) : ¬ ((f k).val g).val < ((f' k).val g).val := by
    intro bad
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn bad
    let W : Set (Motion S) := {t | ((f k).val t).val < (q : ℝ) ∧ (q : ℝ) < ((f' k).val t).val}
    have oW : IsOpen W :=
      (isOpen_lt (continuous_lipschitzProfile_value m.ball _) continuous_const).inter
        (isOpen_lt continuous_const (continuous_lipschitzProfile_value m.ball _))
    obtain ⟨U,⟨R,v,rfl⟩,hg,hW⟩ :=
      (rosterHeadCylinder_basis (printedDiagramSpec S)).mem_nhds_iff.1 (oW.mem_nhds ⟨hq,hq'⟩)
    obtain ⟨t,ht,ht'⟩ := (he R k q v).1 ⟨g,hg,hq⟩
    exact (not_lt_of_ge (hW ht).2.le) ht'
  funext k
  apply Subtype.ext
  funext t
  apply Subtype.ext
  exact le_antisymm (le_of_not_gt (noLess f' f (fun R k r v => (H R k r v).symm) k t))
    (le_of_not_gt (noLess f f' H k t))

theorem measurableSet_rosterHit (hc : Countable (Iio a)) (H : RosterHead a)
    (k : ℕ) (r : ℚ) (v : HeadValues H)
    [MeasurableSpace (LipschitzProfile m.d)] [BorelSpace (LipschitzProfile m.d)] :
    MeasurableSet {f : ProfileArray m | rosterHit S m H k r f v} := by
  have : Countable (Rank a) := hc
  let : PolishSpace (Motion S) := parentSubgroup_polish (printedDiagramSpec S)
  obtain ⟨b,hb⟩ := exists_dense_seq (Motion S)
  let U := rosterHeadCylinder (printedDiagramSpec S) H v
  let I := {j : ℕ // b j ∈ U}
  have he : {f : ProfileArray m | rosterHit S m H k r f v} =
      ⋃ j : I, {f : ProfileArray m | ((f k).val (b j.val)).val < (r : ℝ)} := by
    ext f
    rw [mem_iUnion]
    constructor
    · rintro ⟨g,hg,hgf⟩
      let V : Set (Motion S) := {t | ((f k).val t).val < (r : ℝ)}
      have oV : IsOpen V := isOpen_lt (continuous_lipschitzProfile_value m.ball _) continuous_const
      obtain ⟨j,hj⟩ := hb.exists_mem_open
        ((isOpen_rosterHeadCylinder _ H v).inter oV) ⟨g,hg,hgf⟩
      exact ⟨⟨j,hj.1⟩,hj.2⟩
    · rintro ⟨j,hj⟩
      exact ⟨b j.val,j.property,hj⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro j
  have cEval : Continuous (fun f : LipschitzProfile m.d => (f.val (b j.val)).val) :=
    continuous_subtype_val.comp ((continuous_apply (b j.val)).comp continuous_subtype_val)
  exact measurableSet_lt (cEval.measurable.comp (measurable_pi_apply k)) measurable_const

end
end InvariantsUniversality.SmoothDiagramAction

#print axioms InvariantsUniversality.SmoothDiagramAction.sameHeadValue_unique_left
#print axioms InvariantsUniversality.SmoothDiagramAction.rosterHit_recover
#print axioms InvariantsUniversality.SmoothDiagramAction.measurableSet_rosterHit

open Set Function Topology TopologicalSpace Filter Ordinal Order MeasureTheory
open InvariantsUniversality.Chapter4.Interval InvariantsUniversality.SmoothEnvelope

namespace InvariantsUniversality.SmoothDiagramAction
open InvariantsUniversality.PolishPermutation
universe u w

section
local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group
local instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
variable [Countable (Rank a)]

noncomputable def enumHead (H : RosterHead a) : ℕ → HeadValues H :=
  let _ := countable_headValues H
  let _ : Nonempty (HeadValues H) := ⟨fun _ _ => 0⟩
  (exists_surjective_nat (HeadValues H)).choose

theorem enumHead_surjective (H : RosterHead a) : Surjective (enumHead H) :=
  (exists_surjective_nat (HeadValues H)).choose_spec

variable (m : ProfileMetric (Motion S)) [MeasurableSpace (LipschitzProfile m.d)]

abbrev DiagramProfile := ProfileEnvelope (X := RealizedInjectiveDiagram S) m

def profileRowKeyRel (H : RosterHead a)
    (p q : DiagramProfile S m × ℕ) : Prop :=
  sameHeadValue S H (p.1.val.1,enumHead H p.2) (q.1.val.1,enumHead H q.2)

noncomputable def profileRowBit (H : RosterHead a) (k : ℕ) (r : ℚ)
    (p : DiagramProfile S m) (n : ℕ) : Bool :=
  @decide (rosterHit S m H k r p.val.2 (enumHead H n)) (Classical.propDecidable _)

omit [MeasurableSpace (LipschitzProfile m.d)] in
theorem profileRowBit_true (H : RosterHead a) (k : ℕ) (r : ℚ)
    (p : DiagramProfile S m) (n : ℕ) :
    profileRowBit S m H k r p n = true ↔ rosterHit S m H k r p.val.2 (enumHead H n) := by
  simp only [profileRowBit,decide_eq_true_eq]

def profileRowTable (H : RosterHead a) (k : ℕ) (r : ℚ) : DiagramProfile S m → DiagramProfile S m → Prop :=
  RowEq (profileRowKeyRel S m H) (profileRowBit S m H k r)

theorem profileRowTable_reads (ha : 0 < a) (hc : Countable (Iio a))
    [BorelSpace (LipschitzProfile m.d)] (H : RosterHead a) (k : ℕ) (r : ℚ) :
    Reads (profileRowTable S m H k r) (FS L a) := by
  obtain ⟨b,hb,hCap⟩ := finite_head_cap ha H
  let : MeasurableSpace (HeadValues H) := ⊤
  let : DiscreteMeasurableSpace (HeadValues H) := ⟨fun _ => trivial⟩
  let f (p : DiagramProfile S m × ℕ) : RealizedInjectiveDiagram S × HeadValues H :=
    (p.1.val.1,enumHead H p.2)
  have mf : Measurable f := (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
    ((show Measurable (enumHead H) from fun _ _ => trivial).comp measurable_snd)
  have hKey : Reads (profileRowKeyRel S m H) (FS L b) :=
    (readsHeadAtBound S H hc b hb.le hCap).comp f mf
  have hBit (n : ℕ) : Measurable (fun x => profileRowBit S m H k r x n) := by
    apply measurable_to_bool
    have mR := measurableSet_rosterHit S m hc H k r (enumHead H n)
    have he : (fun x => profileRowBit S m H k r x n) ⁻¹' {true} =
        (fun p : DiagramProfile S m => p.val.2) ⁻¹'
          {f : ProfileArray m | rosterHit S m H k r f (enumHead H n)} := by
      ext x
      exact profileRowBit_true S m H k r x n
    rw [he]
    exact mR.preimage (measurable_snd.comp measurable_subtype_coe)
  have rd : Reads (profileRowTable S m H k r) (Jump (FS L b)) :=
    readsRow (fsTags L b) hKey _ hBit
  have Hs : b+1 ≤ a := by
    simpa only [Order.succ_eq_add_one] using Order.succ_le_of_lt hb
  have rLift := fsMono L a hc (b+1) Hs
  rw [fs_add_one] at rLift
  exact rd.trans rLift

omit [MeasurableSpace (LipschitzProfile m.d)] in
theorem all_profileRowTable_translate (s : Motion S) (p : DiagramProfile S m)
    (H : RosterHead a) (k : ℕ) (r : ℚ) :
    profileRowTable S m H k r p (s • p) := by
  have hit (i : ℕ) : profileRowBit S m H k r (s • p) i = true ↔
      rosterHit S m H k r p.val.2
        (translateHeadValues (printedDiagramSpec S) s H (enumHead H i)) :=
    (profileRowBit_true S m H k r _ _).trans (rosterHit_translate S m s H k r p.val.2 _)
  constructor
  · intro i hi
    let v' (d : H.ranks) (j : Fin (H.width d)) := s.val d.val (enumHead H i d j)
    obtain ⟨j,hj⟩ := enumHead_surjective H v'
    have hv : translateHeadValues (printedDiagramSpec S) s H (enumHead H j) = enumHead H i := by
      rw [hj]
      funext d q
      exact (s.val d.val).symm_apply_apply _
    refine ⟨j,(hit j).2 (hv.symm ▸ (profileRowBit_true S m H k r p i).1 hi),?_⟩
    change sameHeadValue S H (p.val.1,enumHead H i) (s • p.val.1,enumHead H j)
    rw [← hv]
    exact sameHeadValue_translate S s p.val.1 H (enumHead H j)
  · intro j hj
    obtain ⟨i,hi⟩ := enumHead_surjective H
      (translateHeadValues (printedDiagramSpec S) s H (enumHead H j))
    refine ⟨i,(profileRowBit_true S m H k r p i).2 (hi.symm ▸ (hit j).1 hj),?_⟩
    change sameHeadValue S H (p.val.1,enumHead H i) (s • p.val.1,enumHead H j)
    rw [hi]
    exact sameHeadValue_translate S s p.val.1 H (enumHead H j)

omit [MeasurableSpace (LipschitzProfile m.d)] in
theorem all_profileRowTable_recover (hc : Countable (Iio a)) (s : Motion S)
    (p q : DiagramProfile S m) (hs : s • p.val.1 = q.val.1)
    (H : ∀ R k r, profileRowTable S m R k r p q) : s • p = q := by
  apply Subtype.ext
  refine Prod.ext hs ?_
  change moveProfile m s p.val.2 = q.val.2
  apply rosterHit_recover S m
  intro R k r v
  rw [rosterHit_translate S m s]
  obtain ⟨i,hi⟩ := enumHead_surjective R
    (translateHeadValues (printedDiagramSpec S) s R v)
  obtain ⟨j,hj⟩ := enumHead_surjective R v
  have sem (i j : ℕ) (h : profileRowKeyRel S m R (p,i) (q,j)) :
      enumHead R i = translateHeadValues (printedDiagramSpec S) s R (enumHead R j) := by
    apply sameHeadValue_unique_left S hc s p.val.1 R
    rw [hs]
    exact h
  constructor
  · intro hh
    have hitI : profileRowBit S m R k r p i = true :=
      (profileRowBit_true S m R k r p i).2 (hi.symm ▸ hh)
    obtain ⟨j',hj',hk⟩ := (H R k r).1 i hitI
    have hh' := sem i j' hk
    rw [hi] at hh'
    have hv : v = enumHead R j' := by
      funext d l
      exact (s.val d.val).symm.injective (congrFun (congrFun hh' d) l)
    exact hv.symm ▸ (profileRowBit_true S m R k r q j').1 hj'
  · intro hh
    have hitJ : profileRowBit S m R k r q j = true :=
      (profileRowBit_true S m R k r q j).2 (hj.symm ▸ hh)
    obtain ⟨i',hi',hk⟩ := (H R k r).2 j hitJ
    have hp := (profileRowBit_true S m R k r p i').1 hi'
    exact (sem i' j hk).trans (congrArg (translateHeadValues _ s R) hj) ▸ hp

/-- Full ordinal bound for the envelope on the literal injective
rank-a diagrams: each table is stored at its own r+1≤a. -/
theorem diagramProfile_reduces_at_exact_rank (ha : 0 < a) (hc : Countable (Iio a))
    [BorelSpace (LipschitzProfile m.d)] :
    Reads (orbital (G := Motion S) (A := DiagramProfile S m)) (FS L a) := by
  let : Countable (Rank a) := hc
  let : Countable (RosterHead a) := countable_rosterHead
  let T := RosterHead a × ℕ × ℚ
  let base (p : DiagramProfile S m) : Diagram (printedDiagramSpec S) := p.val.1.val
  have mb : Measurable base := measurable_subtype_coe.comp (measurable_fst.comp measurable_subtype_coe)
  have baseRead : Reads (Prefix (printedDiagramSpec S) a) (FS L a) :=
    rawInitialDegreeUpper (L := L) hc (printedDiagramSpec S) a le_rfl ha
  have hBase := baseRead.comp base mb
  let R (j : T) := profileRowTable S m j.1 j.2.1 j.2.2
  have hR : ∀ j, Reads (R j) (FS L a) := fun j => profileRowTable_reads S m ha hc j.1 j.2.1 j.2.2
  have hTable := readsCountableSame (FS L a) (fsAbsorbs L a) R hR
  apply (readsPair _ (fsAbsorbs L a) _ _ hBase hTable).congr
  intro p q
  constructor
  · rintro ⟨hh,ht⟩
    obtain ⟨s,hs⟩ := (semanticDiagram_orbit_iff S p.val.1 q.val.1).2 hh
    exact ⟨s,all_profileRowTable_recover S m hc s p q hs (fun H k r => ht (H,k,r))⟩
  · rintro ⟨s,rfl⟩
    exact ⟨(semanticDiagram_orbit_iff S p.val.1 (s • p.val.1)).1 ⟨s,rfl⟩,
      fun j => all_profileRowTable_translate S m s p j.1 j.2.1 j.2.2⟩

end
end InvariantsUniversality.SmoothDiagramAction

#print axioms InvariantsUniversality.SmoothDiagramAction.diagramProfile_reduces_at_exact_rank

open Set Function Topology TopologicalSpace Filter Ordinal Order MeasureTheory
open InvariantsUniversality.Chapter4.Interval InvariantsUniversality.SmoothEnvelope
open InvariantsUniversality.AnchorLookup
namespace InvariantsUniversality.SmoothDiagramAction

open InvariantsUniversality.PolishPermutation NormalizeSemanticRoster
universe u w

section
variable {P : Type w} [MeasurableSpace P] [StandardBorelSpace P]
    (E : P → P → Prop) (eE : Equivalence E)
    (mE : MeasurableSet {p : P × P | E p.1 p.2})

include eE mE in
theorem equalityCantor_smooth_fibers (h : P → Cantor.carrier) (mh : Measurable h)
    (hh : ∀ p q, E p q → h p = h q)
    (hsm : FiberSmooth {y : Cantor.carrier × P | y.1 = h y.2} E) : Reads E Cantor := by
  let A : Set (Cantor.carrier × P) := {y | y.1 = h y.2}
  have mA : MeasurableSet A := measurableSet_eq_fun measurable_fst (mh.comp measurable_snd)
  obtain ⟨c,mc,hc⟩ := InvariantsUniversality.HKLEmbedding.exists_anchored_classifier_of_smooth_fibers mA E eE mE hsm
  let f (p : P) : A := ⟨(h p,p),rfl⟩
  have mf : Measurable f := (mh.prodMk measurable_id).subtype_mk
  refine ⟨c ∘ f,mc.comp mf,fun p q => ?_⟩
  exact ⟨fun e => (hc (f p) (f q)).2 ⟨hh p q e,e⟩,
    fun e => ((hc (f p) (f q)).1 e).2⟩

local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group
local instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish

theorem Shape.entryBorel {a : Ordinal.{u}} {r : Rank a} (s : Shape r) :
    BorelSpace s.Entry := by
  cases s <;> infer_instance

include eE mE in
/-- The closed Polish group action on actual semantic towers allows
the rank-a envelope calculation to be applied to the exact J_a map. -/
theorem smooth_fibers_over_semantic_diagrams {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (ha : 0 < a) (hc : Countable (Iio a))
    (h : P → RealizedInjectiveDiagram S) (mh : Measurable h)
    (hHom : ∀ p q, E p q → Prefix (ND S) a (h p).val (h q).val)
    (hsm : FiberSmooth {z : RealizedInjectiveDiagram S × P | Prefix (ND S) a z.1.val (h z.2).val} E) :
    Reads E (FS L a) := by
  let : Countable (Rank a) := hc
  let X := RealizedInjectiveDiagram S
  let G := Motion S
  let : PolishSpace G := parentSubgroup_polish (ND S)
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : ∀ r : Rank a, BorelSpace ((ND S).shape r).Entry := fun r => Shape.entryBorel _
  let : ∀ r : Rank a, PolishSpace ((ND S).shape r).Entry := fun r => shapeEntryPolish _
  let : ∀ r : Rank a, BorelSpace (ℕ → ((ND S).shape r).Entry) := fun r => by
    let : BorelSpace ((ND S).shape r).Entry := Shape.entryBorel _
    let : PolishSpace ((ND S).shape r).Entry := shapeEntryPolish _
    infer_instance
  let : ∀ r : Rank a, SecondCountableTopology (ℕ → ((ND S).shape r).Entry) := fun r => by
    let : PolishSpace ((ND S).shape r).Entry := shapeEntryPolish _
    infer_instance
  let : BorelSpace (Diagram (ND S)) := inferInstanceAs (BorelSpace (∀ r : Rank a, ℕ → ((ND S).shape r).Entry))
  let : StandardBorelSpace X := semanticDiagram_standardBorel S
  have mAct : Measurable (fun z : G × X => z.1 • z.2) :=
    (continuous_semanticDiagram_action S).measurable
  have mF : MeasurableSet {z : X × X | orbital (G := G) z.1 z.2} := semanticDiagram_orbit_borel S
  have hHom' (p q : P) (hpq : E p q) : orbital (G := G) (h p) (h q) :=
    (semanticDiagram_orbit_iff S (h p) (h q)).2 (hHom p q hpq)
  have hA : {z : X × P | orbital (G := G) z.1 (h z.2)} =
      {z : X × P | Prefix (ND S) a z.1.val (h z.2).val} := by
    ext z
    exact semanticDiagram_orbit_iff S z.1 (h z.2)
  have hsm' : FiberSmooth {z : X × P | orbital (G := G) z.1 (h z.2)} E :=
    hA.symm ▸ hsm
  obtain ⟨m,_,_,_,_,_,_,_,univ⟩ := universal_smooth_fiber_envelope mAct mF
  let : MeasurableSpace (LipschitzProfile m.d) := borel _
  let : BorelSpace (LipschitzProfile m.d) := ⟨rfl⟩
  obtain ⟨u,mu,_,hu⟩ := (univ E eE mE h mh hHom').1 hsm'
  exact ((diagramProfile_reduces_at_exact_rank S m ha hc).comp u mu).congr (fun p q => (hu p q).symm)

include eE mE in
theorem printed_all_FS_rank_smooth_fibers (L : LadderSystem.{u}) (a : Ordinal.{u})
    (hc : Countable (Iio a))
    (h : P → (FS L a).carrier) (mh : Measurable h)
    (hHom : ∀ p q, E p q → (FS L a).rel (h p) (h q))
    (hsm : FiberSmooth {y : (FS L a).carrier × P | (FS L a).rel y.1 (h y.2)} E) :
    Reads E (FS L a) := by
  classical
  by_cases hz : a = 0
  · subst a
    revert h
    rw [fs_zero L]
    intro g mg gHom gsm
    exact equalityCantor_smooth_fibers E eE mE g mg gHom gsm
  have ha : 0 < a := lt_of_le_of_ne zero_le (Ne.symm hz)
  obtain ⟨L',S,_,_⟩ := existsLiteralSpacedSchedule a hc
  obtain ⟨c,mc,cc⟩ := fsChangeLadders L L' a hc
  obtain ⟨e,me,ee⟩ := exact_injective_jump_base S ha hc
  let f : P → RealizedInjectiveDiagram S := e ∘ c ∘ h
  have mf : Measurable f := me.comp (mc.comp mh)
  have cmp (p q : P) : (FS L a).rel (h p) (h q) ↔ Prefix (ND S) a (f p).val (f q).val :=
    (cc (h p) (h q)).trans (ee (c (h p)) (c (h q)))
  have fHom (p q : P) (hpq : E p q) : Prefix (ND S) a (f p).val (f q).val :=
    (cmp p q).1 (hHom p q hpq)
  have fsm : FiberSmooth {y : RealizedInjectiveDiagram S × P |
      Prefix (ND S) a y.1.val (f y.2).val} E := by
    intro y
    by_cases he : ∃ p₀, Prefix (ND S) a y.val (f p₀).val
    · obtain ⟨p₀,h₀⟩ := he
      let E₀ := prefixEquivalence L' hc (ND S) a
      obtain ⟨d,md,hd⟩ := hsm (h p₀)
      let g (p : Fiber {y : RealizedInjectiveDiagram S × P |
          Prefix (ND S) a y.1.val (f y.2).val} y) :
          Fiber {y : (FS L a).carrier × P | (FS L a).rel y.1 (h y.2)} (h p₀) :=
        ⟨p.val,(cmp p₀ p.val).2 (E₀.trans (E₀.symm h₀) p.property)⟩
      have mg : Measurable g := measurable_subtype_coe.subtype_mk
      exact ⟨d ∘ g,md.comp mg,fun p q => hd (g p) (g q)⟩
    · exact ⟨fun _ _ => false,measurable_const,fun p _ => (he ⟨p.val,p.property⟩).elim⟩
  have r := smooth_fibers_over_semantic_diagrams E eE mE S ha hc f mf fHom fsm
  exact r.trans (fsChangeLadders L' L a hc)

end
end InvariantsUniversality.SmoothDiagramAction

#print axioms InvariantsUniversality.SmoothDiagramAction.printed_all_FS_rank_smooth_fibers
