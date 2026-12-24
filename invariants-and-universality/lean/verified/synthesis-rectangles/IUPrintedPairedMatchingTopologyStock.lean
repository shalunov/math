import IUPrintedPairedFiniteMotionBasisStock
import IUPrintedInjectivePrefixTail
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

universe u v z s u₁ u₂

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

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem RawReindexing.eq_of_equal_perms {a : Ordinal.{u}} {D : DiagramSpec a}
    (F G : RawReindexing D) (h : F.perm=G.perm) : F=G := by
  have paths : F.paths=G.paths := by
    funext r hl l c e
    apply Homeomorph.ext
    intro x
    funext n
    have he : prefixRead n (c n) (F.paths r hl l c e x)=
        prefixRead n (c n) (G.paths r hl l c e x) := by
      rw [F.path,G.path,h]
    exact congrFun ((c n).injective he) ⟨n,Nat.lt_succ_self n⟩
  cases F; cases G; cases h; cases paths; rfl

theorem PairWindowSpec.PhysicalPairMotion.eq_of_equal_perms
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a}
    (F G : P.PhysicalPairMotion S k) (h : ∀ b,(F.side b).perm=(G.side b).perm) : F=G := by
  have he : F.side=G.side := funext fun b=>RawReindexing.eq_of_equal_perms _ _ (h b)
  cases F; cases G; cases he; rfl

theorem PairWindowSpec.PhysicalPairMotion.continuous_chart_of_coordinates
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {X : Type v} [TopologicalSpace X]
    (F : X→P.PhysicalPairMotion S k)
    (hf : ∀ b r i,Continuous (fun x=>((F x).side b).perm r i))
    (hg : ∀ b r i,Continuous (fun x=>(((F x).side b).perm r).symm i))
    (z : Bool→Diagram (printedDiagramSpec S)) :
    Continuous (fun x=>P.chartFromCompatible S k (fun b=>((F x).side b).map (z b))) := by
  refine (P.chartFromCompatible_continuous S k).comp (continuous_pi fun b=>?_ )
  exact RawReindexing.variable_map_continuous (fun x=>(F x).side b) (hf b) (hg b) _ continuous_const

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.PhysicalPairMotion.eq_of_equal_perms
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.PhysicalPairMotion.continuous_chart_of_coordinates

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open InvariantsUniversality.PolishPermutation
open InvariantsUniversality.SmoothDiagramAction
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish

abbrev PrintedPairParentPermutations {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) := Bool→parentSubgroup (printedDiagramSpec S)

def PairWindowSpec.coherentPairGuards {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) (f : PrintedPairParentPermutations S) : Prop :=
  (∀ (r : Rank a),r.1<k.1→∀ i,(f false).val r i=(f true).val r i) ∧
  (∀ (r : Rank a) b c i j,
    P.vertexOwner S k r b ((f b).val r i)=P.vertexOwner S k r c ((f c).val r j) ↔
      P.vertexOwner S k r b i=P.vertexOwner S k r c j) ∧
  (∀ b j,P.splitCommonRaw S k b ((f b).val k j) ↔ P.splitCommonRaw S k b j) ∧
  (∀ (r : Rank a) (hr : r.1=k.1+1) b c i j,
    P.firstClassKey S k r hr b ((f b).val r i)=P.firstClassKey S k r hr c ((f c).val r j) ↔
      P.firstClassKey S k r hr b i=P.firstClassKey S k r hr c j) ∧
  (∀ (r : Rank a) (hr : r.1=k.1+1) b j,
    (P.classDigitRaw S k r hr b ((f b).val r j)).1.1=.twoSided ↔
      (P.classDigitRaw S k r hr b j).1.1=.twoSided) ∧
  (∀ (r : Rank a) (hr : r.1=k.1+2) b (hb : P.extra b=true) i j,
    P.extraClassKey S k r hr b hb ((f b).val r i)=P.extraClassKey S k r hr b hb ((f b).val r j) ↔
      P.extraClassKey S k r hr b hb i=P.extraClassKey S k r hr b hb j)

abbrev PairWindowSpec.PolishMatchingCarrier {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) :=
  {f : PrintedPairParentPermutations S // P.coherentPairGuards S k f}

theorem printedPairParentPermutations_coord {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (b : Bool) (r : Rank a) (j : ℕ) :
    Continuous (fun f : PrintedPairParentPermutations S => (f b).val r j) :=
  (continuous_perm_apply j).comp ((continuous_apply r).comp
    (continuous_subtype_val.comp (continuous_apply b)))

theorem printedPairParentPermutations_inverseCoord {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (b : Bool) (r : Rank a) (j : ℕ) :
    Continuous (fun f : PrintedPairParentPermutations S => ((f b).val r).symm j) :=
  (continuous_perm_symm_apply j).comp ((continuous_apply r).comp
    (continuous_subtype_val.comp (continuous_apply b)))

theorem PairWindowSpec.coherentPairGuards_closed {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) :
    IsClosed {f : PrintedPairParentPermutations S | P.coherentPairGuards S k f} := by
  let X := PrintedPairParentPermutations S
  let c (b : Bool) (r : Rank a) (j : ℕ) (f : X) := (f b).val r j
  have cCont (b : Bool) (r : Rank a) (j : ℕ) : Continuous (c b r j) :=
    printedPairParentPermutations_coord S b r j
  have unary (b : Bool) (r : Rank a) (j : ℕ) (p : ℕ→Prop) :
      IsClosed {f : X | p (c b r j f)} := by
    exact (isClosed_discrete {x | p x}).preimage (cCont b r j)
  have binary (b d : Bool) (r : Rank a) (i j : ℕ) (p : ℕ→ℕ→Prop) :
      IsClosed {f : X | p (c b r i f) (c d r j f)} := by
    exact (isClosed_discrete {v : ℕ×ℕ | p v.1 v.2}).preimage
      ((cCont b r i).prodMk (cCont d r j))
  let A := ⋂ r : Rank a,⋂ (_ : r.1<k.1),⋂ i : ℕ,{f : X | c false r i f=c true r i f}
  let B := ⋂ r : Rank a,⋂ b : Bool,⋂ d : Bool,⋂ i : ℕ,⋂ j : ℕ,
    {f : X | P.vertexOwner S k r b (c b r i f)=P.vertexOwner S k r d (c d r j f) ↔
      P.vertexOwner S k r b i=P.vertexOwner S k r d j}
  let C := ⋂ b : Bool,⋂ j : ℕ,{f : X | P.splitCommonRaw S k b (c b k j f) ↔ P.splitCommonRaw S k b j}
  let D := ⋂ r : Rank a,⋂ h : r.1=k.1+1,⋂ b : Bool,⋂ d : Bool,⋂ i : ℕ,⋂ j : ℕ,
    {f : X | P.firstClassKey S k r h b (c b r i f)=P.firstClassKey S k r h d (c d r j f) ↔
      P.firstClassKey S k r h b i=P.firstClassKey S k r h d j}
  let E := ⋂ r : Rank a,⋂ h : r.1=k.1+1,⋂ b : Bool,⋂ j : ℕ,
    {f : X | (P.classDigitRaw S k r h b (c b r j f)).1.1=.twoSided ↔
      (P.classDigitRaw S k r h b j).1.1=.twoSided}
  let H := ⋂ r : Rank a,⋂ hr : r.1=k.1+2,⋂ b : Bool,⋂ hb : P.extra b=true,⋂ i : ℕ,⋂ j : ℕ,
    {f : X | P.extraClassKey S k r hr b hb (c b r i f)=P.extraClassKey S k r hr b hb (c b r j f) ↔
      P.extraClassKey S k r hr b hb i=P.extraClassKey S k r hr b hb j}
  have he : {f : X | P.coherentPairGuards S k f} = A ∩ (B ∩ (C ∩ (D ∩ (E ∩ H)))) := by
    ext f
    simp only [PairWindowSpec.coherentPairGuards,A,B,C,D,E,H,mem_inter_iff,mem_iInter,mem_ofPred_eq,c]
  rw [he]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))
  · exact isClosed_iInter fun r=>isClosed_iInter fun _=>isClosed_iInter fun i=>binary false true r i i (·=·)
  · exact isClosed_iInter fun r=>isClosed_iInter fun b=>isClosed_iInter fun d=>
      isClosed_iInter fun i=>isClosed_iInter fun j=>binary b d r i j
        (fun x y=>P.vertexOwner S k r b x=P.vertexOwner S k r d y ↔
          P.vertexOwner S k r b i=P.vertexOwner S k r d j)
  · exact isClosed_iInter fun b=>isClosed_iInter fun j=>unary b k j
      (fun x=>P.splitCommonRaw S k b x ↔ P.splitCommonRaw S k b j)
  · exact isClosed_iInter fun r=>isClosed_iInter fun hr=>isClosed_iInter fun b=>isClosed_iInter fun d=>
      isClosed_iInter fun i=>isClosed_iInter fun j=>binary b d r i j
        (fun x y=>P.firstClassKey S k r hr b x=P.firstClassKey S k r hr d y ↔
          P.firstClassKey S k r hr b i=P.firstClassKey S k r hr d j)
  · exact isClosed_iInter fun r=>isClosed_iInter fun hr=>isClosed_iInter fun b=>
      isClosed_iInter fun j=>unary b r j
        (fun x=>(P.classDigitRaw S k r hr b x).1.1=.twoSided ↔
          (P.classDigitRaw S k r hr b j).1.1=.twoSided)
  · exact isClosed_iInter fun r=>isClosed_iInter fun hr=>isClosed_iInter fun b=>
      isClosed_iInter fun hb=>isClosed_iInter fun i=>isClosed_iInter fun j=>binary b b r i j
        (fun x y=>P.extraClassKey S k r hr b hb x=P.extraClassKey S k r hr b hb y ↔
          P.extraClassKey S k r hr b hb i=P.extraClassKey S k r hr b hb j)

theorem PairWindowSpec.polishMatchingCarrier_polish {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) [Countable (Rank a)] :
    PolishSpace (P.PolishMatchingCarrier S k) := by
  let : PolishSpace (parentSubgroup (printedDiagramSpec S)) := parentSubgroup_polish _
  exact (P.coherentPairGuards_closed S k).polishSpace

def PairWindowSpec.PolishMatchingCarrier.toMotion {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k : Rank a}
    (m : P.PolishMatchingCarrier S k) : P.PhysicalPairMotion S k where
  side := fun b=>subgroupReindexing S (m.1 b)
  sharedPrefix := fun r hr=>Equiv.ext (m.2.1 r hr)
  vertex := m.2.2.1
  split := m.2.2.2.1
  first := m.2.2.2.2.1
  twoSided := m.2.2.2.2.2.1
  extra := m.2.2.2.2.2.2

def PairWindowSpec.PhysicalPairMotion.toPolish {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k : Rank a}
    (m : P.PhysicalPairMotion S k) : P.PolishMatchingCarrier S k :=
  ⟨fun b=>⟨(m.side b).perm,(m.side b).parent⟩,
    ⟨fun r hr i=>congrArg (fun f : Equiv.Perm ℕ=>f i) (m.sharedPrefix r hr),
      m.vertex,m.split,m.first,m.twoSided,m.extra⟩⟩

def PairWindowSpec.motionEquivPolish {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a) :
    P.PhysicalPairMotion S k ≃ P.PolishMatchingCarrier S k where
  toFun := PairWindowSpec.PhysicalPairMotion.toPolish
  invFun := PairWindowSpec.PolishMatchingCarrier.toMotion
  left_inv m := m.toPolish.toMotion.eq_of_equal_perms m (fun _=>rfl)
  right_inv _m := Subtype.ext (funext fun _=>Subtype.ext rfl)

theorem PairWindowSpec.PolishMatchingCarrier.continuous_chart {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {P : PairWindowSpec} {S : PrintedSchedule L a} {k : Rank a}
    (z : Bool→Diagram (printedDiagramSpec S)) :
    Continuous (fun f : P.PolishMatchingCarrier S k =>
      P.chartFromCompatible S k (fun b=>(f.toMotion.side b).map (z b))) :=
  PairWindowSpec.PhysicalPairMotion.continuous_chart_of_coordinates
    PairWindowSpec.PolishMatchingCarrier.toMotion
    (fun b r i=>(printedPairParentPermutations_coord S b r i).comp continuous_subtype_val)
    (fun b r i=>(printedPairParentPermutations_inverseCoord S b r i).comp continuous_subtype_val) z

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.motionEquivPolish
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.polishMatchingCarrier_polish
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.PolishMatchingCarrier.continuous_chart

namespace InvariantsUniversality.PolishPermutation

open Set Function Topology
open scoped Classical
noncomputable section

local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology

/-- Finite forward assignments are clopen on any subspace of a product of
subspaces of rankwise permutation products. -/
def forwardCoordCylinder {B : Type u₁} {R : Type u₂} {T : Set (R → Equiv.Perm ℕ)}
    {C : Set (B → T)} (m : C) (Q : Set (B × R × ℕ)) : Set C :=
  {f | ∀ q ∈ Q, ((f.val q.1).val q.2.1) q.2.2 = ((m.val q.1).val q.2.1) q.2.2}

theorem isClopen_forwardCoordCylinder {B : Type u₁} {R : Type u₂} {T : Set (R → Equiv.Perm ℕ)}
    {C : Set (B → T)} (m : C) {Q : Set (B × R × ℕ)} (hQ : Q.Finite) :
    IsClopen (forwardCoordCylinder m Q) := by
  let c (q : B × R × ℕ) (f : C) := ((f.val q.1).val q.2.1) q.2.2
  have hc (q : B × R × ℕ) : Continuous (c q) :=
    (continuous_perm_apply q.2.2).comp ((continuous_apply q.2.1).comp
      (continuous_subtype_val.comp ((continuous_apply q.1).comp continuous_subtype_val)))
  have h : forwardCoordCylinder m Q = ⋂ q ∈ Q, c q ⁻¹' {c q m} := by
    ext f
    simp [forwardCoordCylinder,c]
  rw [h]
  exact ⟨isClosed_iInter fun q => isClosed_iInter fun _ =>
    (isClosed_discrete _).preimage (hc q),
    hQ.isOpen_biInter fun q _ => (isOpen_discrete _).preimage (hc q)⟩

/-- A neighborhood of a realized matching only needs finitely many images of
raw indices. Inverse values are fixed using the preimages at that matching. -/
theorem exists_forwardCoordCylinder_subset {B : Type u₁} {R : Type u₂}
    {T : Set (R → Equiv.Perm ℕ)} {C : Set (B → T)} (m : C) {W : Set C}
    (hm : m ∈ W) (hW : IsOpen W) :
    ∃ Q : Set (B × R × ℕ), Q.Finite ∧ forwardCoordCylinder m Q ⊆ W := by
  classical
  obtain ⟨V,oV,rfl⟩ := IsInducing.subtypeVal.isOpen_iff.1 hW
  obtain ⟨I,U,hI,sI⟩ := isOpen_pi_iff.1 oV m.val hm
  have hU (b : B) (hb : b ∈ I) :
      ∃ (J : Finset R) (n : R → ℕ) (v : ∀ r, Fin (n r) → ℕ),
        (∀ r ∈ J, (m.val b).val r ∈ tupleCylinder (v r)) ∧
        ∀ f : T, (∀ r ∈ J, f.val r ∈ tupleCylinder (v r)) → f ∈ U b := by
    obtain ⟨A,oA,he⟩ := IsInducing.subtypeVal.isOpen_iff.1 (hI b hb).1
    have hm' : (m.val b).val ∈ A := by
      change m.val b ∈ (Subtype.val ⁻¹' A : Set T)
      rw [he]
      exact (hI b hb).2
    obtain ⟨J,Y,hJ,sJ⟩ := isOpen_pi_iff.1 oA (m.val b).val hm'
    have aux (r : R) : ∃ (n : ℕ) (v : Fin n → ℕ),
        ((m.val b).val r ∈ tupleCylinder v) ∧
        (r ∈ J → tupleCylinder v ⊆ Y r) := by
      by_cases hr : r ∈ J
      · obtain ⟨_,⟨n,v,rfl⟩,hmem,hsub⟩ :=
          tupleCylinder_basis.exists_subset_of_mem_open (hJ r hr).2 (hJ r hr).1
        exact ⟨n,v,hmem,fun _ => hsub⟩
      · exact ⟨0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun hr' => (hr hr').elim⟩
    choose n v hmV hV using aux
    refine ⟨J,n,v,fun r _ => hmV r,?_⟩
    intro f hf
    rw [← he]
    apply sJ
    intro r hr
    exact hV r hr (hf r hr)
  have data (b : B) : ∃ (J : Finset R) (n : R → ℕ) (v : ∀ r, Fin (n r) → ℕ),
      (∀ r ∈ J, (m.val b).val r ∈ tupleCylinder (v r)) ∧
      (b ∈ I → ∀ f : T, (∀ r ∈ J, f.val r ∈ tupleCylinder (v r)) → f ∈ U b) := by
    by_cases hb : b ∈ I
    · obtain ⟨J,n,v,hv,hs⟩ := hU b hb
      exact ⟨J,n,v,hv,fun _ => hs⟩
    · exact ⟨∅,fun _=>0,fun _ i=>Fin.elim0 i,by simp,fun hh=> (hb hh).elim⟩
  choose J n v hv hSub using data
  let Q : Set (B × R × ℕ) := ⋃ b ∈ (I : Set B), ⋃ r ∈ (J b : Set R),
    Set.range (fun i : Fin (n b r) => (b,r,v b r i))
  have hQ : Q.Finite :=
    I.finite_toSet.biUnion fun b _ => (J b).finite_toSet.biUnion fun r _ => Set.finite_range _
  refine ⟨Q,hQ,?_⟩
  intro f hf
  apply sI
  intro b hb
  apply hSub b hb
  intro r hr i
  have hmem : (b,r,v b r i) ∈ Q :=
    Set.mem_iUnion.2 ⟨b,Set.mem_iUnion.2 ⟨hb,Set.mem_iUnion.2 ⟨r,Set.mem_iUnion.2 ⟨hr,⟨i,rfl⟩⟩⟩⟩⟩
  exact (hf _ hmem).trans (hv b r hr i)

end
end InvariantsUniversality.PolishPermutation
#print axioms InvariantsUniversality.PolishPermutation.isClopen_forwardCoordCylinder
#print axioms InvariantsUniversality.PolishPermutation.exists_forwardCoordCylinder_subset

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open InvariantsUniversality.PolishPermutation
open InvariantsUniversality.SmoothDiagramAction
open scoped Classical
noncomputable section

local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology

/-- Fix the images of the listed physical raw slots, with side and rank retained. -/
abbrev PairWindowSpec.PolishMatchingCarrier.forwardCylinder
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec}
    {S : PrintedSchedule L a} {k : Rank a}
    (m : P.PolishMatchingCarrier S k) (Q : Set (Bool × Rank a × ℕ)) :
    Set (P.PolishMatchingCarrier S k) :=
  forwardCoordCylinder m Q

theorem PairWindowSpec.PolishMatchingCarrier.mem_forwardCylinder_iff
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec}
    {S : PrintedSchedule L a} {k : Rank a}
    (m f : P.PolishMatchingCarrier S k) (Q : Set (Bool × Rank a × ℕ)) :
    f ∈ m.forwardCylinder Q ↔
      ∀ b r i, (b,r,i) ∈ Q → (f.val b).val r i = (m.val b).val r i := by
  constructor
  · intro h b r i hq
    exact h (b,r,i) hq
  · intro h ⟨b,r,i⟩ hh
    exact h b r i hh

theorem PairWindowSpec.PolishMatchingCarrier.forwardCylinder_basis
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec}
    {S : PrintedSchedule L a} {k : Rank a} :
    IsTopologicalBasis {W : Set (P.PolishMatchingCarrier S k) |
      ∃ (m : P.PolishMatchingCarrier S k) (Q : Set (Bool × Rank a × ℕ)),
        Q.Finite ∧ W = m.forwardCylinder Q} := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro W ⟨m,Q,hQ,rfl⟩
    exact (isClopen_forwardCoordCylinder m hQ).2
  · intro m W hm oW
    obtain ⟨Q,hQ,hs⟩ := exists_forwardCoordCylinder_subset m hm oW
    exact ⟨m.forwardCylinder Q,⟨m,Q,hQ,rfl⟩,fun _ _=>rfl,hs⟩

/-- The exact interface for the typed-packet construction to prove density. -/
theorem PairWindowSpec.PolishMatchingCarrier.dense_iff_finite_forward
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec}
    {S : PrintedSchedule L a} {k : Rank a} (D : Set (P.PolishMatchingCarrier S k)) :
    Dense D ↔ ∀ (m : P.PolishMatchingCarrier S k) (Q : Set (Bool × Rank a × ℕ)),
      Q.Finite → ∃ f ∈ D, ∀ b r i, (b,r,i) ∈ Q → (f.val b).val r i = (m.val b).val r i := by
  rw [dense_iff_inter_open]
  constructor
  · intro h m Q hQ
    obtain ⟨f,hf,hD⟩ := h (m.forwardCylinder Q) (isClopen_forwardCoordCylinder m hQ).2
      ⟨m,fun _ _=>rfl⟩
    exact ⟨f,hD,(m.mem_forwardCylinder_iff f Q).mp hf⟩
  · intro h W hW hne
    obtain ⟨m,hm⟩ := hne
    obtain ⟨Q,hQ,hs⟩ := exists_forwardCoordCylinder_subset m hm hW
    obtain ⟨f,hD,hf⟩ := h m Q hQ
    exact ⟨f,hs ((m.mem_forwardCylinder_iff f Q).mpr hf),hD⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.PolishMatchingCarrier.forwardCylinder_basis
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.PolishMatchingCarrier.dense_iff_finite_forward



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology MeasureTheory
open scoped Classical Topology
noncomputable section
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
theorem PrintedRawFiniteRead.countable [Countable (Rank a)] :
    Countable (PrintedRawFiniteRead L S) := by
  let code : PrintedRawFiniteRead L S→ℕ×Rank a×Rank a×ℕ×ℕ×ℕ×ℕ×ℕ×Bool
    | .base r _ i j d v => (0,r,r,i,j,d,0,0,v)
    | .bit q r _ i j k l v => (1,q,r,i,j,k,l,0,v)
    | .path r _ i j n p q => (2,r,r,i,j,n,p,q,false)
  refine Function.Injective.countable (f:=code) ?_
  intro x y he
  cases x <;> cases y <;> simp [code] at he <;> aesop


end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology MeasureTheory
open scoped Classical
noncomputable section

structure PrintedPairedCylinderCertificate {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) where
  packet : PrintedFiniteTypedPacket (a:=a)
  reads : Bool→List (PrintedRawFiniteRead L S)
  stable : ∀ b q,q∈reads b→q.respectsMatch (fun r i j=>packet.1.stableVertex P S k r b i j)

namespace PrintedPairedCylinderCertificate
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
  {P : PairWindowSpec} {k : Rank a}

theorem countable [Countable (Rank a)] :
    Countable (PrintedPairedCylinderCertificate S P k) := by
  let : Countable (PrintedRawFiniteRead L S) := PrintedRawFiniteRead.countable
  exact Function.Injective.countable (f:=fun C : PrintedPairedCylinderCertificate S P k => (C.packet,C.reads))
    (fun x y h=>by cases x; cases y; cases h; rfl)

def source (C : PrintedPairedCylinderCertificate S P k) :
    Set (Bool→Diagram (printedDiagramSpec S)) :=
  {x | ∀ b q, q∈C.reads b→q.sourceHolds (x b)}

def target (C : PrintedPairedCylinderCertificate S P k) : Set (P.ExactPairChart S k) :=
  {x | ∀ b q, q∈C.reads b→q.targetHolds (P.exactChartDiagram S k b x)}

theorem isClopen_source (C : PrintedPairedCylinderCertificate S P k) :
    IsClopen C.source := by
  let Z := Bool→Diagram (printedDiagramSpec S)
  have eq : C.source = ⋂ b, ⋂ q : PrintedRawFiniteRead L S, ⋂ (_ : q∈C.reads b),
      (fun z : Z => z b) ⁻¹' {x | q.sourceHolds x} := by
    ext z
    simp only [source,mem_ofPred_eq,mem_iInter,mem_preimage]
  rw [eq]
  constructor
  · exact isClosed_iInter fun b=>isClosed_iInter fun q=>isClosed_iInter fun _=>
      q.sourceHolds_isClopen.1.preimage (continuous_apply b)
  · apply isOpen_iInter_of_finite
    intro b
    exact (List.finite_toSet (C.reads b)).isOpen_biInter fun q _=>
      q.sourceHolds_isClopen.2.preimage (continuous_apply b)

theorem source_measurableSet [MeasurableSpace (Bool→Diagram (printedDiagramSpec S))]
    [OpensMeasurableSpace (Bool→Diagram (printedDiagramSpec S))] (C : PrintedPairedCylinderCertificate S P k) :
    MeasurableSet C.source :=
  C.isClopen_source.2.measurableSet

theorem certifies (C : PrintedPairedCylinderCertificate S P k)
    (gap : PrintedWidthTwo (L:=L) a) (z : Bool→Diagram (printedDiagramSpec S))
    (hz : P.PhysicalPairCompatible S k z) (U : Set (P.ExactPairChart S k))
    (hSource : z∈C.source) (hTarget : C.target⊆U) :
    P.testsFromFiniteStage S k z U C.packet.1 :=
  P.certifyFromRawTests S gap k z hz C.packet.1 U C.reads hSource C.stable hTarget

def extendTo (C : PrintedPairedCylinderCertificate S P k)
    (D : PrintedFiniteTypedPacket (a:=a)) (hDC : D.1.Includes C.packet.1) :
    PrintedPairedCylinderCertificate S P k :=
  ⟨D,C.reads,fun b q hq =>
    by
      have h := C.stable b q hq
      cases q <;> simp only [PrintedRawFiniteRead.respectsMatch] at h ⊢
      · exact C.packet.1.stableVertex_mono D.1 hDC P S k _ _ _ _ h
      · exact ⟨C.packet.1.stableVertex_mono D.1 hDC P S k _ _ _ _ h.1,
          C.packet.1.stableVertex_mono D.1 hDC P S k _ _ _ _ h.2⟩
      · exact ⟨C.packet.1.stableVertex_mono D.1 hDC P S k _ _ _ _ h.1,
          C.packet.1.stableVertex_mono D.1 hDC P S k _ _ _ _ h.2⟩⟩

theorem addCoverage (C : PrintedPairedCylinderCertificate S P k)
    (d : PrintedRawPairSource (a:=a)) :
    ∃ D : PrintedPairedCylinderCertificate S P k, D.packet.1.Includes C.packet.1 ∧
      D.reads=C.reads ∧
      (∃ j,D.packet.1.stableVertex P S k d.rank d.side d.index j) ∧
      ∃ i,D.packet.1.stableVertex P S k d.rank d.side i d.index := by
  obtain ⟨D,hDC,hFD,j,hj⟩ := C.packet.1.coverSourceVertex C.packet.2 P S k d.rank d.side d.index
  obtain ⟨E,hED,hFE,i,hi⟩ := D.coverTargetVertex hFD P S k d.rank d.side d.index
  let D' : PrintedFiniteTypedPacket (a:=a) := ⟨E,hFE⟩
  have hEC := TypedPairFinitePackets.includes_trans hDC hED
  exact ⟨C.extendTo D' hEC,hEC,rfl,
    ⟨j,D.stableVertex_mono E hED P S k _ _ _ _ hj⟩,⟨i,hi⟩⟩

end PrintedPairedCylinderCertificate
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedCylinderCertificate.certifies
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedCylinderCertificate.addCoverage

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter
open scoped Classical
noncomputable section

namespace PrintedPairedMotionRun
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}
  {S : PrintedSchedule L a} {P : PairWindowSpec} {k : Rank a}

theorem eventually_agree_at (R : PrintedPairedMotionRun S P k)
    (b : Bool) (r : Rank a) (i : ℕ) :
    ∀ᶠ n in atTop, ((R.packet n).installedReindex P S k b).perm r i=(R.limitMotion b).perm r i := by
  obtain ⟨n,j,h⟩ := R.source b r i
  have hJ : (R.limitMotion b).perm r i=j := (R.chain b).finish_matches h
  exact eventually_atTop.mpr ⟨n,fun m hm=>(h (R.packet m) (R.includes n m hm)).trans hJ.symm⟩

private theorem any_unary_guard (R : PrintedPairedMotionRun S P k)
    (gap : PrintedWidthTwo (L:=L) a) (b : Bool) (r : Rank a) (i : ℕ)
    (test : ℕ→Prop) (rhs : Prop)
    (h : ∀ M : P.PhysicalPairMotion S k, test ((M.side b).perm r i) ↔ rhs) :
    test ((R.limitMotion b).perm r i) ↔ rhs := by
  obtain ⟨n,hn⟩ := (R.eventually_agree_at b r i).exists
  rw [←hn]
  exact h ((R.packet n).installedMotion P S gap k)

private theorem any_binary_guard (R : PrintedPairedMotionRun S P k)
    (gap : PrintedWidthTwo (L:=L) a) (b c : Bool) (r q : Rank a) (i j : ℕ)
    (test : ℕ→ℕ→Prop) (rhs : Prop)
    (h : ∀ M : P.PhysicalPairMotion S k, test ((M.side b).perm r i) ((M.side c).perm q j) ↔ rhs) :
    test ((R.limitMotion b).perm r i) ((R.limitMotion c).perm q j) ↔ rhs := by
  obtain ⟨n,hi,hj⟩ := ((R.eventually_agree_at b r i).and (R.eventually_agree_at c q j)).exists
  rw [←hi,←hj]
  exact h ((R.packet n).installedMotion P S gap k)

/-- The limit is the printed paired index matching as a typed
structure, not just a pair of permutations which happens to
preserve a particular sampled diagram. Each structural test has
finitely many coordinates and holds at an actual sufficiently late
packet completion. -/
def legalLimit (R : PrintedPairedMotionRun S P k) (gap : PrintedWidthTwo (L:=L) a) :
    P.PhysicalPairMotion S k where
  side := R.limitMotion
  sharedPrefix r hr := Equiv.ext fun i =>
    (R.any_binary_guard gap false true r r i i (·=·) True
      (fun M=>iff_true_intro (congrArg (fun e : Equiv.Perm ℕ=>e i) (M.sharedPrefix r hr)))).2 trivial
  vertex r b c i j :=
    R.any_binary_guard gap b c r r i j (fun u v=>P.vertexOwner S k r b u=P.vertexOwner S k r c v)
      (P.vertexOwner S k r b i=P.vertexOwner S k r c j) (fun M=>M.vertex r b c i j)
  split b j := R.any_unary_guard gap b k j (P.splitCommonRaw S k b)
    (P.splitCommonRaw S k b j) (fun M=>M.split b j)
  first r hr b c i j :=
    R.any_binary_guard gap b c r r i j
      (fun u v=>P.firstClassKey S k r hr b u=P.firstClassKey S k r hr c v)
      (P.firstClassKey S k r hr b i=P.firstClassKey S k r hr c j) (fun M=>M.first r hr b c i j)
  twoSided q hq b j := R.any_unary_guard gap b q j
    (fun v=>(P.classDigitRaw S k q hq b v).1.1=.twoSided)
    ((P.classDigitRaw S k q hq b j).1.1=.twoSided) (fun M=>M.twoSided q hq b j)
  extra r hr b hb i j :=
    R.any_binary_guard gap b b r r i j
      (fun u v=>P.extraClassKey S k r hr b hb u=P.extraClassKey S k r hr b hb v)
      (P.extraClassKey S k r hr b hb i=P.extraClassKey S k r hr b hb j) (fun M=>M.extra r hr b hb i j)

end PrintedPairedMotionRun
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedMotionRun.legalLimit


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem printedLeastFiniteIndex {X : Type s} [MeasurableSpace X] [TopologicalSpace X]
    (K : Set X) (P : ℕ→Set X)
    (hM : ∀ i,MeasurableSet (P i))
    (hOpen : ∀ i,IsClopen ((Subtype.val : K→X) ⁻¹' P i))
    (hE : ∀ x,∃ i,x∈P i) :
    ∃ f : X→ℕ, Measurable f ∧ ContinuousOn f K ∧
      ∀ x, x∈P (f x) ∧ ∀ n<f x, x∉P n := by
  let f : X→ℕ := fun x=>Nat.find (hE x)
  have h (n) : {x | f x=n} = P n ∩ ⋂ i : Fin n,(P i.1)ᶜ := by
    ext x
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,mem_compl_iff]
    rw [show f x=n ↔ x∈P n ∧ ∀ k<n,x∉P k from Nat.find_eq_iff _]
    exact and_congr_right' ⟨fun he k=>he k.1 k.2,fun he k hk=>he ⟨k,hk⟩⟩
  refine ⟨f,measurable_to_countable' (fun n=>?_),
    continuousOn_iff_continuous_domRestrict.mpr (continuous_discrete_rng.mpr fun n=>?_),
    fun x=>⟨Nat.find_spec (hE x),fun n hn=>Nat.find_min (hE x) hn⟩⟩
  · change MeasurableSet {x | f x=n}
    rw [h n]
    exact (hM n).inter (MeasurableSet.iInter fun i=>(hM i).compl)
  · change IsOpen ((Subtype.val : K→X) ⁻¹' {x | f x=n})
    rw [h n,preimage_inter,preimage_iInter]
    refine ((hOpen n).inter (isClopen_iInter_of_finite fun i=>?_)).2
    rw [preimage_compl]
    exact (hOpen i).compl

theorem printedLeastIndex_step_tests {X : Type s} [MeasurableSpace X] [TopologicalSpace X]
    (K : Set X) (P : ℕ→ℕ→Set X)
    (hM : ∀ i j,MeasurableSet (P i j))
    (hOpen : ∀ i j,IsClopen ((Subtype.val : K→X) ⁻¹' P i j))
    (old : X→ℕ) (hOld : Measurable old) (hOldC : ContinuousOn old K)
    (hE : ∀ x,∃ j,x∈P (old x) j) :
    ∃ next : X→ℕ, Measurable next ∧ ContinuousOn next K ∧
      ∀ x, x∈P (old x) (next x) ∧ ∀ j<next x, x∉P (old x) j := by
  let V (j : ℕ) := {x | x∈P (old x) j}
  have eq (j : ℕ) : V j=⋃ i : ℕ, {x | old x=i} ∩ P i j := by
    ext x
    simp only [V,mem_ofPred_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun h=>⟨old x,rfl,h⟩,fun ⟨i,hi,h⟩=>hi.symm ▸ h⟩
  refine printedLeastFiniteIndex K V (fun j=>?_) (fun j=>?_) hE
  · rw [eq j]
    exact MeasurableSet.iUnion fun i=>(hOld (measurableSet_singleton i)).inter (hM i j)
  · have hR := continuousOn_iff_continuous_domRestrict.mp hOldC
    have hPiece (i : ℕ) : IsClopen ((Subtype.val : K→X) ⁻¹' {x | old x=i}) :=
      (isClopen_discrete {i}).preimage hR
    have ho (P : ℕ→Set K) (hP : ∀ i,IsClopen (P i)) :
        IsOpen (⋃ i : ℕ, ((Subtype.val : K→X) ⁻¹' {x | old x=i}) ∩ P i) :=
      isOpen_iUnion fun i=>((hPiece i).inter (hP i)).2
    refine ⟨isOpen_compl_iff.mp ?_,?_⟩
    · have he : ((Subtype.val : K→X) ⁻¹' V j)ᶜ =
          ⋃ i : ℕ, ((Subtype.val : K→X) ⁻¹' {x | old x=i}) ∩ ((Subtype.val : K→X) ⁻¹' P i j)ᶜ := by
        ext x
        simp only [mem_compl_iff,mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq,V]
        exact ⟨fun h=>⟨old x.1,rfl,h⟩,fun ⟨i,hi,h⟩=>hi.symm ▸ h⟩
      rw [he]
      exact ho _ (fun i=>(hOpen i j).compl)
    · rw [eq j,preimage_iUnion]
      simpa only [preimage_inter] using ho (fun i=>(Subtype.val : K→X) ⁻¹' P i j) (fun i=>hOpen i j)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedLeastIndex_step_tests

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem printedLeastCertificateTrace {X : Type s} [MeasurableSpace X] [TopologicalSpace X]
    (K : Set X) (I : ℕ→Set X) (P : ℕ→ℕ→ℕ→Set X) (valid : ℕ→X→ℕ→Prop)
    (hIM : ∀ i,MeasurableSet (I i))
    (hIC : ∀ i,IsClopen ((Subtype.val : K→X) ⁻¹' I i))
    (hPM : ∀ n i j,MeasurableSet (P n i j))
    (hPC : ∀ n i j,IsClopen ((Subtype.val : K→X) ⁻¹' P n i j))
    (hInit : ∀ x,∃ i,x∈I i) (hI : ∀ x i,x∈I i→valid 0 x i)
    (hStep : ∀ n x i,valid n x i→∃ j,x∈P n i j)
    (hGood : ∀ n x i j,valid n x i→x∈P n i j→valid (n+1) x j) :
    ∃ f : ℕ→X→ℕ, (∀ n,Measurable (f n) ∧ ContinuousOn (f n) K) ∧
      (∀ n x,valid n x (f n x)) ∧
      (∀ x,x∈I (f 0 x)) ∧
      (∀ n x,x∈P n (f n x) (f (n+1) x)) := by
  let State (n : ℕ) := {f : X→ℕ // Measurable f ∧ ContinuousOn f K ∧ ∀ x,valid n x (f x)}
  obtain ⟨f0,hm,hc,hF⟩ := printedLeastFiniteIndex K I hIM hIC hInit
  let F0 : State 0 := ⟨f0,hm,hc,fun x=>hI x _ (hF x).1⟩
  have step0 (n : ℕ) (f : State n) : ∃ g : State (n+1),∀ x,x∈P n (f.1 x) (g.1 x) := by
    obtain ⟨g,hm,hc,hN⟩ := printedLeastIndex_step_tests K (P n) (hPM n) (hPC n) f.1 f.2.1 f.2.2.1
      (fun x=>hStep n x _ (f.2.2.2 x))
    exact ⟨⟨g,hm,hc,fun x=>hGood n x _ _ (f.2.2.2 x) (hN x).1⟩,fun x=>(hN x).1⟩
  let trace : ∀ n, State n := Nat.rec F0 (fun n f=>(step0 n f).choose)
  refine ⟨fun n=>(trace n).1,fun n=>⟨(trace n).2.1,(trace n).2.2.1⟩,
    fun n=>(trace n).2.2.2,fun x=>(hF x).1,?_⟩
  exact fun n x=>(step0 n (trace n)).choose_spec x

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedLeastCertificateTrace
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- This is the complete Borel search and assembly once the
actual one-step cylinder compiler is supplied. Both directions
of every permutation are Borel, not merely the chosen transformed
diagram. The initial legal finite packet is retained. -/
theorem printedBorelPairedMatching_from_finite_certificates
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {X : Type v} [MeasurableSpace X]
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (hc : Countable (Rank a))
    (gap : PrintedWidthTwo (L:=L) a)
    [MeasurableSpace (Bool→Diagram (printedDiagramSpec S))]
    [OpensMeasurableSpace (Bool→Diagram (printedDiagramSpec S))]
    (z : X→Bool→Diagram (printedDiagramSpec S)) (hz : Measurable z)
    (hZ : ∀ x,P.PhysicalPairCompatible S k (z x))
    (U : ℕ→Set (P.ExactPairChart S k)) (B₀ : PrintedFiniteTypedPacket (a:=a))
    (step : ∀ x n (B : PrintedFiniteTypedPacket (a:=a)),
      ∃ C : PrintedPairedCylinderCertificate S P k,
        C.packet.1.Includes B.1 ∧ z x∈C.source ∧ C.target⊆U n) :
    ∃ F : X→P.PhysicalPairMotion S k,
      (∀ b r i,Measurable (fun t=>((F t).side b).perm r i)) ∧
      (∀ b r j,Measurable (fun t=>(((F t).side b).perm r).symm j)) ∧
      (∀ t b r i j,B₀.1.stableVertex P S k r b i j→((F t).side b).perm r i=j) ∧
      ∀ t,∃ d : P.ExactPairChart S k,
        (∀ b,P.exactChartDiagram S k b d=((F t).side b).map (z t b)) ∧ ∀ n,d∈U n := by
  let : Countable (Rank a) := hc
  let C₀ : PrintedPairedCylinderCertificate S P k :=
    ⟨B₀,fun _=>[],fun _ _ h=>False.elim (List.not_mem_nil h)⟩
  let : Nonempty (PrintedPairedCylinderCertificate S P k) := ⟨C₀⟩
  let : Countable (PrintedPairedCylinderCertificate S P k) := PrintedPairedCylinderCertificate.countable
  let : Nonempty (PrintedRawPairSource (a:=a)) := ⟨⟨false,k,0⟩⟩
  obtain ⟨enum,hEnum⟩ := exists_surjective_nat (PrintedPairedCylinderCertificate S P k)
  obtain ⟨demand,hDemand⟩ := exists_surjective_nat (PrintedRawPairSource (a:=a))
  obtain ⟨i₀,hi₀⟩ := hEnum C₀
  let D (n : ℕ) := demand n
  let packet (i : ℕ) := (enum i).packet.1
  let correct (n i j : ℕ) : Prop := (packet j).Includes (packet i) ∧
    (enum j).target⊆U n ∧
    (∃ m,(packet j).stableVertex P S k (D n).rank (D n).side (D n).index m) ∧
    ∃ l,(packet j).stableVertex P S k (D n).rank (D n).side l (D n).index
  let I (i : ℕ) : Set X := if i=i₀ then univ else ∅
  let Gate (n i j : ℕ) : Set X := {x | correct n i j ∧ z x∈(enum j).source}
  have hI (i : ℕ) : MeasurableSet (I i) := by unfold I; split_ifs <;> simp
  have hGate (n i j : ℕ) : MeasurableSet (Gate n i j) := by
    by_cases h : correct n i j
    · change MeasurableSet {x | correct n i j ∧ z x∈(enum j).source}
      simp only [h,true_and]
      exact hz ((enum j).source_measurableSet)
    · simp [Gate,h]
  have hE (n : ℕ) (x : X) (i : ℕ) : ∃ j,x∈Gate n i j := by
    obtain ⟨C,hOld,hSrc,hU⟩ := step x n (enum i).packet
    obtain ⟨E,hE,hRead,hS,hT⟩ := C.addCoverage (D n)
    obtain ⟨j,hj⟩ := hEnum E
    refine ⟨j,?_⟩
    change correct n i j ∧ z x∈(enum j).source
    unfold correct packet
    rw [hj]
    have hs : E.source=C.source := by simp only [PrintedPairedCylinderCertificate.source,hRead]
    have ht : E.target=C.target := by simp only [PrintedPairedCylinderCertificate.target,hRead]
    exact ⟨⟨TypedPairFinitePackets.includes_trans hOld hE,ht.symm ▸ hU,hS,hT⟩,hs.symm ▸ hSrc⟩
  let : TopologicalSpace X := ⊥
  have cl (A : Set X) : IsClopen ((Subtype.val : (∅ : Set X)→X) ⁻¹' A) := by
    have e : ((Subtype.val : (∅ : Set X)→X) ⁻¹' A)=∅ := by ext x; exact (x.2).elim
    rw [e]
    exact isClopen_empty
  obtain ⟨code,hCode,_,hCode₀,hCodes⟩ :=
    printedLeastCertificateTrace (∅ : Set X) I Gate (fun _ _ _=> True)
      hI (fun i=> cl (I i)) hGate (fun n i j=>cl (Gate n i j))
      (fun x=>⟨i₀,by simp [I]⟩) (fun _ _ _=> trivial)
      (fun n x i _=>hE n x i) (fun _ _ _ _ _ _=>trivial)
  have hInit (x : X) : packet (code 0 x)=B₀.1 := by
    have e : code 0 x=i₀ := by by_contra h; exact (by simpa [I,h] using hCode₀ x : False)
    rw [e]
    exact congrArg (fun C=>C.packet.1) hi₀
  have hGood (x : X) (n : ℕ) : correct n (code n x) (code (n+1) x) := (hCodes n x).1
  have hInc (x : X) (n m : ℕ) (h : n≤m) : (packet (code m x)).Includes (packet (code n x)) := by
    induction m,h using Nat.le_induction with
    | base => exact fun _=>Finset.Subset.refl _
    | succ m _ ih => exact TypedPairFinitePackets.includes_trans ih (hGood x m).1
  let R (x : X) : PrintedPairedMotionRun S P k := by
    refine ⟨fun n=>packet (code n x),hInc x,?_,?_⟩
    · intro b r i
      obtain ⟨n,hn⟩ := hDemand ⟨b,r,i⟩
      have hs := (hGood x n).2.2.1
      change ∃ j,(packet (code (n+1) x)).stableVertex P S k (D n).rank (D n).side (D n).index j at hs
      change D n = _ at hn
      rw [hn] at hs
      obtain ⟨j,hj⟩ := hs
      exact ⟨n+1,j,hj⟩
    · intro b r j
      obtain ⟨n,hn⟩ := hDemand ⟨b,r,j⟩
      have ht := (hGood x n).2.2.2
      change ∃ i,(packet (code (n+1) x)).stableVertex P S k (D n).rank (D n).side i (D n).index at ht
      change D n = _ at hn
      rw [hn] at ht
      obtain ⟨i,hi⟩ := ht
      exact ⟨n+1,i,hi⟩
  let M := fun t=>(R t).legalLimit gap
  have hMeas (b : Bool) (r : Rank a) (i j : ℕ) :
      MeasurableSet (⋃ n : ℕ, (code n) ⁻¹' {j' | (packet j').stableVertex P S k r b i j}) := by
    apply MeasurableSet.iUnion
    intro n
    exact (hCode n).1 ((Set.to_countable _).measurableSet)
  refine ⟨M,?_,?_,?_,?_⟩
  · intro b r i
    apply measurable_to_countable'
    intro j
    have e : {t | ((M t).side b).perm r i=j} =
        ⋃ n : ℕ, (code n) ⁻¹' {j' | (packet j').stableVertex P S k r b i j} := by
      ext t
      simp only [mem_ofPred_eq,mem_iUnion,mem_preimage]
      change (((R t).chain b).finish.perm r) i = j ↔ ∃ n, ((R t).chain b).matched n r i j
      exact ((R t).chain b).finish_perm_iff r i j
    change MeasurableSet {t | ((M t).side b).perm r i=j}
    rw [e]
    exact hMeas b r i j
  · intro b r j
    apply measurable_to_countable'
    intro i
    have e : {t | (((M t).side b).perm r).symm j=i} =
        ⋃ n : ℕ, (code n) ⁻¹' {j' | (packet j').stableVertex P S k r b i j} := by
      ext t
      simp only [mem_ofPred_eq,mem_iUnion,mem_preimage]
      change (((R t).chain b).finish.perm r).symm j=i ↔ ∃ n, ((R t).chain b).matched n r i j
      exact ((R t).chain b).finish_symm_iff r i j
    change MeasurableSet {t | (((M t).side b).perm r).symm j=i}
    rw [e]
    exact hMeas b r i j
  · intro t b r i j h
    have H : ((R t).chain b).matched 0 r i j := by
      change (packet (code 0 t)).stableVertex P S k r b i j
      rw [hInit]
      exact h
    exact ((R t).chain b).finish_matches H
  · intro t
    apply (R t).closedReadout gap (z t) (hZ t) U
    intro n
    let C := enum (code (n+1) t)
    have hTest := C.certifies gap (z t) (hZ t) (U n) (hCodes n t).2 (hGood t n).2.1
    obtain ⟨K,hK,hKU,hAll⟩ := hTest
    exact ⟨n+1,K,hK,hKU,fun m hm=>hAll (packet (code m t)) (hInc t _ _ hm)⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedBorelPairedMatching_from_finite_certificates

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology MeasureTheory
open scoped Classical Topology
noncomputable section

/-- A successful temporary installed motion into an open target can
be given a genuine finite raw certificate, while retaining its old
packet. Thus the Borel matcher needs no measurable choice of
temporary motions or of open-target witnesses from the existence proof. -/
theorem PairWindowSpec.finiteReads_from_installedHit
    {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a) (gap : PrintedWidthTwo (L:=L) a)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (U : Set (P.ExactPairChart S k)) (oU : IsOpen U)
    (B : PrintedFiniteTypedPacket (a:=a))
    (hHit : P.chartFromCompatible S k (fun s=>(B.1.installedReindex P S k s).map (z s))∈U) :
    ∃ (C : PrintedFiniteTypedPacket (a:=a)) (R : Bool→List (PrintedRawFiniteRead L S)),
      C.1.Includes B.1 ∧
      (∀ s q,q∈R s→q.sourceHolds (z s)) ∧
      (∀ s q,q∈R s→q.respectsMatch (fun r i j=>C.1.stableVertex P S k r s i j)) ∧
      ∀ d : P.ExactPairChart S k,
        (∀ s q,q∈R s→q.targetHolds (P.exactChartDiagram S k s d))→d∈U := by
  let F := B.1.installedReindex P S k
  let t := fun s=>(F s).map (z s)
  let d := P.chartFromCompatible S k t
  have hT : P.PhysicalPairCompatible S k t :=
    (B.1.installedMotion P S gap k).keeps_chart z hz
  obtain ⟨W,hThere,hEnd⟩ := P.chart_finite_target_tests S k d U oU hHit
  let pick (s : Bool) (r : Rank a) (j : ℕ) : ℕ := ((F s).perm r).symm j
  let R := fun s=>(W s).map (PrintedRawFiniteRead.reassignSource (pick s))
  let Q : List (PrintedRawPairSource (a:=a)) := [false,true].flatMap (fun s =>
    (W s).flatMap (fun q=>q.targetSlots.map (fun v=>⟨s,v.1,pick s v.1 v.2⟩)))
  obtain ⟨A,hA,_,hAnc⟩ := (printedOwnerAndForcedSingletonClosure S P k).closeFinite S Q
  obtain ⟨C,hSub,hFin,hStay⟩ := B.1.freezeTemporaryRawRoster_finite S P k B.2 A.toList
    (fun d hd p hp=>Finset.mem_toList.mpr (hAnc d (Finset.mem_toList.mp hd) p hp))
  refine ⟨⟨C,hFin⟩,R,hSub,?_ ,?_ ,?_⟩
  · intro s q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    have hMatch : (r.reassignSource (pick s)).respectsMatch
        (fun r i j=>(F s).perm r i=j) :=
      (r.reassignSource_respectsMatch _ _).mpr (fun v _=>(Equiv.apply_symm_apply ((F s).perm v.1) v.2))
    apply ((r.reassignSource (pick s)).target_after_iff _ _ hMatch).mp
    apply (r.reassignSource_targetHolds _ _).mpr
    change r.targetHolds (t s)
    rw [←P.chartFromCompatible_reads S k t hT s]
    exact hThere s r hr
  · intro s q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    refine (r.reassignSource_respectsMatch _ _).mpr (fun v hv E hEC=>?_ )
    have hQ : (⟨s,v.1,pick s v.1 v.2⟩ : PrintedRawPairSource (a:=a))∈Q :=
      List.mem_flatMap.mpr ⟨s,by cases s <;> simp,
        List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem hv⟩⟩
    exact (hStay E hEC _ (Finset.mem_toList.mpr (hA _ hQ))).trans
      (Equiv.apply_symm_apply ((F s).perm v.1) v.2)
  · intro e he
    apply hEnd e
    intro s r hr
    exact (r.reassignSource_targetHolds _ _).mp (he s _ (List.mem_map_of_mem hr))

theorem PairWindowSpec.installedHit_of_testsFromFiniteStage
    {L : LadderSystem.{u}} {a : Ordinal.{u}} (P : PairWindowSpec)
    (S : PrintedSchedule L a) (k : Rank a)
    (z : Bool→Diagram (printedDiagramSpec S)) (U : Set (P.ExactPairChart S k))
    (B : TypedPairFinitePackets a) (h : P.testsFromFiniteStage S k z U B) :
    P.chartFromCompatible S k (fun s=>(B.installedReindex P S k s).map (z s))∈U := by
  obtain ⟨K,_,hKU,hAll⟩ := h
  exact hKU (hAll B (fun _=>Finset.Subset.refl _))

#print axioms PairWindowSpec.finiteReads_from_installedHit

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology MeasureTheory
open scoped Classical Topology
noncomputable section

/-- Exact Borel-family clause of the constrained paired matching
argument. The sole existence input is successful finite extensions
for the fixed target bank. Original source compatibility includes
the printed shared, private, and actual class-address conditions. -/
theorem PairWindowSpec.borelMatching_from_installedDensity
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {X : Type v} [MeasurableSpace X]
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (z : X→Bool→Diagram (printedDiagramSpec S)) (hz : Measurable z)
    (hZ : ∀ x,P.PhysicalPairCompatible S k (z x))
    (U : ℕ→Set (P.ExactPairChart S k)) (oU : ∀ n,IsOpen (U n))
    (B₀ : PrintedFiniteTypedPacket (a:=a))
    (step : ∀ x n (B : PrintedFiniteTypedPacket (a:=a)),
      ∃ C : PrintedFiniteTypedPacket (a:=a), C.1.Includes B.1 ∧
        P.chartFromCompatible S k (fun s=>(C.1.installedReindex P S k s).map (z x s))∈U n)
    (V : Set (P.ExactPairChart S k)) (hV : (⋂n,U n)⊆V) :
    ∃ (F : X→P.PhysicalPairMotion S k) (d : X→P.ExactPairChart S k),
      (∀ b r i,Measurable (fun t=>((F t).side b).perm r i)) ∧
      (∀ b r j,Measurable (fun t=>(((F t).side b).perm r).symm j)) ∧
      @Measurable X (P.ExactPairChart S k) _ (borel _) d ∧
      (∀ t b r i j,B₀.1.stableVertex P S k r b i j→((F t).side b).perm r i=j) ∧
      (∀ t b,P.exactChartDiagram S k b (d t)=((F t).side b).map (z t b)) ∧
      ∀ t,d t∈V := by
  let _ : Countable (Rank a) := hc
  let _ (r : Rank a) : PolishSpace ((printedDiagramSpec S).shape r).Entry := shapeEntryPolish _
  let _ (r : Rank a) : BorelSpace ((printedDiagramSpec S).shape r).Entry := by
    cases (printedDiagramSpec S).shape r <;> infer_instance
  let _ : BorelSpace (Diagram (printedDiagramSpec S)) := inferInstanceAs
    (BorelSpace (∀ r : Rank a,ℕ→((printedDiagramSpec S).shape r).Entry))
  let _ : PolishSpace Bool := by
    let e : Bool→ℕ := fun b=>if b then 1 else 0
    have he : Continuous e := continuous_of_discreteTopology
    have hi : Injective e := by intro a b h; cases a <;> cases b <;> simp_all [e]
    exact (he.isClosedEmbedding hi).polishSpace
  let _ : BorelSpace (Bool→Diagram (printedDiagramSpec S)) := inferInstance
  have hCert (x n) (B : PrintedFiniteTypedPacket (a:=a)) :
      ∃ C : PrintedPairedCylinderCertificate S P k,
        C.packet.1.Includes B.1 ∧ z x∈C.source ∧ C.target⊆U n := by
    obtain ⟨A,hAB,hU⟩ := step x n B
    obtain ⟨C,R,hCA,hReads,hStable,hTarget⟩ := P.finiteReads_from_installedHit
      S k gap (z x) (hZ x) (U n) (oU n) A hU
    exact ⟨⟨C,R,hStable⟩,TypedPairFinitePackets.includes_trans hAB hCA,hReads,hTarget⟩
  obtain ⟨F,hFor,hBack,hInitial,hExists⟩ :=
    printedBorelPairedMatching_from_finite_certificates S P k hc gap z hz hZ U B₀ hCert
  let Z (x : X) (b : Bool) := ((F x).side b).map (z x b)
  let d (x : X) := P.chartFromCompatible S k (Z x)
  have hRaw (x : X) : P.PhysicalPairCompatible S k (Z x) := (F x).keeps_chart (z x) (hZ x)
  have hZMeas : Measurable Z := measurable_pi_iff.mpr (fun b=>
    RawReindexing.variable_map_measurable (fun x=>(F x).side b) (hFor b) (hBack b)
      (fun x=>z x b) ((measurable_pi_apply b).comp hz))
  let _ : MeasurableSpace (P.ExactPairChart S k) := borel _
  let _ : BorelSpace (P.ExactPairChart S k) := ⟨rfl⟩
  have hdMeas : Measurable d := (P.chartFromCompatible_continuous S k).measurable.comp hZMeas
  refine ⟨F,d,hFor,hBack,hdMeas,hInitial,fun x=>P.chartFromCompatible_reads S k _ (hRaw x),?_⟩
  intro x
  obtain ⟨x',hx',hU⟩ := hExists x
  have he : d x=x' := P.exactChartDiagram_injective S k
    (funext (fun b=>(P.chartFromCompatible_reads S k _ (hRaw x) b).trans (hx' b).symm))
  rw [he]
  exact hV (mem_iInter.mpr hU)

theorem PairWindowSpec.borelMatching_from_finiteStages
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {X : Type v} [MeasurableSpace X]
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (z : X→Bool→Diagram (printedDiagramSpec S)) (hz : Measurable z)
    (hZ : ∀ x,P.PhysicalPairCompatible S k (z x))
    (U : ℕ→Set (P.ExactPairChart S k)) (oU : ∀ n,IsOpen (U n))
    (B₀ : PrintedFiniteTypedPacket (a:=a))
    (step : ∀ x n (B : PrintedFiniteTypedPacket (a:=a)),
      ∃ C : PrintedFiniteTypedPacket (a:=a), C.1.Includes B.1 ∧
        P.testsFromFiniteStage S k (z x) (U n) C.1)
    (V : Set (P.ExactPairChart S k)) (hV : (⋂n,U n)⊆V) :
    ∃ (F : X→P.PhysicalPairMotion S k) (d : X→P.ExactPairChart S k),
      (∀ b r i,Measurable (fun t=>((F t).side b).perm r i)) ∧
      (∀ b r j,Measurable (fun t=>(((F t).side b).perm r).symm j)) ∧
      @Measurable X (P.ExactPairChart S k) _ (borel _) d ∧
      (∀ t b r i j,B₀.1.stableVertex P S k r b i j→((F t).side b).perm r i=j) ∧
      (∀ t b,P.exactChartDiagram S k b (d t)=((F t).side b).map (z t b)) ∧
      ∀ t,d t∈V := by
  refine P.borelMatching_from_installedDensity S k hc gap z hz hZ U oU B₀ ?_ V hV
  intro x n B
  obtain ⟨C,hC,hU⟩ := step x n B
  exact ⟨C,hC,P.installedHit_of_testsFromFiniteStage S k (z x) (U n) C.1 hU⟩

#print axioms PairWindowSpec.borelMatching_from_installedDensity
#print axioms PairWindowSpec.borelMatching_from_finiteStages

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000

/-- A Borel input family in the actual chart has no separate raw
compatibility proof to supply. The output chart and the motion use
the very same forward and inverse index readings. -/
theorem PairWindowSpec.borelChartMatching_from_finiteStages
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {X : Type v} [MeasurableSpace X]
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (Z : X→P.ExactPairChart S k)
    (hZ : @Measurable X (P.ExactPairChart S k) _ (borel _) Z)
    (U : ℕ→Set (P.ExactPairChart S k)) (oU : ∀ n,IsOpen (U n))
    (B₀ : PrintedFiniteTypedPacket (a:=a))
    (step : ∀ x n (B : PrintedFiniteTypedPacket (a:=a)),
      ∃ C : PrintedFiniteTypedPacket (a:=a), C.1.Includes B.1 ∧
        P.testsFromFiniteStage S k (fun s=>P.exactChartDiagram S k s (Z x)) (U n) C.1)
    (V : Set (P.ExactPairChart S k)) (hV : (⋂n,U n)⊆V) :
    ∃ (F : X→P.PhysicalPairMotion S k) (d : X→P.ExactPairChart S k),
      (∀ b r i,Measurable (fun t=>((F t).side b).perm r i)) ∧
      (∀ b r j,Measurable (fun t=>(((F t).side b).perm r).symm j)) ∧
      @Measurable X (P.ExactPairChart S k) _ (borel _) d ∧
      (∀ t b r i j,B₀.1.stableVertex P S k r b i j→((F t).side b).perm r i=j) ∧
      (∀ t b,P.exactChartDiagram S k b (d t)=((F t).side b).map (P.exactChartDiagram S k b (Z t))) ∧
      ∀ t,d t∈V := by
  let _ : Countable (Rank a) := hc
  let _ (r : Rank a) : PolishSpace ((printedDiagramSpec S).shape r).Entry := shapeEntryPolish _
  let _ (r : Rank a) : BorelSpace ((printedDiagramSpec S).shape r).Entry := by
    cases (printedDiagramSpec S).shape r <;> infer_instance
  let _ : BorelSpace (Diagram (printedDiagramSpec S)) := inferInstanceAs
    (BorelSpace (∀ r : Rank a,ℕ→((printedDiagramSpec S).shape r).Entry))
  let _ : MeasurableSpace (P.ExactPairChart S k) := borel _
  let _ : BorelSpace (P.ExactPairChart S k) := ⟨rfl⟩
  let z (t : X) (s : Bool) := P.exactChartDiagram S k s (Z t)
  have hz : Measurable z := measurable_pi_iff.mpr
    (fun s=>(P.exactChartDiagram_continuous S k s).measurable.comp hZ)
  exact P.borelMatching_from_finiteStages S k hc gap z hz
    (fun t=>P.rawPairCompatible_of_chart S k (Z t)) U oU B₀ step V hV

#print axioms PairWindowSpec.borelChartMatching_from_finiteStages
end
end InvariantsUniversality.Chapter4.Interval



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

local instance : TopologicalSpace (Equiv.Perm ℕ) :=
  InvariantsUniversality.PolishPermutation.permTopology

/-- A finite source witness tests the literal printed chart under
any packet completion. -/
theorem PrintedPairedCylinderCertificate.chartOfPacket_mem
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} (c : PrintedPairedCylinderCertificate S P k)
    (gap : PrintedWidthTwo (L:=L) a)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (hc : z∈c.source) (U : Set (P.ExactPairChart S k)) (hU : c.target⊆U)
    (D : TypedPairFinitePackets a) (hD : D.Includes c.packet.1) :
    P.chartFromCompatible S k (fun b=>(D.installedReindex P S k b).map (z b))∈U := by
  obtain ⟨K,_,hKU,hK⟩ := c.certifies gap z hz U hc hU
  exact hKU (hK D hD)

/-- The topological conclusion of the literal paired matcher.
The two hypotheses still to discharge are independent: legal
finite packets form a pointwise neighborhood basis, and the
port compiler refines a packet into each requested test.
No density or global selection is a premise. -/
theorem PairWindowSpec.denseGdelta_matching_from_packets
    {L : LadderSystem.{u}} {a : Ordinal.{u}} [Countable (Rank a)]
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (gap : PrintedWidthTwo (L:=L) a)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (U : ℕ→Set (P.ExactPairChart S k)) (hOpen : ∀ n,IsOpen (U n))
    (basis : ∀ O : Set (P.PolishMatchingCarrier S k),IsOpen O → O.Nonempty →
      ∃ B : PrintedFiniteTypedPacket (a:=a), ∀ D : TypedPairFinitePackets a,D.Includes B.1 →
        (D.installedMotion P S gap k).toPolish∈O)
    (step : ∀ n (B : PrintedFiniteTypedPacket (a:=a)),
      ∃ c : PrintedPairedCylinderCertificate S P k,c.packet.1.Includes B.1 ∧ z∈c.source ∧ c.target⊆U n) :
    ∃ G : Set (P.PolishMatchingCarrier S k), Dense G ∧ IsGδ G ∧
      ∀ f∈G,∃ d : P.ExactPairChart S k,
        (∀ b,P.exactChartDiagram S k b d=(f.toMotion.side b).map (z b)) ∧ ∀ n,d∈U n := by
  let : PolishSpace (P.PolishMatchingCarrier S k) := P.polishMatchingCarrier_polish S k
  let E (f : P.PolishMatchingCarrier S k) :=
    P.chartFromCompatible S k (fun b=>(f.toMotion.side b).map (z b))
  let G (n : ℕ) := E ⁻¹' U n
  have hG (n : ℕ) : IsOpen (G n) :=
    (hOpen n).preimage (PairWindowSpec.PolishMatchingCarrier.continuous_chart z)
  have hDense (n : ℕ) : Dense (G n) := by
    rw [dense_iff_inter_open]
    intro O hO ho
    obtain ⟨B,hB⟩ := basis O hO ho
    obtain ⟨c,hCB,hc,hCU⟩ := step n B
    let D := c.packet.1
    let f := (D.installedMotion P S gap k).toPolish
    have hf : f∈O := hB D hCB
    have hChart : E f=P.chartFromCompatible S k (fun b=>(D.installedReindex P S k b).map (z b)) := by
      have he := (P.motionEquivPolish S k).left_inv (D.installedMotion P S gap k)
      change f.toMotion=D.installedMotion P S gap k at he
      dsimp only [E]
      rw [he]
      rfl
    have hF : f∈G n := by
      change E f∈U n
      rw [hChart]
      exact c.chartOfPacket_mem gap z hz hc (U n) hCU D (fun _=>Finset.Subset.refl _)
    exact ⟨f,hf,hF⟩
  refine ⟨⋂ n,G n,dense_iInter_of_isOpen hG hDense,IsGδ.iInter_of_isOpen hG,?_⟩
  intro f hf
  have hF := f.toMotion.keeps_chart z hz
  exact ⟨E f,P.chartFromCompatible_reads S k _ hF,fun n=>(mem_iInter.mp hf n)⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.denseGdelta_matching_from_packets



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

local instance : TopologicalSpace (Equiv.Perm ℕ) :=
  InvariantsUniversality.PolishPermutation.permTopology

/-- The literal finite paired packets refine every nonempty
pointwise open set of all legal paired reindexings. In particular
this is not density in the closure of only the constructed moves. -/
theorem PairWindowSpec.PolishMatchingCarrier.finitePackets_basis
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {P : PairWindowSpec} {S : PrintedSchedule L a}
    {k : Rank a} (gap : PrintedWidthTwo (L:=L) a)
    (O : Set (P.PolishMatchingCarrier S k)) (hO : IsOpen O) (hNonempty : O.Nonempty) :
    ∃ B : PrintedFiniteTypedPacket (a:=a),∀ D : TypedPairFinitePackets a,D.Includes B.1 →
      (D.installedMotion P S gap k).toPolish∈O := by
  obtain ⟨m,hm⟩ := hNonempty
  obtain ⟨Q,hQ,hSubset⟩ := InvariantsUniversality.PolishPermutation.exists_forwardCoordCylinder_subset m hm hO
  let toRaw (d : Bool × Rank a × ℕ) : PrintedRawPairSource (a:=a) := ⟨d.1,d.2.1,d.2.2⟩
  let A := hQ.toFinset.toList.map toRaw
  obtain ⟨R,hR,_,hAnc⟩ := (printedOwnerAndForcedSingletonClosure S P k).closeFinite S A
  obtain ⟨B,hStable⟩ := printedFinitePacket_interpolates_legalMotion m.toMotion gap R hAnc
  refine ⟨B,?_⟩
  intro D hD
  apply hSubset
  apply (m.mem_forwardCylinder_iff _ Q).2
  intro b r i hq
  have hMem : (⟨b,r,i⟩ : PrintedRawPairSource (a:=a))∈R := by
    apply hR
    exact List.mem_map_of_mem (Finset.mem_toList.mpr (hQ.mem_toFinset.mpr hq))
  exact hStable ⟨b,r,i⟩ hMem D hD

/-- At the genuine paired Polish action, the only remaining
mathematical obligation is its single finite-cylinder compiler. -/
theorem PairWindowSpec.denseGdelta_matching_from_exactFiniteStep
    {L : LadderSystem.{u}} {a : Ordinal.{u}} [Countable (Rank a)]
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k : Rank a)
    (gap : PrintedWidthTwo (L:=L) a)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (U : ℕ→Set (P.ExactPairChart S k)) (hOpen : ∀ n,IsOpen (U n))
    (step : ∀ n (B : PrintedFiniteTypedPacket (a:=a)),
      ∃ c : PrintedPairedCylinderCertificate S P k,c.packet.1.Includes B.1 ∧ z∈c.source ∧ c.target⊆U n) :
    ∃ G : Set (P.PolishMatchingCarrier S k), Dense G ∧ IsGδ G ∧
      ∀ f∈G,∃ d : P.ExactPairChart S k,
        (∀ b,P.exactChartDiagram S k b d=(f.toMotion.side b).map (z b)) ∧ ∀ n,d∈U n :=
  P.denseGdelta_matching_from_packets S k gap z hz U hOpen
    (PairWindowSpec.PolishMatchingCarrier.finitePackets_basis gap) step

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.PolishMatchingCarrier.finitePackets_basis
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.denseGdelta_matching_from_exactFiniteStep



namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

local instance : TopologicalSpace (Equiv.Perm ℕ) :=
  InvariantsUniversality.PolishPermutation.permTopology

/-- Coordinate and inverse-coordinate measurability is the
actual Borel sigma-field of the Polish pair matching space,
not a substitute sigma-field on an unverified action carrier. -/
theorem PairWindowSpec.PhysicalPairMotion.measurable_toPolish
    {L : LadderSystem.{u}} {a : Ordinal.{u}} [Countable (Rank a)]
    {S : PrintedSchedule L a} {P : PairWindowSpec} {k : Rank a}
    {X : Type v} [MeasurableSpace X] (F : X→P.PhysicalPairMotion S k)
    (hf : ∀ b r i,Measurable (fun t=>((F t).side b).perm r i))
    (hg : ∀ b r j,Measurable (fun t=>(((F t).side b).perm r).symm j)) :
    @Measurable X (P.PolishMatchingCarrier S k) _ (borel (P.PolishMatchingCarrier S k))
      (fun x=>(F x).toPolish) := by
  let Y := P.PolishMatchingCarrier S k
  let : PolishSpace Y := P.polishMatchingCarrier_polish S k
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let Index := Bool×Bool×Rank a×ℕ
  let : Countable Index := inferInstanceAs (Countable (Bool×Bool×Rank a×ℕ))
  let : BorelSpace (Index→ℕ) := Pi.borelSpace
  let code (f : Y) (d : Index) : ℕ :=
    if d.1 then ((f.val d.2.1).val d.2.2.1).symm d.2.2.2
    else (f.val d.2.1).val d.2.2.1 d.2.2.2
  have hCont : Continuous code := by
    apply continuous_pi
    rintro ⟨sw,b,r,j⟩
    cases sw
    · exact (printedPairParentPermutations_coord S b r j).comp continuous_subtype_val
    · exact (printedPairParentPermutations_inverseCoord S b r j).comp continuous_subtype_val
  have hInj : Injective code := by
    intro f g h
    apply Subtype.ext
    funext b
    apply Subtype.ext
    funext r
    exact Equiv.ext fun j=>congrFun h (false,b,r,j)
  apply (hCont.measurableEmbedding hInj).measurable_comp_iff.1
  apply measurable_pi_iff.mpr
  rintro ⟨sw,b,r,j⟩
  cases sw
  · exact hf b r j
  · exact hg b r j

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PairWindowSpec.PhysicalPairMotion.measurable_toPolish

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology MeasureTheory
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1800000

local instance : TopologicalSpace (Equiv.Perm ℕ) :=
  InvariantsUniversality.PolishPermutation.permTopology

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a}

/-- Pointwise hypotheses for the constrained paired matching lemma.
The local trials are the three finite extension rules on the actual source;
the payload sections keep precisely the old bottom owners held. -/
structure PrintedPairedMatchingHypotheses (x : Bool→Diagram (printedDiagramSpec S))
    (U : ℕ→Set (P.ExactPairChart S k)) : Prop where
  compatible : P.PhysicalPairCompatible S k x
  distinct : P.PointOwnersDistinct S k x
  payloadSections : ∀ n (B : PrintedFiniteTypedPacket (a:=a))
    (A : Finset (PrintedRawPairSource (a:=a))),
    Dense ((fun q=>(P.selectedPayloadSplit S k A).symm
      (((P.selectedPayloadSplit S k A) (PrintedActualOldPathSeed.temporaryChart (B:=B.1) (z:=x))).1,q)) ⁻¹' U n)
  localTrials : ∀ n (B : PrintedFiniteTypedPacket (a:=a))
    (T : PrintedPairedChronologicalBlueprint S P k x B.1 (U n)),T.LiteralTrials

theorem PrintedPairedMatchingHypotheses.finite_hit
    {x : Bool→Diagram (printedDiagramSpec S)} {U : ℕ→Set (P.ExactPairChart S k)}
    (H : PrintedPairedMatchingHypotheses (S:=S) (P:=P) (k:=k) x U)
    (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a) (hOpen : ∀ n,IsOpen (U n))
    (n : ℕ) (B : PrintedFiniteTypedPacket (a:=a)) :
    ∃ C : PrintedFiniteTypedPacket (a:=a),C.1.Includes B.1 ∧ P.testsFromFiniteStage S k x (U n) C.1 :=
  printedPaired_finiteDensity_of_literalTrials S P k x H.compatible H.distinct hc gap
    B.1 B.2 (U n) (hOpen n) (H.payloadSections n B) (H.localTrials n B)

theorem PrintedPairedMatchingHypotheses.denseGdelta
    {x : Bool→Diagram (printedDiagramSpec S)} {U : ℕ→Set (P.ExactPairChart S k)}
    (H : PrintedPairedMatchingHypotheses (S:=S) (P:=P) (k:=k) x U)
    (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a) (hOpen : ∀ n,IsOpen (U n))
    (V : Set (P.ExactPairChart S k)) (hV : (⋂ n,U n)⊆V) :
    ∃ G : Set (P.PolishMatchingCarrier S k), Dense G ∧ IsGδ G ∧
      ∀ f∈G,∃ d : P.ExactPairChart S k,
        (∀ b,P.exactChartDiagram S k b d=(f.toMotion.side b).map (x b)) ∧ d∈V := by
  let _ : Countable (Rank a) := hc
  have step (n : ℕ) (B : PrintedFiniteTypedPacket (a:=a)) :
      ∃ c : PrintedPairedCylinderCertificate S P k,c.packet.1.Includes B.1 ∧ x∈c.source ∧ c.target⊆U n := by
    obtain ⟨C,hC,hTest⟩ := H.finite_hit hc gap hOpen n B
    obtain ⟨D,R,hD,hReads,hStable,hTarget⟩ := P.finiteReads_from_installedHit S k gap x H.compatible
      (U n) (hOpen n) C (P.installedHit_of_testsFromFiniteStage S k x (U n) C.1 hTest)
    exact ⟨⟨D,R,hStable⟩,TypedPairFinitePackets.includes_trans hC hD,hReads,hTarget⟩
  obtain ⟨G,hD,hG,hM⟩ := P.denseGdelta_matching_from_exactFiniteStep S k gap x H.compatible U hOpen step
  refine ⟨G,hD,hG,?_⟩
  intro f hf
  obtain ⟨d,hRead,hMem⟩ := hM f hf
  exact ⟨d,hRead,hV (mem_iInter.mpr hMem)⟩

theorem printedPairedMatching_borel {X : Type v} [MeasurableSpace X]
    (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (z : X→Bool→Diagram (printedDiagramSpec S)) (hz : Measurable z)
    (U : ℕ→Set (P.ExactPairChart S k)) (hOpen : ∀ n,IsOpen (U n))
    (H : ∀ t,PrintedPairedMatchingHypotheses (S:=S) (P:=P) (k:=k) (z t) U)
    (B₀ : PrintedFiniteTypedPacket (a:=a))
    (V : Set (P.ExactPairChart S k)) (hV : (⋂ n,U n)⊆V) :
    ∃ (F : X→P.PhysicalPairMotion S k) (d : X→P.ExactPairChart S k),
      @Measurable X (P.PolishMatchingCarrier S k) _ (borel _) (fun t=>(F t).toPolish) ∧
      @Measurable X (P.ExactPairChart S k) _ (borel _) d ∧
      (∀ t b r i j,B₀.1.stableVertex P S k r b i j→((F t).side b).perm r i=j) ∧
      (∀ t b,P.exactChartDiagram S k b (d t)=((F t).side b).map (z t b)) ∧
      ∀ t,d t∈V := by
  obtain ⟨F,d,hF,hG,hD,hInitial,hRead,hV'⟩ := P.borelMatching_from_finiteStages S k hc gap
    z hz (fun t=>(H t).compatible) U hOpen B₀ (fun t=>(H t).finite_hit hc gap hOpen) V hV
  let _ : Countable (Rank a) := hc
  exact ⟨F,d,PairWindowSpec.PhysicalPairMotion.measurable_toPolish F hF hG,hD,hInitial,hRead,hV'⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedMatchingHypotheses.finite_hit
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedMatchingHypotheses.denseGdelta
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairedMatching_borel
