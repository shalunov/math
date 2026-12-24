import IUMarkedSoleckiFinitePatternStock
import IUMarkedFreezeShaniStock
import IUMarkedModelClassificationThresholdStock
import IUTallTailClosedBankGenericStock
import IUMarkedSoleckiDichotomyStock
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import PrintedClassHitTestIncidence843
import MarkedFinal
import Mathlib.Data.Nat.Bitwise
import Mathlib.Topology.Homeomorph.Lemmas
import IUOrdinaryBorelCompactDecomposition
import IUCompactFibreOpenHits
import IUBorelCategoryStock
import LNEnumerate
import Mathlib.Topology.Order.Compact
import Mathlib.Probability.ProductMeasure
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.CompactOpen
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.Pi
import JPCube
import IUHyperfiniteSectionApproxStock
import IUMarkedExhaustionMetricStock
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Nat
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import PrintedRawUltrafilterFlip845
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open Set Function Filter MeasureTheory TopologicalSpace
open JPCube (Cantor)
open scoped Topology
noncomputable section

/-- The only descriptive hypothesis is analyticity of the literal bit tape. -/
structure AnalyticNatIdeal where
  small : Set ℕ → Prop
  finite : ∀ s : Set ℕ, s.Finite → small s
  mono : ∀ a b, a ⊆ b → small b → small a
  union : ∀ a b, small a → small b → small (a ∪ b)
  proper : ¬ small univ
  analytic : AnalyticSet {x : Cantor | small (support x)}

def RKRowMap (I : AnalyticNatIdeal) (r : ℕ→ℕ×ℕ) : Prop :=
  ∀ D : Set (ℕ×ℕ), ExhaustionRoster.FiniteRows D ↔ I.small (r ⁻¹' D)

theorem idealCode_finite_invariant (I : AnalyticNatIdeal) {x y : Cantor} (h : CubeTrace.E0 x y) :
    I.small (support x) ↔ I.small (support y) := by
  have go {a b : Cantor} (hd : {j | a j ≠ b j}.Finite) (hA : I.small (support a)) :
      I.small (support b) := by
    apply I.mono _ _ ?_ (I.union _ _ hA (I.finite _ hd))
    intro j hj
    by_cases he : a j = b j
    · exact Or.inl (he.trans hj)
    · exact Or.inr he
  exact ⟨go h,go (h.subset fun _ hn he => hn he.symm)⟩

theorem e0_bp_zero_one {A : Set Cantor} (hA : BaireMeasurableSet A)
    (hInv : ∀ x y : Cantor, CubeTrace.E0 x y → (x∈A ↔ y∈A)) :
    IsMeagre A ∨ A ∈ residual Cantor := by
  let e := Homeomorph.funUnique Unit Cantor
  have hB : BaireMeasurableSet (e ⁻¹' A) :=
    BaireMeasurableSet.preimage e.continuous e.isOpenMap hA
  rcases bank_zero_one hB (fun x y h => hInv (e x) (e y) (h ())) with h | h
  · left
    have hp := h.preimage_of_isOpenMap e.symm.continuous e.symm.isOpenMap
    have hset : e.symm ⁻¹' (e ⁻¹' A) = A := by ext x; simp
    rwa [hset] at hp
  · right
    have hp := (tendsto_residual_of_isOpenMap e.symm.continuous e.symm.isOpenMap).eventually h
    have hset : e.symm ⁻¹' (e ⁻¹' A) = A := by ext x; simp
    change e.symm ⁻¹' (e ⁻¹' A) ∈ residual Cantor at hp
    rwa [hset] at hp

theorem idealCodes_meagre (I : AnalyticNatIdeal) : IsMeagre {x : Cantor | I.small (support x)} := by
  let : PolishSpace Cantor := PolishSpace.mk
  let A := {x : Cantor | I.small (support x)}
  have hf : BaireMeasurableSet A := Chapter4.AnalyticBaire.analytic_baire I.analytic
  rcases e0_bp_zero_one hf (fun _ _ h => idealCode_finite_invariant I h) with hm | hr
  · exact hm
  · have hr' := residual_preimage_open bitComplement.continuous bitComplement.isOpenMap hr
    let : Nonempty Cantor := ⟨fun _ => false⟩
    obtain ⟨a,ha,hac⟩ := (dense_of_mem_residual (inter_mem hr hr')).nonempty
    have hBoth := I.union _ _ ha hac
    rw [support_complement,union_compl_self] at hBoth
    exact (I.proper hBoth).elim

structure IdealBlocks (I : AnalyticNatIdeal) where
  cut : ℕ → ℕ
  cut_zero : cut 0 = 0
  strict_cut : StrictMono cut
  finite_whole : ∀ s : Set ℕ, I.small s → {i | Ico (cut i) (cut (i+1)) ⊆ s}.Finite

theorem exists_idealBlocks (I : AnalyticNatIdeal) : Nonempty (IdealBlocks I) := by
  classical
  let A := {x : Cantor | I.small (support x)}
  have hM : IsMeagre A := idealCodes_meagre I
  obtain ⟨C,hC,hCG,hCd⟩ := mem_residual.mp hM
  obtain ⟨U,hU,hUC⟩ := hCG.eq_iInter_nat
  have hUd (i : ℕ) : Dense (U i) := hCd.mono (hUC ▸ iInter_subset U i)
  let V (i : ℕ) := ⋂ j ∈ (Finset.range (i+1) : Set ℕ), U j
  have hV (i : ℕ) : IsOpen (V i) :=
    (Finset.range (i+1)).finite_toSet.isOpen_biInter (fun j _ => hU j)
  have hVd (i : ℕ) : Dense (V i) :=
    dense_biInter_of_isOpen (fun j _ => hU j)
      (Finset.range (i+1)).finite_toSet.countable (fun j _ => hUd j)
  choose w l hl hW using fun i n => finite_common_block (V i) (hV i) (hVd i) n
  let cut : ℕ → ℕ := Nat.rec 0 fun i n => n + l i n
  have ht (i : ℕ) : cut (i+1) = cut i + l i (cut i) := rfl
  have hs : StrictMono cut := strictMono_nat_of_lt_succ fun i => by rw [ht]; exact Nat.lt_add_of_pos_right (hl i _)
  refine ⟨⟨cut,rfl,hs,?_⟩⟩
  intro s hsI
  let B := {i | Ico (cut i) (cut (i+1)) ⊆ s}
  by_contra hi
  let g : Cantor := fun j => @decide (∃ i ∈ B,
    j ∈ Ico (cut i) (cut (i+1)) ∧ w i (cut i) (j - cut i) = true) (Classical.propDecidable _)
  have hgs : support g ⊆ s := by
    intro j hj
    simp only [support,mem_ofPred_eq,g,decide_eq_true_eq] at hj
    obtain ⟨i,hi,hj',_⟩ := hj
    exact hi hj'
  have hgI : I.small (support g) := I.mono _ _ hgs hsI
  have hgV (i : ℕ) (hiB : i ∈ B) : g ∈ V i := by
    apply hW i (cut i) g
    intro k hk
    have hin : cut i + k ∈ Ico (cut i) (cut (i+1)) := ⟨by omega,by rw [ht]; omega⟩
    cases hval : w i (cut i) k
    · simp only [g,decide_eq_false_iff_not]
      rintro ⟨j,hj,hj',hw⟩
      have he : i = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have h' := hs.monotone (Nat.succ_le_of_lt h)
          exact (not_lt_of_ge (h'.trans hj'.1)) hin.2
        · have h' := hs.monotone (Nat.succ_le_of_lt h)
          exact (not_lt_of_ge (h'.trans hin.1)) hj'.2
      subst j
      simp only [Nat.add_sub_cancel_left,hval,Bool.false_eq_true] at hw
    · simp only [g,decide_eq_true_eq]
      exact ⟨i,hiB,hin,by simpa only [Nat.add_sub_cancel_left] using hval⟩
  have hCg : g ∈ C := by
    rw [hUC]
    apply mem_iInter.mpr
    intro j
    obtain ⟨i,hiB,hji⟩ := (show B.Infinite from hi).exists_notMem_finset (Finset.range j)
    exact mem_iInter.mp (mem_iInter.mp (hgV i hiB) j) (Finset.mem_range.mpr (by
      have hje : j ≤ i := Nat.le_of_not_gt fun h => hji (Finset.mem_range.mpr h)
      omega))
  exact (hC hCg) hgI

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.idealCodes_meagre
#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.exists_idealBlocks

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

def project (S : Set ℕ) (x : Cantor) : S→Bool := fun i=>x i.val

def Small (I : AnalyticNatIdeal) (A : Set Cantor) : Prop :=
  ∃ S : Set ℕ,I.small S ∧ IsMeagre (project S '' A)

structure SmallWitness (I : AnalyticNatIdeal) (A : Set Cantor) where
  S : Set ℕ
  ideal : I.small S
  tests : ℕ→Set (S→Bool)
  open_test : ∀ n,IsOpen (tests n)
  dense_test : ∀ n,Dense (tests n)
  decreasing : Antitone tests
  avoid : Disjoint (project S '' A) (⋂ n,tests n)

theorem smallWitness_exists (I : AnalyticNatIdeal) {A : Set Cantor} (h : Small I A) :
    Nonempty (SmallWitness I A) := by
  obtain ⟨S,hS,hM⟩ := h
  obtain ⟨U,hU,gU,dU⟩ := mem_residual.mp hM
  obtain ⟨V,oV,rfl⟩ := gU.eq_iInter_nat
  let W (n : ℕ) := ⋂ k ∈ (Finset.range (n+1) : Set ℕ),V k
  have oW n : IsOpen (W n) := (Finset.range (n+1)).finite_toSet.isOpen_biInter fun j _=>oV j
  have dW n : Dense (W n) := dU.mono (fun _ hy=>mem_iInter.mpr
      (fun j=>mem_iInter.mpr fun _=>mem_iInter.mp hy j))
  have hW : Antitone W := fun n m hnm x hx=>mem_iInter.mpr fun k=>mem_iInter.mpr fun hk=>
    mem_iInter.mp (mem_iInter.mp hx k)
      (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (Nat.succ_le_succ hnm)))
  apply Nonempty.intro
  refine ⟨S,hS,W,oW,dW,hW,?_⟩
  refine disjoint_left.mpr fun x hA hW=>hU (mem_iInter.mpr fun j=>?_ ) hA
  exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hW j) j)
    (Finset.mem_range.mpr (Nat.lt_succ_self j))

structure ForcingPattern (S : Set ℕ) (U : Set (S→Bool)) where
  sites : Finset ℕ
  bits : ℕ→Bool
  in_support : (↑sites : Set ℕ) ⊆ S
  forces : ∀ y : S→Bool,(∀ i : S,i.val∈sites→y i=bits i.val) → y∈U

theorem forcingPattern_exists (S : Set ℕ) (F : Finset ℕ) {U : Set (S→Bool)}
    (oU : IsOpen U) (dU : Dense U) :
    ∃ P : ForcingPattern S U,Disjoint P.sites F := by
  let E : Finset S := F.preimage Subtype.val Subtype.val_injective.injOn
  obtain ⟨D,hDE,a,hD⟩ := finite_pattern_away E oU dU
  let val (i : ℕ) := if h : i∈S then a ⟨i,h⟩ else false
  let sites := D.image Subtype.val
  refine ⟨⟨sites,val,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.property
  · intro y hy
    apply hD
    intro i hi
    have he := hy i (Finset.mem_image_of_mem Subtype.val hi)
    simpa [val,i.property] using he
  · refine Finset.disjoint_left.mpr fun i hi hf=>?_ 
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.disjoint_left.mp hDE hj (Finset.mem_preimage.mpr hf)

variable {I : AnalyticNatIdeal} {A : ℕ→Set Cantor} (W : ∀ n,SmallWitness I (A n))

structure Cell (r : ℕ) where
  patterns : ∀ i : Fin (r+1), ForcingPattern (W i.val).S ((W i.val).tests r)

namespace Cell
def sites {r : ℕ} (C : Cell W r) : Finset ℕ := Finset.univ.biUnion (fun i=>(C.patterns i).sites)

theorem pattern_sites {r : ℕ} (C : Cell W r) (i : Fin (r+1)) :
    (C.patterns i).sites ⊆ C.sites W :=
  fun _ hk=>Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hk⟩

theorem exists_avoiding (r : ℕ) (F : Finset ℕ) :
    ∃ C : Cell W r,Disjoint (C.sites W) F := by
  choose C hC using fun i : Fin (r+1)=>
    forcingPattern_exists (W i.val).S F ((W i.val).open_test r) ((W i.val).dense_test r)
  refine ⟨⟨C⟩,Finset.disjoint_left.mpr fun i hi hF=>?_⟩
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
  exact Finset.disjoint_left.mp (hC j) hj hF

theorem sites_support {r : ℕ} (C : Cell W r) :
    (↑(C.sites W) : Set ℕ) ⊆ ⋃ n ∈ (Finset.range (r+1) : Set ℕ),(W n).S := by
  intro j hj
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hj
  exact mem_iUnion.mpr ⟨i.val,mem_iUnion.mpr ⟨Finset.mem_range.mpr i.isLt,
    (C.patterns i).in_support hi⟩⟩
end Cell

def pickedCell (r : ℕ) (F : Finset ℕ) : Cell W r := (Cell.exists_avoiding W r F).choose

def priorSites : ℕ→Finset ℕ :=
  Nat.rec ∅ fun n F=>F∪(pickedCell W (Nat.unpair n).1 F).sites W

def stageCell (n : ℕ) : Cell W (Nat.unpair n).1 := pickedCell W (Nat.unpair n).1 (priorSites W n)

theorem priorSites_succ (n : ℕ) : priorSites W (n+1)=priorSites W n ∪ (stageCell W n).sites W := rfl

theorem priorSites_mono : Monotone (priorSites W) := by
  apply monotone_nat_of_le_succ
  intro n i hi
  rw [priorSites_succ]
  exact Finset.mem_union_left _ hi

theorem stage_disjoint {n m : ℕ} (h : n<m) :
    Disjoint ((stageCell W n).sites W) ((stageCell W m).sites W) := by
  have hd := (Cell.exists_avoiding W (Nat.unpair m).1 (priorSites W m)).choose_spec
  apply hd.symm.mono_left
  intro i hi
  apply priorSites_mono W (Nat.succ_le_of_lt h)
  rw [priorSites_succ]
  exact Finset.mem_union_right _ hi

def cellFor (p : ℕ×ℕ) : Cell W p.1 :=
  (congrArg Prod.fst (Nat.unpair_pair p.1 p.2)) ▸ stageCell W (Nat.pair p.1 p.2)

theorem Cell.sites_cast {r r' : ℕ} (h : r=r') (C : Cell W r) :
    Cell.sites W (h ▸ C : Cell W r') = C.sites W := by subst r'; rfl

theorem cellFor_sites (p : ℕ×ℕ) :
    (cellFor W p).sites W=(stageCell W (Nat.pair p.1 p.2)).sites W :=
  Cell.sites_cast W _ _

theorem cells_disjoint {p q : ℕ×ℕ} (h : p≠q) :
    Disjoint ((cellFor W p).sites W) ((cellFor W q).sites W) := by
  rw [cellFor_sites,cellFor_sites]
  have he : Nat.pair p.1 p.2≠Nat.pair q.1 q.2 := Nat.pairEquiv.injective.ne h
  rcases lt_or_gt_of_ne he with hlt | hgt
  · exact stage_disjoint W hlt
  · exact (stage_disjoint W hgt).symm

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.smallWitness_exists
#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.cells_disjoint

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open ExhaustionRoster (FiniteRows)
open scoped Classical Topology
noncomputable section

variable {I : AnalyticNatIdeal} {A : ℕ→Set Cantor} (W : ∀ n,SmallWitness I (A n))

private theorem ideal_finiteUnion (F : Finset ℕ) (S : ℕ→Set ℕ) (h : ∀ i,I.small (S i)) :
    I.small (⋃ n ∈ (↑F : Set ℕ),S n) := by
  induction F using Finset.induction_on with
  | empty => simpa using I.finite ∅ finite_empty
  | insert n F hn ih =>
    have e : (⋃ j ∈ (↑(insert n F) : Set ℕ),S j)=S n ∪ ⋃ j∈(↑F : Set ℕ),S j := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        obtain ⟨hj,hS⟩ := mem_iUnion.mp hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inl hS
        · exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hS⟩⟩)
      · rintro (hx|hx)
        · exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨Finset.mem_insert_self _ _,hx⟩⟩
        · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
          obtain ⟨hj,hs⟩ := mem_iUnion.mp hj
          exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_insert_of_mem hj,hs⟩⟩
    rw [e]
    exact I.union _ _ (h n) ih

def cellUnion (D : Set (ℕ×ℕ)) : Set ℕ := ⋃ p∈D,(↑((cellFor W p).sites W) : Set ℕ)

theorem cellUnion_small_of_bounded {D : Set (ℕ×ℕ)} (hD : FiniteRows D) :
    I.small (cellUnion W D) := by
  obtain ⟨n,hn⟩ := hD
  apply I.mono _ _ ?_ (ideal_finiteUnion (Finset.range n) (fun i=>(W i).S) (fun i=>(W i).ideal))
  intro j hj
  obtain ⟨p,hp⟩ := mem_iUnion.mp hj
  obtain ⟨hp,hj⟩ := mem_iUnion.mp hp
  obtain ⟨l,hl⟩ := mem_iUnion.mp (Cell.sites_support W _ hj)
  obtain ⟨hl,hkl⟩ := mem_iUnion.mp hl
  exact mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨Finset.mem_range.mpr
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans_lt (hn p hp)),hkl⟩⟩

theorem cell_site_unique (p q : ℕ×ℕ) (j : ℕ)
    (hp : j∈(cellFor W p).sites W) (hq : j∈(cellFor W q).sites W) : p=q := by
  by_contra h
  exact Finset.disjoint_left.mp (cells_disjoint W h) hp hq

theorem high_cell_avoids_finite {D : Set (ℕ×ℕ)} (hD : ¬ FiniteRows D)
    (L : Finset ℕ) (n : ℕ) :
    ∃ p∈D,n≤p.1 ∧ Disjoint L ((cellFor W p).sites W) := by
  let r (j : ℕ) : ℕ :=
    if h : ∃ p : ℕ×ℕ,j∈(cellFor W p).sites W then h.choose.1 else 0
  let k := max n (L.sup r+1)
  have he : ∃ p∈D,k≤p.1 := by
    by_contra! h
    exact hD ⟨k,h⟩
  obtain ⟨p,hp,hp'⟩ := he
  refine ⟨p,hp,(le_max_left _ _).trans hp',Finset.disjoint_left.mpr fun j hj hcell=>?_⟩
  have hExists : ∃ q : ℕ×ℕ,j∈(cellFor W q).sites W := ⟨p,hcell⟩
  have heq := cell_site_unique W p hExists.choose j hcell hExists.choose_spec
  have hle := Finset.le_sup (f:=r) hj
  have hr : r j=hExists.choose.1 := dite_eq_left hExists
  rw [hr,←heq] at hle
  exact Nat.not_succ_le_self _ ((le_max_right _ _).trans (hp'.trans hle))

def cellReadSet {D : Set (ℕ×ℕ)} {p : ℕ×ℕ} (_hp : p∈D) (n : Fin (p.1+1)) :
    Set (cellUnion W D→Bool) :=
  let P := (cellFor W p).patterns n
  {z | ∀ i : cellUnion W D,i.val∈P.sites → z i=P.bits i.val}

theorem cellReadSet_open {D : Set (ℕ×ℕ)} {p : ℕ×ℕ} (hp : p∈D) (n : Fin (p.1+1)) :
    IsOpen (cellReadSet W hp n) := by
  let P := (cellFor W p).patterns n
  let F := P.sites.preimage (Subtype.val : cellUnion W D→ℕ) Subtype.val_injective.injOn
  have he : cellReadSet W hp n = (F : Set (cellUnion W D)).pi (fun j=>{P.bits j.val}) := by
    ext z
    change (∀ i : cellUnion W D,i.val∈P.sites→z i=P.bits i.val) ↔ _
    exact ⟨fun h i hi=>h i (Finset.mem_preimage.mp hi),
      fun h i hi=>h i (Finset.mem_preimage.mpr hi)⟩
  rw [he]
  exact isOpen_set_pi F.finite_toSet fun _ _=>isOpen_discrete _

def readHigh (D : Set (ℕ×ℕ)) (n k : ℕ) : Set (cellUnion W D→Bool) :=
  ⋃ p : {p : ℕ×ℕ | p∈D ∧ n≤p.1 ∧ k≤p.1},
    cellReadSet W p.property.1 ⟨n,Nat.lt_succ_of_le p.property.2.1⟩

theorem readHigh_open (D : Set (ℕ×ℕ)) (n k : ℕ) : IsOpen (readHigh W D n k) :=
  isOpen_iUnion fun _=>cellReadSet_open W _ _

theorem readHigh_dense {D : Set (ℕ×ℕ)} (hD : ¬ FiniteRows D) (n k : ℕ) :
    Dense (readHigh W D n k) := by
  apply dense_iff_inter_open.mpr
  intro U oU hU
  obtain ⟨x,hx⟩ := hU
  obtain ⟨L,V,oV,hV⟩ := isOpen_pi_iff.mp oU x hx
  let L' := L.image (Subtype.val : cellUnion W D→ℕ)
  obtain ⟨p,hp,hbound,havoid⟩ := high_cell_avoids_finite W hD L' (max n k)
  let pp : {p : ℕ×ℕ | p∈D ∧ n≤p.1 ∧ k≤p.1} :=
    ⟨p,hp,(le_max_left n k).trans hbound,(le_max_right n k).trans hbound⟩
  let j : Fin (p.1+1) := ⟨n,Nat.lt_succ_of_le pp.property.2.1⟩
  let P := (cellFor W p).patterns j
  let z (i : cellUnion W D) := if i.val∈P.sites then P.bits i.val else x i
  have hJ : z∈(L : Set (cellUnion W D)).pi V := by
    intro i hi
    have hn : i.val∉P.sites := fun hh=>
      Finset.disjoint_left.mp havoid (Finset.mem_image_of_mem _ hi) (Cell.pattern_sites W _ j hh)
    simpa [z,hn] using (oV i hi).2
  refine ⟨z,hV hJ,mem_iUnion.mpr ⟨pp,?_⟩⟩
  exact fun i hi=>ite_eq_left hi

theorem cellUnion_not_small_of_unbounded (hA : ¬ Small I (⋃ n,A n))
    {D : Set (ℕ×ℕ)} (hD : ¬ FiniteRows D) :
    ¬ I.small (cellUnion W D) := by
  intro hc
  let Z := cellUnion W D
  have hn : ¬ IsMeagre (project Z '' ⋃ n,A n) := fun hm=>hA ⟨Z,hc,hm⟩
  have hr : (⋂ n : ℕ,⋂ k : ℕ,readHigh W D n k) ∈ residual (Z→Bool) :=
    countable_iInter_mem.mpr fun n=>countable_iInter_mem.mpr fun k=>
      residual_of_dense_open (readHigh_open W D n k) (readHigh_dense W hD n k)
  have hMeet : ((project Z '' ⋃ n,A n) ∩ ⋂ n : ℕ,⋂ k : ℕ,readHigh W D n k).Nonempty := by
    by_contra h
    apply hn
    change (project Z '' ⋃ n,A n)ᶜ ∈ residual _
    exact mem_of_superset hr (fun y hy hA=>h ⟨y,hA,hy⟩)
  obtain ⟨y,⟨x,hx,rfl⟩,hAll⟩ := hMeet
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  apply (disjoint_left.mp (W n).avoid) (mem_image_of_mem _ hn)
  apply mem_iInter.mpr
  intro k
  have hk := mem_iInter.mp (mem_iInter.mp hAll n) k
  obtain ⟨p,hp⟩ := mem_iUnion.mp hk
  let j : Fin (p.val.1+1) := ⟨n,Nat.lt_succ_of_le p.property.2.1⟩
  let P := (cellFor W p.val).patterns j
  refine (W n).decreasing p.property.2.2 (P.forces (project (W n).S x) ?_)
  intro i hi
  have hZ : i.val∈Z := mem_iUnion.mpr ⟨p.val,mem_iUnion.mpr ⟨p.property.1,
    Cell.pattern_sites W _ j hi⟩⟩
  exact hp ⟨i.val,hZ⟩ hi

theorem cellUnion_exact (hA : ¬ Small I (⋃ n,A n)) (D : Set (ℕ×ℕ)) :
    FiniteRows D ↔ I.small (cellUnion W D) :=
  ⟨cellUnion_small_of_bounded W,fun h=> Classical.byContradiction fun hD=>
    cellUnion_not_small_of_unbounded W hA hD h⟩

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.cellUnion_exact

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open ExhaustionRoster (FiniteRows)
open scoped Classical Topology
noncomputable section

variable {I : AnalyticNatIdeal} {A : ℕ→Set Cantor} (W : ∀ n,SmallWitness I (A n))

def completeCellIndex (i : ℕ) : ℕ×ℕ :=
  if h : ∃ p : ℕ×ℕ,i∈(cellFor W p).sites W then h.choose else (i,0)

theorem completeCellIndex_actual {i : ℕ} {p : ℕ×ℕ} (h : i∈(cellFor W p).sites W) :
    completeCellIndex W i=p := by
  have h' : ∃ p : ℕ×ℕ,i∈(cellFor W p).sites W := ⟨p,h⟩
  rw [completeCellIndex,dite_eq_left h']
  exact cell_site_unique W _ _ i h'.choose_spec h

theorem completeCellIndex_finite (p : ℕ×ℕ) :
    ((completeCellIndex W) ⁻¹' {p}).Finite := by
  refine ((cellFor W p).sites W).finite_toSet.union (finite_singleton p.1) |>.subset ?_
  intro i hi
  have he : completeCellIndex W i=p := hi
  by_cases h : ∃ q : ℕ×ℕ,i∈(cellFor W q).sites W
  · rw [completeCellIndex,dite_eq_left h] at he
    exact Or.inl (he ▸ h.choose_spec)
  · rw [completeCellIndex,dite_eq_right h] at he
    exact Or.inr (congrArg Prod.fst he)

theorem cellUnion_sub_preimage (D : Set (ℕ×ℕ)) :
    cellUnion W D ⊆ completeCellIndex W ⁻¹' D := by
  intro i hi
  obtain ⟨p,hp⟩ := mem_iUnion.mp hi
  obtain ⟨hp,hi⟩ := mem_iUnion.mp hp
  change completeCellIndex W i∈D
  rwa [completeCellIndex_actual W hi]

theorem completeCellIndex_preimage_cover (D : Set (ℕ×ℕ)) :
    completeCellIndex W ⁻¹' D ⊆ cellUnion W D ∪ {i | (i,0)∈D} := by
  intro i hi
  change completeCellIndex W i∈D at hi
  by_cases h : ∃ p : ℕ×ℕ,i∈(cellFor W p).sites W
  · rw [completeCellIndex,dite_eq_left h] at hi
    exact Or.inl (mem_iUnion.mpr ⟨h.choose,mem_iUnion.mpr ⟨hi,h.choose_spec⟩⟩)
  · rw [completeCellIndex,dite_eq_right h] at hi
    exact Or.inr hi

theorem completeCellIndex_RK (hA : ¬ Small I (⋃ n,A n)) :
    RKRowMap I (completeCellIndex W) := by
  intro D
  constructor
  · intro hD
    have hC := (cellUnion_exact W hA D).mp hD
    obtain ⟨n,hn⟩ := hD
    have hm : {i : ℕ | (i,0)∈D}.Finite :=
      (Set.finite_Iio n).subset fun i hi=>hn (i,0) hi
    exact I.mono _ _ (completeCellIndex_preimage_cover W D) (I.union _ _ hC (I.finite _ hm))
  · intro h
    exact (cellUnion_exact W hA D).mpr (I.mono _ _ (cellUnion_sub_preimage W D) h)

theorem small_union_or_rk (I : AnalyticNatIdeal)
    (A : ℕ→Set Cantor) (hA : ∀ n,Small I (A n)) :
    Small I (⋃ n,A n) ∨ ∃ r : ℕ→ℕ×ℕ,RKRowMap I r ∧ ∀ p, (r ⁻¹' {p}).Finite := by
  by_cases h : Small I (⋃ n,A n)
  · exact Or.inl h
  · let W := fun n=>(smallWitness_exists I (hA n)).some
    exact Or.inr ⟨completeCellIndex W,completeCellIndex_RK W h,completeCellIndex_finite W⟩

def PIdeal (I : AnalyticNatIdeal) : Prop :=
  ∀ S : ℕ→Set ℕ,(∀ n,I.small (S n)) → ∃ T : Set ℕ,I.small T ∧ ∀ n,(S n\T).Finite

theorem rkRowMap_not_pIdeal (I : AnalyticNatIdeal) {r : ℕ→ℕ×ℕ} (hr : RKRowMap I r) :
    ¬ PIdeal I := by
  intro hP
  let S (n : ℕ) := r ⁻¹' {p : ℕ×ℕ | p.1=n}
  have hs (n : ℕ) : I.small (S n) :=
    (hr _).mp ⟨n+1,fun p hp=>(show p.1=n from hp).symm ▸ Nat.lt_succ_self n⟩
  obtain ⟨T,hT,hrest⟩ := hP S hs
  have exists_col (n : ℕ) : ∃ m : ℕ, ∀ i : ℕ,r i=(n,m) → i∈T := by
    let bad := (fun i : ℕ=>(r i).2) '' (S n\T)
    have hBad : bad.Finite := (hrest n).image _
    obtain ⟨k,hk⟩ := hBad.bddAbove
    refine ⟨k+1,fun i hi=>?_⟩
    by_contra h
    have hb : k+1∈bad := ⟨i,⟨congrArg Prod.fst hi,h⟩,congrArg Prod.snd hi⟩
    exact Nat.not_succ_le_self _ (hk hb)
  choose m hm using exists_col
  let D : Set (ℕ×ℕ) := range (fun n : ℕ=>(n,m n))
  have hDT : r ⁻¹' D⊆T := by
    intro i hi
    obtain ⟨n,hn⟩ := hi
    exact hm n i hn.symm
  obtain ⟨n,hn⟩ := (hr D).mpr (I.mono _ _ hDT hT)
  exact Nat.lt_irrefl n (hn (n,m n) (mem_range_self n))

theorem small_iUnion_of_pIdeal (I : AnalyticNatIdeal) (hI : PIdeal I) (A : ℕ→Set Cantor)
    (hA : ∀ n,Small I (A n)) : Small I (⋃ n,A n) := by
  rcases small_union_or_rk I A hA with hs | ⟨r,hr,_⟩
  · exact hs
  · exact (rkRowMap_not_pIdeal I hr hI).elim

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.small_union_or_rk
#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.rkRowMap_not_pIdeal

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

def encodeSet (S : Set ℕ) : Cantor := fun i=>decide (i∈S)
@[simp] theorem support_encodeSet (S : Set ℕ) : support (encodeSet S)=S := by
  ext i
  simp [support,encodeSet]

theorem encode_support (a : Cantor) : encodeSet (support a)=a := by
  funext i
  cases h : a i <;> simp [encodeSet,support,h]

def tailCut (n : ℕ) (a : Cantor) : Cantor := fun i=>if i<n then false else a i
theorem tailCut_support (n : ℕ) (a : Cantor) : support (tailCut n a)=support a∩Ici n := by
  ext i
  by_cases h : i<n <;> simp [support,tailCut,h,not_le.mpr,not_lt.mp]

theorem tailCut_continuous (n : ℕ) : Continuous (tailCut n) := by
  apply continuous_pi
  intro i
  by_cases h : i<n
  · simpa [tailCut,h] using (continuous_const : Continuous (fun _ : Cantor=>false))
  · simpa [tailCut,h] using (continuous_apply i : Continuous (fun x : Cantor=>x i))

theorem project_continuous (S : Set ℕ) : Continuous (project S) :=
  continuous_pi fun i=>continuous_apply i.val

theorem small_mono {I : AnalyticNatIdeal} {A B : Set Cantor} (h : A⊆B) (hB : Small I B) :
    Small I A := by
  obtain ⟨S,hS,hM⟩ := hB
  exact ⟨S,hS,hM.mono (image_mono h)⟩

def togglePrefix {S : Set ℕ} {n : ℕ} (a : Fin n→Bool) : (S→Bool) ≃ₜ (S→Bool) where
  toFun x i := if h : i.val<n then if a ⟨i.val,h⟩ then ! (x i) else x i else x i
  invFun x i := if h : i.val<n then if a ⟨i.val,h⟩ then ! (x i) else x i else x i
  left_inv := by
    intro x
    funext i
    by_cases h : i.val<n
    · by_cases b : a ⟨i.val,h⟩ <;> simp [h,b]
    · simp [h]
  right_inv := by
    intro x
    funext i
    by_cases h : i.val<n
    · by_cases b : a ⟨i.val,h⟩ <;> simp [h,b]
    · simp [h]
  continuous_toFun := by
    apply continuous_pi
    intro i
    by_cases h : i.val<n
    · by_cases b : a ⟨i.val,h⟩
      · simpa [h,b,Function.comp_def] using
          (continuous_of_discreteTopology (f:=Bool.not)).comp (continuous_apply i)
      · simpa [h,b] using (continuous_apply i : Continuous (fun z : S→Bool=>z i))
    · simpa [h] using (continuous_apply i : Continuous (fun z : S→Bool=>z i))
  continuous_invFun := by
    apply continuous_pi
    intro i
    by_cases h : i.val<n
    · by_cases b : a ⟨i.val,h⟩
      · simpa [h,b,Function.comp_def] using
          (continuous_of_discreteTopology (f:=Bool.not)).comp (continuous_apply i)
      · simpa [h,b] using (continuous_apply i : Continuous (fun z : S→Bool=>z i))
    · simpa [h] using (continuous_apply i : Continuous (fun z : S→Bool=>z i))

theorem small_of_truncated {I : AnalyticNatIdeal} (n : ℕ) (A : Set Cantor)
    (h : Small I (tailCut n '' A)) : Small I A := by
  obtain ⟨S,hS,hM⟩ := h
  let Z := project S '' (tailCut n '' A)
  let W := ⋃ a : Fin n→Bool,(togglePrefix (S:=S) a) '' Z
  have hW : IsMeagre W := isMeagre_iUnion (fun a=>(togglePrefix (S:=S) a).isInducing.isMeagre_image hM)
  refine ⟨S,hS,hW.mono ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine mem_iUnion.mpr ⟨fun i=>x i.val,project S (tailCut n x),⟨tailCut n x,⟨x,hx,rfl⟩,rfl⟩,?_⟩
  funext i
  by_cases h : i.val<n
  · cases b : x i.val <;> simp [togglePrefix,project,tailCut,h,b]
  · simp [togglePrefix,project,tailCut,h]

def Hereditary (K : Set Cantor) : Prop :=
  ∀ ⦃x y : Cantor⦄,support x⊆support y → y∈K → x∈K

def Absorbs (I : AnalyticNatIdeal) (K : Set Cantor) : Prop :=
  ∀ S : Set ℕ,I.small S → ∃ n : ℕ,encodeSet (S∩Ici n)∈K

def BigCompact (I : AnalyticNatIdeal) (K : Set Cantor) : Prop :=
  IsCompact K ∧ Hereditary K ∧ Absorbs I K

theorem nonsmall_iff_absorbs (I : AnalyticNatIdeal) {K : Set Cantor}
    (cK : IsCompact K) (hK : Hereditary K) : ¬Small I K ↔ Absorbs I K := by
  constructor
  · intro h S hS
    let J := project S '' K
    have nc : ¬IsMeagre J := fun hM=>h ⟨S,hS,hM⟩
    have cJ : IsClosed J := (cK.image (project_continuous S)).isClosed
    have ne : (interior J).Nonempty := by
      by_contra hne
      exact nc ((cJ.isNowhereDense_iff.mpr (not_nonempty_iff_eq_empty.mp hne)).isMeagre)
    obtain ⟨v,hv⟩ := ne
    obtain ⟨F,V,oV,hV⟩ := isOpen_pi_iff.mp isOpen_interior v hv
    let n := F.sup (fun i : S=>i.val)+1
    let w (i : S) := if i.val<n then v i else true
    have hF : ∀ i∈F,i.val<n := fun i hi=>Nat.lt_succ_of_le (Finset.le_sup (f:=fun i : S=>i.val) hi)
    have hw : w∈(F : Set S).pi V := fun i hi=>by simpa [w,hF i hi] using (oV i hi).2
    have hwJ : w∈J := interior_subset (hV hw)
    obtain ⟨b,hb,hEq⟩ := hwJ
    refine ⟨n,hK ?_ hb⟩
    rw [support_encodeSet]
    rintro i ⟨hi,hn⟩
    have e : b i=w ⟨i,hi⟩ := congrFun hEq ⟨i,hi⟩
    exact e.trans (ite_eq_right (not_lt.mpr hn))
  · intro h
    rintro ⟨S,hS,hM⟩
    obtain ⟨n,hn⟩ := h S hS
    let F := (Finset.range n).preimage (Subtype.val : S→ℕ) Subtype.val_injective.injOn
    let V : Set (S→Bool) := (F : Set S).pi (fun _=>{false})
    have oV : IsOpen V := isOpen_set_pi F.finite_toSet fun _ _=>isOpen_discrete _
    have vV : V.Nonempty := ⟨fun _=>false,fun _ _=>mem_singleton _⟩
    apply not_isMeagre_of_isOpen oV vV (hM.mono ?_)
    intro w hw
    let x : Cantor := fun i=>if h : i∈S then w ⟨i,h⟩ else false
    have hX : support x⊆support (encodeSet (S∩Ici n)) := by
      rw [support_encodeSet]
      intro i hi
      by_cases hS' : i∈S
      · refine ⟨hS',?_⟩
        change n ≤ i
        apply not_lt.mp
        intro hlt
        have hf : (⟨i,hS'⟩ : S)∈F := Finset.mem_preimage.mpr (Finset.mem_range.mpr hlt)
        have he : w ⟨i,hS'⟩=false := hw ⟨i,hS'⟩ hf
        have he' : x i=false := (dite_eq_left hS').trans he
        exact Bool.false_ne_true (he'.symm.trans hi)
      · exact (Bool.false_ne_true ((dite_eq_right hS' : x i=false).symm.trans hi)).elim
    have hxK := hK hX hn
    exact ⟨x,hxK,funext fun i=>dite_eq_left i.property⟩

def hereditaryHull (A : Set Cantor) : Set Cantor := {x | ∃ y∈A,support x⊆support y}

theorem hereditaryHull_mono {A B : Set Cantor} (h : A⊆B) : hereditaryHull A⊆hereditaryHull B :=
  fun _ ⟨y,hy,hxy⟩=>⟨y,h hy,hxy⟩

theorem subset_hereditaryHull (A : Set Cantor) : A⊆hereditaryHull A :=
  fun x hx=>⟨x,hx,Subset.rfl⟩

theorem hereditary_hereditaryHull (A : Set Cantor) : Hereditary (hereditaryHull A) :=
  by
    intro x y hxy hY
    obtain ⟨z,hz,hyz⟩ := hY
    exact ⟨z,hz,hxy.trans hyz⟩

theorem closure_hereditary {K : Set Cantor} (hK : Hereditary K) : Hereditary (closure K) := by
  intro x y hx hy
  let f (a : Cantor) (i : ℕ) := x i && a i
  have hf : Continuous f := continuous_pi fun i=>
    (continuous_of_discreteTopology (f:=fun b : Bool=>x i && b)).comp (continuous_apply i)
  have hm : f '' K⊆K := by
    rintro _ ⟨a,ha,rfl⟩
    refine hK (show support (f a)⊆support a from ?_) ha
    intro i hi
    exact (Bool.and_eq_true_iff.mp hi).2
  have he : f y=x := by
    funext i
    by_cases h : x i=true
    · have hy' := hx h
      simpa [f,h] using (show y i=true from hy')
    · have he : x i=false := Bool.eq_false_iff.mpr h
      simp [f,he]
  exact he ▸ closure_mono hm (image_closure_subset_closure_image hf (mem_image_of_mem f hy))

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.small_of_truncated
#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.nonsmall_iff_absorbs
#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.closure_hereditary

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open Chapter4.AnalyticBaire (PrefixWord firstWord wordCylinder wordCylinder_first)
open PolishOrbitObstruction (wordCylinder_open)
open scoped Classical Topology
noncomputable section

def NoRK (I : AnalyticNatIdeal) := ¬ ∃ r : ℕ→ℕ×ℕ,RKRowMap I r

theorem small_empty (I : AnalyticNatIdeal) : Small I ∅ :=
  ⟨∅,I.finite _ finite_empty,by rw [image_empty]; exact IsMeagre.empty⟩

theorem small_iUnion_countable {J : Type*} [Countable J] (I : AnalyticNatIdeal) (hI : NoRK I)
    (A : J→Set Cantor) (hA : ∀ j,Small I (A j)) : Small I (⋃ j,A j) := by
  rcases isEmpty_or_nonempty J with hm | hm
  · rw [iUnion_of_empty]
    exact small_empty I
  · let : Nonempty J := hm
    obtain ⟨e,he⟩ := exists_surjective_nat J
    have hEq : (⋃ j,A j) = ⋃ n,A (e n) := by rw [he.iUnion_comp]
    rw [hEq]
    rcases small_union_or_rk I (A ∘ e) (fun n=>hA (e n)) with hs | ⟨r,hr,_⟩
    · exact hs
    · exact (hI ⟨r,hr⟩).elim

theorem small_union (I : AnalyticNatIdeal) (hI : NoRK I) {A B : Set Cantor}
    (hA : Small I A) (hB : Small I B) : Small I (A∪B) := by
  let C (b : Bool) := if b then A else B
  have hEq : (⋃ b : Bool,C b)=A∪B := by
    ext x
    constructor
    · intro hx
      obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
    · rintro (hx|hx)
      · exact mem_iUnion.mpr ⟨true,hx⟩
      · exact mem_iUnion.mpr ⟨false,hx⟩
  rw [←hEq]
  exact small_iUnion_countable I hI C (fun b=>by cases b <;> assumption)

def idealTape (I : AnalyticNatIdeal) : Set Cantor := {x | I.small (support x)}

theorem idealTape_nonsmall (I : AnalyticNatIdeal) : ¬Small I (idealTape I) := by
  rintro ⟨S,hS,hM⟩
  have he : project S '' idealTape I=univ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      let y : Cantor := fun i=>if h : i∈S then x ⟨i,h⟩ else false
      have hy : support y⊆S := by
        intro i hi
        by_contra hn
        exact Bool.false_ne_true ((dite_eq_right hn : y i=false).symm.trans hi)
      exact ⟨y,I.mono _ _ hy hS,funext fun i=>dite_eq_left i.property⟩
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (he ▸ hM)

theorem wordCylinder_basis_inside {U : Set (ℕ→ℕ)} (oU : IsOpen U) {x : ℕ→ℕ} (hx : x∈U) :
    ∃ p : PrefixWord,x∈wordCylinder p ∧ wordCylinder p⊆U := by
  obtain ⟨_,⟨y,n,rfl⟩,hy,hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ=>ℕ)).exists_subset_of_mem_open hx oU
  let p : PrefixWord := ⟨n,fun i=>y i.val⟩
  exact ⟨p,fun i=>hy i.val i.isLt,fun z hz=>hsub (fun i hi=>hz ⟨i,hi⟩)⟩

theorem exists_cofinal_bigCompacts (I : AnalyticNatIdeal) (hI : NoRK I) :
    ∃ K : ℕ→Set Cantor,(∀ i,BigCompact I (K i)) ∧
      (∀ L : Set Cantor,BigCompact I L→∃ i,K i⊆L) := by
  let : PolishSpace Cantor := PolishSpace.mk
  have hfSet : AnalyticSet (idealTape I) := I.analytic
  rw [AnalyticSet] at hfSet
  have hn : idealTape I≠∅ := fun h=>idealTape_nonsmall I (h.symm ▸ small_empty I)
  obtain ⟨f,hf,rf⟩ := hfSet.resolve_left hn
  let B := {p : PrefixWord | Small I (f '' wordCylinder p)}
  let C : Set (ℕ→ℕ) := (⋃ p : B,wordCylinder p.val)ᶜ
  have cC : IsClosed C := (isOpen_iUnion fun p : B=>wordCylinder_open p.val).isClosed_compl
  have hRemoved : Small I (f '' Cᶜ) := by
    change Small I (f '' (⋃ p : B,wordCylinder p.val)ᶜᶜ)
    rw [compl_compl,image_iUnion]
    exact small_iUnion_countable I hI _ (fun p : B=>p.property)
  have live (p : PrefixWord) (h : (C∩wordCylinder p).Nonempty) :
      ¬Small I (f '' (C∩wordCylinder p)) := by
    intro hh
    have hfSub : f '' wordCylinder p ⊆ f '' (C∩wordCylinder p) ∪ f '' Cᶜ := by
      rintro _ ⟨x,hx,rfl⟩
      by_cases hc : x∈C
      · exact Or.inl ⟨x,⟨hc,hx⟩,rfl⟩
      · exact Or.inr ⟨x,hc,rfl⟩
    have hp : p∈B := small_mono hfSub (small_union I hI hh hRemoved)
    obtain ⟨x,hxC,hxp⟩ := h
    exact hxC (mem_iUnion.mpr ⟨⟨p,hp⟩,hxp⟩)
  have lC : C.Nonempty := by
    by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    exact idealTape_nonsmall I (by rwa [he,compl_empty,image_univ,rf] at hRemoved)
  let J := {p : PrefixWord | (C∩wordCylinder p).Nonempty} × ℕ
  let : Nonempty J := ⟨⟨firstWord,by
    change (C∩wordCylinder firstWord).Nonempty
    rwa [wordCylinder_first,inter_univ]⟩,0⟩
  obtain ⟨e,he⟩ := exists_surjective_nat J
  let L (j : J) := closure (hereditaryHull (tailCut j.2 '' (f '' (C∩wordCylinder j.1.val))))
  have big (j : J) : BigCompact I (L j) := by
    have cL : IsCompact (L j) := isClosed_closure.isCompact
    have hL : Hereditary (L j) := closure_hereditary (hereditary_hereditaryHull _)
    have hN : ¬Small I (L j) := fun h=>
      live j.1.val j.1.property (small_of_truncated j.2 _
        (small_mono ((subset_hereditaryHull _).trans subset_closure) h))
    exact ⟨cL,hL,(nonsmall_iff_absorbs I cL hL).mp hN⟩
  refine ⟨L ∘ e,fun i=>big (e i),?_⟩
  intro K hK
  let : PolishSpace C := cC.polishSpace
  let : Nonempty C := lC.to_subtype
  let E (n : ℕ) : Set C := {x | tailCut n (f x.val)∈K}
  have cE (n : ℕ) : IsClosed (E n) :=
    hK.1.isClosed.preimage ((tailCut_continuous n).comp (hf.comp continuous_subtype_val))
  have Ecover : ⋃ n,E n=univ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      have hfx : f x.val∈idealTape I := rf ▸ mem_range_self x.val
      obtain ⟨n,hn⟩ := hK.2.2 (support (f x.val)) hfx
      have heq : encodeSet (support (f x.val)∩Ici n)=tailCut n (f x.val) := by
        rw [←tailCut_support,encode_support]
      have hEn : x∈E n := by change tailCut n (f x.val)∈K; rwa [←heq]
      exact mem_iUnion.mpr ⟨n,hEn⟩
  have lE : ∃ n,(interior (E n)).Nonempty := by
    by_contra! h
    have hm : IsMeagre (⋃ n,E n) := isMeagre_iUnion fun n=>
      ((cE n).isNowhereDense_iff.mpr (h n)).isMeagre
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (Ecover ▸ hm)
  obtain ⟨n,x,hx⟩ := lE
  obtain ⟨U,oU,hU⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior (E n)))
  have hxU : x.val∈U := by
    change x∈Subtype.val ⁻¹' U
    rwa [hU]
  obtain ⟨p,hxp,hpU⟩ := wordCylinder_basis_inside oU hxU
  let j : J := (⟨p,⟨x.val,x.property,hxp⟩⟩,n)
  obtain ⟨i,hi⟩ := he j
  refine ⟨i,?_⟩
  change L (e i)⊆K
  rw [hi]
  apply closure_minimal _ hK.1.isClosed
  rintro y ⟨z,⟨_,⟨a,⟨haC,hap⟩,rfl⟩,rfl⟩,hyz⟩
  apply hK.2.1 hyz
  have haU : (⟨a,haC⟩ : C)∈Subtype.val ⁻¹' U := hpU hap
  have hEm : (⟨a,haC⟩ : C)∈interior (E n) := hU ▸ haU
  exact (show (⟨a,haC⟩ : C)∈E n from interior_subset hEm)

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.exists_cofinal_bigCompacts

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

def bitJoin (a b : Cantor) : Cantor := fun i=>a i || b i
theorem bitJoin_continuous : Continuous (fun q : Cantor×Cantor=>bitJoin q.1 q.2) := by
  apply continuous_pi
  intro i
  let f : Bool×Bool→Bool := fun q=>q.1 || q.2
  have hf : Continuous f := continuous_of_discreteTopology
  have hx : Continuous (fun q : Cantor×Cantor=>q.1 i) := (continuous_apply i).comp continuous_fst
  have hy : Continuous (fun q : Cantor×Cantor=>q.2 i) := (continuous_apply i).comp continuous_snd
  exact hf.comp (hx.prodMk hy)

@[simp] theorem support_bitJoin (a b : Cantor) : support (bitJoin a b)=support a∪support b := by
  ext i
  simp [support,bitJoin,Bool.or_eq_true]
theorem bitJoin_self (a : Cantor) : bitJoin a a=a := by funext i; simp [bitJoin]
theorem support_inj : Function.Injective support := by
  intro a b h
  simpa only [encode_support] using congrArg encodeSet h
theorem tailCut_join (n : ℕ) (a b : Cantor) :
    bitJoin (tailCut n a) (tailCut n b)=tailCut n (bitJoin a b) := by
  funext i
  by_cases hi : i<n <;> simp [bitJoin,tailCut,hi]
theorem tailCut_encode (n : ℕ) (S : Set ℕ) : tailCut n (encodeSet S)=encodeSet (S∩Ici n) := by
  apply support_inj
  rw [tailCut_support,support_encodeSet,support_encodeSet]

namespace BigCompact

theorem inter {I : AnalyticNatIdeal} {K L : Set Cantor} (hK : BigCompact I K) (hL : BigCompact I L) :
    BigCompact I (K∩L) := by
  refine ⟨hK.1.inter_right hL.1.isClosed,?hHer,?_⟩
  case hHer =>
    intro x y h hY
    exact ⟨hK.2.1 h hY.1,hL.2.1 h hY.2⟩
  intro S hS
  obtain ⟨n,hn⟩ := hK.2.2 S hS
  obtain ⟨m,hm⟩ := hL.2.2 S hS
  refine ⟨max n m,⟨hK.2.1 ?_ hn,hL.2.1 ?_ hm⟩⟩
  · simp only [support_encodeSet]
    exact inter_subset_inter_right _ (Ici_subset_Ici.mpr (le_max_left _ _))
  · simp only [support_encodeSet]
    exact inter_subset_inter_right _ (Ici_subset_Ici.mpr (le_max_right _ _))

theorem tail_image {I : AnalyticNatIdeal} {K : Set Cantor} (hK : BigCompact I K) (n : ℕ) :
    BigCompact I (tailCut n '' K) := by
  refine ⟨hK.1.image (tailCut_continuous n),?_,?_⟩
  · rintro x _ hxy ⟨a,ha,rfl⟩
    have hxa : support x⊆support a := hxy.trans (by rw [tailCut_support]; exact inter_subset_left)
    have fix : tailCut n x=x := by
      apply support_inj
      rw [tailCut_support]
      refine inter_eq_left.mpr (hxy.trans ?_)
      rw [tailCut_support]
      exact inter_subset_right
    exact ⟨x,hK.2.1 hxa ha,fix⟩
  · intro S hS
    obtain ⟨m,hm⟩ := hK.2.2 S hS
    refine ⟨max m n,encodeSet (S∩Ici m),hm,?_⟩
    rw [tailCut_encode,inter_assoc,Ici_inter_Ici]
end BigCompact

theorem smaller_pair_closed (I : AnalyticNatIdeal) (hNo : NoRK I)
    {K : Set Cantor} (hK : BigCompact I K) :
    ∃ L : Set Cantor,BigCompact I L ∧ ∀ x∈L,∀ y∈L,bitJoin x y∈K := by
  obtain ⟨B,bB,cof⟩ := exists_cofinal_bigCompacts I hNo
  let E (n : ℕ) (x : Cantor) : Set Cantor := {y | tailCut n (bitJoin x y)∈K}
  have cE (n : ℕ) (x : Cantor) : IsClosed (E n x) := hK.1.isClosed.preimage
    ((tailCut_continuous n).comp (bitJoin_continuous.comp (continuous_const.prodMk continuous_id)))
  have hE (n : ℕ) (x : Cantor) : Hereditary (E n x) := by
    intro y z h hZ
    apply hK.2.1 _ hZ
    simp only [tailCut_support,support_bitJoin]
    exact inter_subset_inter_left _ (union_subset_union_right _ h)
  have absorbSections (x : Cantor) (hx : x∈idealTape I) : idealTape I ⊆ ⋃ n,E n x := by
    intro y hy
    obtain ⟨n,hn⟩ := hK.2.2 (support x∪support y) (I.union _ _ hx hy)
    have he : encodeSet ((support x∪support y)∩Ici n)=tailCut n (bitJoin x y) := by
      rw [←support_bitJoin,←tailCut_support,encode_support]
    exact mem_iUnion.mpr ⟨n,(show tailCut n (bitJoin x y)∈K from he ▸ hn)⟩
  let D (n i : ℕ) : Set Cantor := {x | B i ⊆ E n x}
  have cD (n i : ℕ) : IsClosed (D n i) := by
    have he : D n i = ⋂ a : B i,{x | tailCut n (bitJoin x a.val)∈K} := by
      ext x
      constructor
      · intro h
        exact mem_iInter.mpr fun a=>h a.property
      · intro h y hy
        exact mem_iInter.mp h ⟨y,hy⟩
    rw [he]
    exact isClosed_iInter fun a=>hK.1.isClosed.preimage
      ((tailCut_continuous n).comp (bitJoin_continuous.comp (continuous_id.prodMk continuous_const)))
  have hD (n i : ℕ) : Hereditary (D n i) := by
    intro x y h hy a ha
    have hh := hy ha
    apply hK.2.1 _ hh
    simp only [tailCut_support,support_bitJoin]
    exact inter_subset_inter_left _ (union_subset_union_left _ h)
  have covers : idealTape I ⊆ ⋃ p : ℕ×ℕ,D p.1 p.2 := by
    intro x hx
    have hn : ∃ n,¬Small I (E n x) := by
      by_contra! h
      exact idealTape_nonsmall I (small_mono (absorbSections x hx)
        (small_iUnion_countable I hNo (fun n=>E n x) h))
    obtain ⟨n,hn⟩ := hn
    have hbig : BigCompact I (E n x) := ⟨(cE n x).isCompact,hE n x,
      (nonsmall_iff_absorbs I (cE n x).isCompact (hE n x)).mp hn⟩
    obtain ⟨i,hi⟩ := cof _ hbig
    exact mem_iUnion.mpr ⟨(n,i),hi⟩
  have hp : ∃ p : ℕ×ℕ,¬Small I (D p.1 p.2) := by
    by_contra! h
    exact idealTape_nonsmall I (small_mono covers
      (small_iUnion_countable I hNo (fun p : ℕ×ℕ=>D p.1 p.2) h))
  obtain ⟨⟨n,i⟩,hp⟩ := hp
  have dbig : BigCompact I (D n i) :=
    ⟨(cD n i).isCompact,hD n i,(nonsmall_iff_absorbs I (cD n i).isCompact (hD n i)).mp hp⟩
  let L := D n i∩B i
  have hL : BigCompact I L := dbig.inter (bB i)
  refine ⟨tailCut n '' L,hL.tail_image n,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (tailCut_join n x y).symm ▸ (hx.1 hy.2)

structure DyadicBank (I : AnalyticNatIdeal) where
  cells : ℕ→Set Cantor
  big : ∀ n,BigCompact I (cells n)
  zero : cells 0=univ
  descending : Antitone cells
  triple : ∀ n,∀ x∈cells (n+1),∀ y∈cells (n+1),∀ z∈cells (n+1),
    bitJoin (bitJoin x y) z∈cells n
  cofinal : ∀ L : Set Cantor,BigCompact I L → ∃ n,cells n⊆L

theorem exists_dyadicBank (I : AnalyticNatIdeal) (hNo : NoRK I) : Nonempty (DyadicBank I) := by
  obtain ⟨B,hB,cof⟩ := exists_cofinal_bigCompacts I hNo
  have root : BigCompact I univ :=
    ⟨isCompact_univ,(by intro x y hxy hy; trivial),fun _ _=>⟨0,trivial⟩⟩
  have step (K L : Set Cantor) (hK : BigCompact I K) (hL : BigCompact I L) :
      ∃ Q : {Q : Set Cantor | BigCompact I Q}, Q.val⊆K∩L ∧
        ∀ x∈Q.val,∀ y∈Q.val,∀ z∈Q.val,bitJoin (bitJoin x y) z∈K := by
    obtain ⟨P,hP,hPP⟩ := smaller_pair_closed I hNo (hK.inter hL)
    obtain ⟨Q,hQ,hQQ⟩ := smaller_pair_closed I hNo hP
    have hp : P⊆K∩L := fun x hx=>bitJoin_self x ▸ hPP x hx x hx
    have hq : Q⊆P := fun x hx=>bitJoin_self x ▸ hQQ x hx x hx
    exact ⟨⟨Q,hQ⟩,hq.trans hp,fun x hx y hy z hz=>(hPP _ (hQQ x hx y hy) z (hq hz)).1⟩
  let S (n : ℕ) (x : {Q : Set Cantor | BigCompact I Q}) :=
    (step x.val (B n) x.property (hB n)).choose
  let run : ℕ→{Q : Set Cantor | BigCompact I Q} := Nat.rec ⟨univ,root⟩ S
  have hstep (n : ℕ) : (run (n+1)).val⊆(run n).val∩B n :=
    (step (run n).val (B n) (run n).property (hB n)).choose_spec.1
  refine ⟨⟨fun n=>(run n).val,fun n=>(run n).property,rfl,?_,?_,?_⟩⟩
  · apply antitone_nat_of_succ_le
    intro n
    exact (hstep n).trans inter_subset_left
  · intro n
    exact (step (run n).val (B n) (run n).property (hB n)).choose_spec.2
  · intro L hL
    obtain ⟨n,hn⟩ := cof L hL
    exact ⟨n+1,(hstep n).trans (inter_subset_right.trans hn)⟩

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.smaller_pair_closed
#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.exists_dyadicBank

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

theorem bitJoin_assoc (a b c : Cantor) : bitJoin (bitJoin a b) c=bitJoin a (bitJoin b c) := by
  funext i
  exact Bool.or_assoc _ _ _
theorem bitJoin_zero_left (a : Cantor) : bitJoin (fun _=>false) a=a := rfl

variable {I : AnalyticNatIdeal} (D : DyadicBank I)
structure Token where
  level : ℕ
  word : Cantor
  member : word∈D.cells level

def dyadic (n : ℕ) : ℝ := (1/2:ℝ)^n
theorem dyadic_pos (n : ℕ) : 0<dyadic n := by unfold dyadic; positivity
theorem dyadic_antitone : Antitone dyadic := by
  intro n m hnm
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm
theorem dyadic_twice (n : ℕ) : 2*dyadic (n+1)=dyadic n := by simp [dyadic,pow_succ]; ring

def Token.weight (t : Token D) : ℝ := dyadic t.level
def coverCost (L : List (Token D)) : ℝ := (L.map (Token.weight D)).sum
def coverWord : List (Token D) → Cantor
  | [] => fun _=>false
  | t::L => bitJoin t.word (coverWord L)

@[simp] theorem coverCost_nil : coverCost D []=0 := rfl
@[simp] theorem coverCost_cons (t : Token D) (L : List (Token D)) :
    coverCost D (t::L)=t.weight D+coverCost D L := rfl
theorem coverCost_append (L Q : List (Token D)) :
    coverCost D (L++Q)=coverCost D L+coverCost D Q := by
  simp [coverCost,List.sum_append]
theorem coverCost_nonneg (L : List (Token D)) : 0≤coverCost D L := by
  induction L with
  | nil => exact le_rfl
  | cons t L ih => exact add_nonneg (dyadic_pos _).le ih
@[simp] theorem coverWord_nil : coverWord D []=(fun _=>false) := rfl
@[simp] theorem coverWord_cons (t : Token D) (L : List (Token D)) :
    coverWord D (t::L)=bitJoin t.word (coverWord D L) := rfl
theorem coverWord_append (L Q : List (Token D)) :
    coverWord D (L++Q)=bitJoin (coverWord D L) (coverWord D Q) := by
  induction L with
  | nil => rw [List.nil_append,coverWord_nil,bitJoin_zero_left]
  | cons t L ih => simp only [List.cons_append,coverWord_cons,ih,bitJoin_assoc]

private theorem split_budget (L : List (Token D)) {a : ℝ} (ha : 0<a) (hl : L≠[]) :
    ∃ (P : List (Token D)) (t : Token D) (Q : List (Token D)),L=P++t::Q ∧ coverCost D P<a ∧
      (Q=[] ∨ a≤coverCost D P+t.weight D) := by
  induction L generalizing a with
  | nil => exact (hl rfl).elim
  | cons t L ih =>
    by_cases hW : a≤t.weight D
    · exact ⟨[],t,L,rfl,ha,Or.inr (by simpa using hW)⟩
    · by_cases hL : L=[]
      · exact ⟨[],t,L,rfl,ha,Or.inl hL⟩
      · obtain ⟨P,b,Q,hEq,hP,hQ⟩ := ih (a:=a-t.weight D) (by linarith) hL
        refine ⟨t::P,b,Q,by rw [hEq]; rfl,?_ ,?_⟩
        · rw [coverCost_cons]
          linarith
        · rcases hQ with hQ|hQ
          · exact Or.inl hQ
          · rw [coverCost_cons]
            exact Or.inr (by linarith)

private theorem zeroWord_in_bank (n : ℕ) : (fun _=>false)∈D.cells n := by
  obtain ⟨j,h⟩ := (D.big n).2.2 ∅ (I.finite _ finite_empty)
  have he : encodeSet (∅∩Ici j)=(fun _=>false) := by funext i; simp [encodeSet]
  rwa [he] at h

theorem tiny_cover_in_bank (n : ℕ) (L : List (Token D))
    (hL : coverCost D L<dyadic n) : coverWord D L∈D.cells n := by
  generalize hk : L.length=k
  induction k using Nat.strong_induction_on generalizing L n with
  | h k ih =>
    by_cases hn : L=[]
    · subst L
      exact zeroWord_in_bank D n
    · obtain ⟨P,t,Q,he,hP,hQ⟩ := split_budget D L (dyadic_pos (n+1)) hn
      have hCost : coverCost D P + (t.weight D + coverCost D Q) < dyadic n := by
        simpa only [he,coverCost_append,coverCost_cons] using hL
      have hTwice := dyadic_twice n
      have hQ' : coverCost D Q<dyadic (n+1) := by
        rcases hQ with hQ|hQ
        · simpa [hQ] using dyadic_pos (n+1)
        · linarith
      have hPLen : P.length<k := by rw [←hk,he,List.length_append,List.length_cons]; omega
      have hQLen : Q.length<k := by rw [←hk,he,List.length_append,List.length_cons]; omega
      have hA := ih P.length hPLen (n+1) P hP rfl
      have hB := ih Q.length hQLen (n+1) Q hQ' rfl
      have hT : n+1≤t.level := by
        by_contra! ht
        have hw := dyadic_antitone (Nat.le_of_lt_succ ht)
        change dyadic n ≤ t.weight D at hw
        linarith [coverCost_nonneg D P,coverCost_nonneg D Q]
      have hm := D.triple n _ hA _ (D.descending hT t.member) _ hB
      simpa only [he,coverWord_append,coverWord_cons,bitJoin_assoc] using hm

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.tiny_cover_in_bank

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

def embeddedIdeal (I : AnalyticNatIdeal) (e : ℕ↪ℕ) (h : ¬I.small (range e)) : AnalyticNatIdeal where
  small s := I.small (e '' s)
  finite s hs := I.finite _ (hs.image e)
  mono s t hst ht := I.mono _ _ (image_mono hst) ht
  union s t hs ht := by rw [image_union]; exact I.union _ _ hs ht
  proper := by simpa only [image_univ] using h
  analytic := by
    let : PolishSpace Cantor := PolishSpace.mk
    let fill := slotPaste (fun _=>false) e
    have eH (x : Cantor) : support (fill x)=e '' support x := by
      ext i
      by_cases h : ∃ j,e j=i
      · obtain ⟨j,rfl⟩ := h
        simp only [support,mem_ofPred_eq,fill,slotPaste,e.injective.extend_apply,mem_image]
        exact ⟨fun h=>⟨j,h,rfl⟩,fun ⟨k,hk,hEq⟩=>e.injective hEq ▸ hk⟩
      · have hf : fill x i=false := Function.extend_apply' _ _ _ h
        simp only [support,mem_ofPred_eq,hf,Bool.false_eq_true,false_iff,mem_image]
        rintro ⟨j,_,hj⟩
        exact h ⟨j,hj⟩
    convert I.analytic.preimage (continuous_slotPaste (fun _=>false) e) using 1
    ext x
    simp only [mem_preimage,mem_ofPred_eq]
    rw [eH]

def blockAvoid (e : ℕ↪ℕ) {I : AnalyticNatIdeal} (P : IdealBlocks I) : Set Cantor :=
  {x | ∀ n : ℕ,¬ Ico (P.cut n) (P.cut (n+1)) ⊆ e ⁻¹' support x}

theorem blockAvoid_closed (e : ℕ↪ℕ) {I : AnalyticNatIdeal} (P : IdealBlocks I) :
    IsClosed (blockAvoid e P) := by
  let U (n : ℕ) : Set Cantor := (Ico (P.cut n) (P.cut (n+1))).pi
    (fun j=>{true}) 
  have eU : blockAvoid e P = ⋂ n : ℕ,((fun x : Cantor=>x ∘ e) ⁻¹' U n)ᶜ := by
    ext x
    simp only [blockAvoid,mem_ofPred_eq,mem_iInter,mem_compl_iff,mem_preimage]
    rfl
  rw [eU]
  apply isClosed_iInter
  intro n
  apply IsOpen.isClosed_compl
  have hu : IsOpen (U n) := isOpen_set_pi (Set.finite_Ico _ _) fun _ _=>isOpen_discrete _
  exact hu.preimage (continuous_pi (fun j=>continuous_apply (e j)))

theorem blockAvoid_absorbs (I : AnalyticNatIdeal) (e : ℕ↪ℕ) (hr : ¬I.small (range e))
    (P : IdealBlocks (embeddedIdeal I e hr)) : Absorbs I (blockAvoid e P) := by
  intro S hS
  have h : (embeddedIdeal I e hr).small (e ⁻¹' S) :=
    I.mono _ _ (image_preimage_subset _ _) hS
  let B := {n | Ico (P.cut n) (P.cut (n+1)) ⊆ e ⁻¹' S}
  have hB : B.Finite := P.finite_whole (e ⁻¹' S) h
  let F := ⋃ n∈B,e '' Ico (P.cut n) (P.cut (n+1))
  have hF : F.Finite := hB.biUnion fun _ _=>(Set.finite_Ico _ _).image _
  obtain ⟨m,hm⟩ := hF.bddAbove
  refine ⟨m+1,fun n hn=>?_⟩
  rw [support_encodeSet] at hn
  have hnB : n∈B := hn.trans (preimage_mono inter_subset_left)
  have hcell : P.cut n∈Ico (P.cut n) (P.cut (n+1)) := ⟨le_rfl,P.strict_cut (Nat.lt_succ_self _)⟩
  have hmem : e (P.cut n)∈F := mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨hnB,mem_image_of_mem _ hcell⟩⟩
  exact Nat.not_succ_le_self m ((hn hcell).2.trans (hm hmem))

theorem blockAvoid_hereditary (e : ℕ↪ℕ) {I : AnalyticNatIdeal} (P : IdealBlocks I) :
    Hereditary (blockAvoid e P) :=
  by intro x y h hy n hn; exact hy n (hn.trans (preimage_mono h))

theorem blockAvoid_rejects_range (e : ℕ↪ℕ) {I : AnalyticNatIdeal} (P : IdealBlocks I) :
    ∀ m : ℕ, encodeSet (range e∩Ici m)∉blockAvoid e P := by
  intro m h
  have hf : (e ⁻¹' Iio m).Finite := (Set.finite_Iio m).preimage e.injective.injOn
  obtain ⟨b,hb⟩ := hf.bddAbove
  apply h (b+1)
  rw [support_encodeSet]
  intro j hj
  have hle : b+1≤j := (P.strict_cut.id_le (b+1)).trans hj.1
  refine ⟨mem_range_self _,?_⟩
  change m ≤ e j
  exact not_lt.mp (fun hlt=>Nat.not_succ_le_self b (hle.trans (hb hlt)))

theorem ideal_iff_all_big_tails (I : AnalyticNatIdeal) (S : Set ℕ) :
    I.small S ↔ ∀ K : Set Cantor,BigCompact I K→∃ n,encodeSet (S∩Ici n)∈K := by
  constructor
  · intro h K hK
    exact hK.2.2 S h
  · intro hS
    by_contra hn
    have hInf : S.Infinite := fun hF=>hn (I.finite _ hF)
    let : Infinite S := hInf.to_subtype
    let : Denumerable S := (nonempty_denumerable_iff.mpr ⟨inferInstance,inferInstance⟩).some
    let e : ℕ↪ℕ := (Denumerable.eqv S).symm.toEmbedding.trans (Function.Embedding.subtype S)
    have he : range e=S := by
      ext i
      constructor
      · rintro ⟨j,rfl⟩
        exact ((Denumerable.eqv S).symm j).property
      · intro hi
        exact ⟨Denumerable.eqv S ⟨i,hi⟩,congrArg Subtype.val ((Denumerable.eqv S).symm_apply_apply _)⟩
    let J := embeddedIdeal I e (he.symm ▸ hn)
    obtain ⟨P⟩ := exists_idealBlocks J
    have hK : BigCompact I (blockAvoid e P) := ⟨(blockAvoid_closed e P).isCompact,
      blockAvoid_hereditary e P,blockAvoid_absorbs I e _ P⟩
    obtain ⟨n,hnK⟩ := hS _ hK
    exact blockAvoid_rejects_range e P n (he.symm ▸ hnK)

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.ideal_iff_all_big_tails

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open InvariantsUniversality.MarkedFreeze.Solecki (resetFinite continuous_resetFinite isOpenMap_resetFinite finite_pattern_away)
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology ENNReal
noncomputable section

variable {I : AnalyticNatIdeal} (D : DyadicBank I)

def WeightedCover (S : Set ℕ) := {L : List (Token D) // S⊆support (coverWord D L)}

def infCover (S : Set ℕ) : ℝ≥0∞ :=
  ⨅ c : WeightedCover D S, ENNReal.ofReal (coverCost D c.val)

theorem infCover_le_of_cover {S : Set ℕ} {L : List (Token D)}
    (h : S⊆support (coverWord D L)) :
    infCover D S ≤ ENNReal.ofReal (coverCost D L) :=
  iInf_le (fun c : WeightedCover D S=>ENNReal.ofReal (coverCost D c.val)) ⟨L,h⟩

theorem infCover_empty : infCover D ∅ = 0 :=
  bot_unique ((infCover_le_of_cover D (L:=[]) (empty_subset _)).trans_eq (by simp))

theorem infCover_mono {S T : Set ℕ} (h : S⊆T) : infCover D S ≤ infCover D T :=
  le_iInf fun c=>infCover_le_of_cover D (h.trans c.property)

theorem infCover_union (S T : Set ℕ) : infCover D (S∪T) ≤ infCover D S+infCover D T := by
  unfold infCover
  rw [ENNReal.iInf_add]
  refine le_iInf fun c=>?_ 
  rw [ENNReal.add_iInf]
  refine le_iInf fun d=>?_ 
  have hc : S∪T⊆support (coverWord D (c.val++d.val)) := by
    rw [coverWord_append,support_bitJoin]
    exact union_subset_union c.property d.property
  exact (infCover_le_of_cover D hc).trans_eq (by rw [coverCost_append,
    ENNReal.ofReal_add (coverCost_nonneg D _) (coverCost_nonneg D _)])

theorem infCover_one {S : Set ℕ} {x : Cantor} (n : ℕ) (h : x∈D.cells n) (hS : S⊆support x) :
    infCover D S ≤ ENNReal.ofReal (dyadic n) := by
  let t : Token D := ⟨n,x,h⟩
  have he : support (coverWord D [t])=support x := by
    rw [show coverWord D [t]=bitJoin t.word (fun _=>false) by rfl, support_bitJoin]
    simp [support,t]
  have hc := infCover_le_of_cover D (he.symm ▸ hS)
  simpa [Token.weight,t] using hc

theorem infCover_lt_forces {S : Set ℕ} {n : ℕ} (h : infCover D S < ENNReal.ofReal (dyadic n)) :
    encodeSet S∈D.cells n := by
  obtain ⟨c,hc⟩ := iInf_lt_iff.mp h
  have hh := (ENNReal.ofReal_lt_ofReal_iff (dyadic_pos n)).mp hc
  exact (D.big n).2.1 (by simpa only [support_encodeSet] using c.property) (tiny_cover_in_bank D n c.val hh)

def bankMass : Submeasure.RawSubmeasure where
  mass S := ⨆ n : ℕ,infCover D (S∩Iio n)
  empty := by simp [infCover_empty]
  mono := fun {S T} h =>
    iSup_le fun n=>(infCover_mono D (inter_subset_inter_left (Iio n) h)).trans
      (le_iSup (fun m : ℕ=>infCover D (T∩Iio m)) n)
  subadd S T := by
    refine iSup_le fun n=>?_ 
    rw [union_inter_distrib_right]
    exact (infCover_union D _ _).trans (add_le_add (le_iSup (fun m : ℕ=>infCover D (S∩Iio m)) n)
      (le_iSup (fun m : ℕ=>infCover D (T∩Iio m)) n))
  lower S c h := by
    refine iSup_le fun n=>?_
    have hn := (le_iSup (fun m : ℕ=>infCover D ((S∩Iio n)∩Iio m)) n).trans (h n)
    simpa only [inter_assoc,inter_self] using hn

theorem infCover_le_bankMass (S : Set ℕ) (n : ℕ) :
    infCover D (S∩Iio n) ≤ (bankMass D).mass S := le_iSup (fun m : ℕ=>infCover D (S∩Iio m)) n

theorem bankMass_finite (S : Set ℕ) : (bankMass D).mass S ≤ 1 := by
  apply iSup_le
  intro n
  have h := infCover_one D (S:=S∩Iio n) 0 (x:=encodeSet S)
    (by rw [D.zero]; exact mem_univ _) (by simp only [support_encodeSet]; exact inter_subset_left)
  simpa [dyadic] using h

theorem encode_trunc_tendsto (S : Set ℕ) :
    Tendsto (fun n : ℕ=>encodeSet (S∩Iio n)) atTop (𝓝 (encodeSet S)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  simp [encodeSet,Nat.lt_of_succ_le hn]

theorem bankMass_exact_exh (S : Set ℕ) : I.small S ↔ (bankMass D).Exh S := by
  constructor
  · intro h ε hε
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (show (1/2:ℝ)<1 by norm_num)
    obtain ⟨m,hm⟩ := (D.big n).2.2 S h
    refine ⟨m,?_⟩
    have hle : (bankMass D).mass (S∩Ici m) ≤ ENNReal.ofReal (dyadic n) := by
      apply iSup_le
      intro l
      exact infCover_one D n hm (by rw [support_encodeSet]; exact inter_subset_left)
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hn)
  · intro h
    apply (ideal_iff_all_big_tails I S).mpr
    intro K hK
    obtain ⟨n,hn⟩ := D.cofinal K hK
    obtain ⟨m,hm⟩ := h (dyadic n) (dyadic_pos n)
    have hC (l : ℕ) : encodeSet ((S∩Ici m)∩Iio l)∈D.cells n :=
      infCover_lt_forces D ((infCover_le_bankMass D (S∩Ici m) l).trans_lt hm)
    exact ⟨m,hn ((D.big n).1.isClosed.mem_of_tendsto (encode_trunc_tendsto (S∩Ici m))
      (Eventually.of_forall hC))⟩

theorem rawExhaustion_of_noRK (I : AnalyticNatIdeal) (hI : NoRK I) :
    ∃ M : Submeasure.RawSubmeasure,
      M.mass univ ≤ 1 ∧ ∀ S : Set ℕ,I.small S ↔ M.Exh S := by
  obtain ⟨D⟩ := exists_dyadicBank I hI
  exact ⟨bankMass D,bankMass_finite D _,bankMass_exact_exh D⟩

theorem rawExhaustion_of_pIdeal (I : AnalyticNatIdeal) (hI : PIdeal I) :
    ∃ M : Submeasure.RawSubmeasure,
      M.mass univ ≤ 1 ∧ ∀ S : Set ℕ,I.small S ↔ M.Exh S :=
  rawExhaustion_of_noRK I (fun ⟨_r,hr⟩=>rkRowMap_not_pIdeal I hr hI)

end
end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.bankMass_exact_exh
#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.rawExhaustion_of_pIdeal


namespace InvariantsUniversality.MarkedFreeze.Submeasure
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology ENNReal
noncomputable section

/-- The literal closed test of one tail cost; there is no smoothness or
measurability assumption on the raw mass function. -/
def costTailLE (P : RawSubmeasure) (n : ℕ) (c : ℝ≥0∞) : Set Cantor :=
  {x | P.mass (support x ∩ Ici n) ≤ c}

theorem costPrefix_tail_isClosed (P : RawSubmeasure) (n m : ℕ) (c : ℝ≥0∞) :
    IsClosed {x : Cantor | P.mass ((support x ∩ Ici n) ∩ Iio m) ≤ c} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  let W := (Iio m : Set ℕ).pi (fun j => ({x j} : Set Bool))
  have hWO : IsOpen W := isOpen_set_pi (finite_Iio _) fun _ _=>isOpen_discrete _
  refine ⟨W,?_,hWO,fun j _=>mem_singleton _⟩
  intro z hz hBad
  apply hx
  have he : (support z ∩ Ici n) ∩ Iio m = (support x ∩ Ici n) ∩ Iio m := by
    ext j
    constructor
    · intro h
      exact ⟨⟨(mem_singleton_iff.mp (hz j h.2)).symm.trans h.1.1,h.1.2⟩,h.2⟩
    · intro h
      exact ⟨⟨(mem_singleton_iff.mp (hz j h.2)).trans h.1.1,h.1.2⟩,h.2⟩
  show P.mass ((support x ∩ Ici n) ∩ Iio m) ≤ c
  rw [←he]
  exact hBad

theorem costTailLE_isClosed (P : RawSubmeasure) (n : ℕ) (c : ℝ≥0∞) :
    IsClosed (costTailLE P n c) := by
  have he : costTailLE P n c =
      ⋂ m : ℕ,{x : Cantor | P.mass ((support x ∩ Ici n) ∩ Iio m) ≤ c} := by
    ext x
    constructor
    · intro hx
      exact mem_iInter.mpr fun _=>(P.mono inter_subset_left).trans hx
    · intro hx
      change P.mass (support x ∩ Ici n) ≤ c
      refine P.lower _ _ fun m=>?_
      have hm : x∈{z : Cantor | P.mass ((support z ∩ Ici n) ∩ Iio m) ≤ c} :=
        mem_iInter.mp hx m
      exact hm
  rw [he]
  exact isClosed_iInter fun m=>costPrefix_tail_isClosed P n m c

theorem rawExhaustion_cantor_Borel (P : RawSubmeasure) :
    MeasurableSet {x : Cantor | P.Exh (support x)} := by
  have he : {x : Cantor | P.Exh (support x)} =
      ⋂ k : ℕ, ⋃ n : ℕ,costTailLE P n (ENNReal.ofReal ((1/2:ℝ)^k)) := by
    ext x
    constructor
    · intro hx
      refine mem_iInter.mpr fun k=>?_
      obtain ⟨n,hn⟩ := hx ((1/2:ℝ)^k) (by positivity)
      exact mem_iUnion.mpr ⟨n,hn.le⟩
    · intro hx ε hε
      obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε (show (1/2:ℝ)<1 by norm_num)
      obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp hx k)
      exact ⟨n,hn.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hk)⟩
  rw [he]
  exact MeasurableSet.iInter fun k=>MeasurableSet.iUnion fun n=>(costTailLE_isClosed P n _).measurableSet

end
end InvariantsUniversality.MarkedFreeze.Submeasure

#print axioms InvariantsUniversality.MarkedFreeze.Submeasure.costTailLE_isClosed
#print axioms InvariantsUniversality.MarkedFreeze.Submeasure.rawExhaustion_cantor_Borel

namespace InvariantsUniversality.MarkedFreeze.AnalyticSolecki
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)

theorem borel_of_analytic_pIdeal (I : AnalyticNatIdeal) (hI : PIdeal I) :
    MeasurableSet {x : Cantor | I.small (support x)} := by
  obtain ⟨P,_,hP⟩ := rawExhaustion_of_pIdeal I hI
  have he : {x : Cantor | I.small (support x)} = {x : Cantor | P.Exh (support x)} := by
    ext x
    exact hP (support x)
  rw [he]
  exact Submeasure.rawExhaustion_cantor_Borel P

def toBorel (I : AnalyticNatIdeal) (hI : PIdeal I) : BorelNatIdeal where
  small := I.small
  finite := I.finite
  mono := I.mono
  union := I.union
  proper := I.proper
  borel := borel_of_analytic_pIdeal I hI

end InvariantsUniversality.MarkedFreeze.AnalyticSolecki

#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.rawExhaustion_of_pIdeal
#print axioms InvariantsUniversality.MarkedFreeze.AnalyticSolecki.borel_of_analytic_pIdeal


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open Submeasure (RawSubmeasure)
open JPCube (Cantor)
open scoped Classical Topology ENNReal
noncomputable section

/-- Successive physical finite intervals of uniformly positive cost. -/
structure PositiveBlocks (P : RawSubmeasure) where
  eta : ℝ
  eta_pos : 0 < eta
  cut : ℕ → ℕ
  strict_cut : StrictMono cut
  cost : ∀ j, ENNReal.ofReal eta ≤ P.mass (Ico (cut j) (cut (j+1)))

def PositiveBlocks.block {P : RawSubmeasure} (T : PositiveBlocks P) (j : ℕ) : Finset ℕ :=
  Finset.Ico (T.cut j) (T.cut (j+1))

theorem PositiveBlocks.block_toSet {P : RawSubmeasure} (T : PositiveBlocks P) (j : ℕ) :
    (T.block j : Set ℕ) = Ico (T.cut j) (T.cut (j+1)) := by
  ext i
  exact Finset.mem_Ico

theorem PositiveBlocks.disjoint {P : RawSubmeasure} (T : PositiveBlocks P) :
    Pairwise fun i j=>Disjoint (T.block i) (T.block j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro n hi hj
  have hi' := Finset.mem_Ico.mp hi
  have hj' := Finset.mem_Ico.mp hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge ((T.strict_cut.monotone (Nat.succ_le_of_lt h)).trans hj'.1)) hi'.2
  · exact (not_lt_of_ge ((T.strict_cut.monotone (Nat.succ_le_of_lt h)).trans hi'.1)) hj'.2

theorem exists_positiveBlocks {P : RawSubmeasure} (hP : ¬ P.Exh univ) :
    Nonempty (PositiveBlocks P) := by
  change ¬ (∀ ε : ℝ, 0<ε → ∃ n : ℕ, P.mass (univ∩Ici n)<ENNReal.ofReal ε) at hP
  push Not at hP
  obtain ⟨ε,hε,h⟩ := hP
  have hη : 0<ε/2 := by positivity
  have hCut (n : ℕ) : ∃ m : ℕ, n<m ∧
      ENNReal.ofReal (ε/2) ≤ P.mass (Ico n m) := by
    have hi : ∃ m : ℕ, ENNReal.ofReal (ε/2)<P.mass (Ici n∩Iio m) := by
      by_contra! hfail
      have hc : P.mass (Ici n) ≤ ENNReal.ofReal (ε/2) := P.lower _ _ hfail
      have hbad : ENNReal.ofReal ε ≤ ENNReal.ofReal (ε/2) :=
        (by simpa only [univ_inter] using h n : ENNReal.ofReal ε ≤ P.mass (Ici n)).trans hc
      exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))) hbad
    obtain ⟨m,hm⟩ := hi
    refine ⟨m,?_,hm.le⟩
    by_contra! hmn
    have he : Ici n∩Iio m=∅ := by
      ext i
      constructor
      · intro hi
        exact (not_lt_of_ge (hmn.trans hi.1) hi.2).elim
      · intro hi
        exact (notMem_empty i hi).elim
    rw [he,P.empty] at hm
    exact not_lt_of_ge zero_le hm
  choose next hn hcost using hCut
  let c : ℕ→ℕ := Nat.rec 0 fun _ n=>next n
  have hs : StrictMono c := strictMono_nat_of_lt_succ fun n=>hn (c n)
  exact ⟨⟨ε/2,hη,c,hs,fun j=>hcost (c j)⟩⟩

end
end InvariantsUniversality.MarkedFreeze.IdealChoice



namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open Submeasure (RawSubmeasure)
open JPCube (Cantor fairHaar)
open scoped Classical Topology ENNReal BigOperators
noncomputable section

def localBlockCost (P : RawSubmeasure) (F : Finset ℕ) (x : Cantor) : ℝ≥0∞ :=
  P.mass (support x ∩ ↑F)

theorem localBlockCost_eq (P : RawSubmeasure) (F : Finset ℕ) {x y : Cantor}
    (h : ∀ i∈F,x i=y i) : localBlockCost P F x = localBlockCost P F y := by
  unfold localBlockCost
  congr 1
  ext i
  change (x i=true ∧ i∈F) ↔ (y i=true ∧ i∈F)
  exact ⟨fun ⟨hx,hi⟩=>⟨(h i hi).symm.trans hx,hi⟩,fun ⟨hy,hi⟩=>⟨(h i hi).trans hy,hi⟩⟩

theorem localBlockCost_test_open (P : RawSubmeasure) (F : Finset ℕ) (Q : ℝ≥0∞→Prop) :
    IsOpen {x | Q (localBlockCost P F x)} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  let V := (F : Set ℕ).pi fun i=>({x i} : Set Bool)
  refine ⟨V,?_,isOpen_set_pi F.finite_toSet (fun _ _=>isOpen_discrete _),fun _ _=>mem_singleton _⟩
  intro y hy
  have he := localBlockCost_eq P F (fun i hi=>mem_singleton_iff.mp (hy i hi))
  change Q (localBlockCost P F y)
  rwa [he]

def wholeBlockFlip {J : Finset ℕ} (T : ℕ→Finset ℕ) (b : J→Bool) : Cantor :=
  fun i=>decide (∃ j : J,b j = true ∧ i∈T j.val)

theorem wholeBlockFlip_on {J : Finset ℕ} {T : ℕ→Finset ℕ}
    (hT : Pairwise fun i j=>Disjoint (T i) (T j)) (b : J→Bool)
    (j : J) {i : ℕ} (hi : i∈T j.val) : wholeBlockFlip T b i = b j := by
  cases hb : b j with
  | true => exact decide_eq_true ⟨j,hb,hi⟩
  | false =>
    apply decide_eq_false
    rintro ⟨k,hk,hki⟩
    have he : k=j := by
      apply Subtype.ext
      by_contra h
      exact Finset.disjoint_left.mp (hT h) hki hi
    subst k
    exact Bool.false_ne_true (hb.symm.trans hk)

def batchLow (P : RawSubmeasure) (T : ℕ→Finset ℕ) (J : Finset ℕ) (δ : ℝ≥0∞) : Set Cantor :=
  {x | ∀ j∈J, localBlockCost P (T j) x < δ}

theorem batchLow_open (P : RawSubmeasure) (T : ℕ→Finset ℕ) (J : Finset ℕ) (δ : ℝ≥0∞) :
    IsOpen (batchLow P T J δ) := by
  have he : batchLow P T J δ =
      ⋂ j ∈ (J : Set ℕ),{x : Cantor | localBlockCost P (T j) x < δ} := by
    ext x
    simp only [batchLow,mem_ofPred_eq,mem_iInter,Finset.mem_coe]
  rw [he]
  exact J.finite_toSet.isOpen_biInter (fun j _=>localBlockCost_test_open P (T j) (· < δ))

def translate (a : Cantor) (x : Cantor) : Cantor := fun i=>if a i then !x i else x i

theorem translate_continuous (a : Cantor) : Continuous (translate a) :=
  continuous_pi fun i=>(continuous_of_discreteTopology (f:=fun b : Bool=>if a i then !b else b)).comp
    (continuous_apply i)

theorem measure_translate_preimage (a : Cantor) {A : Set Cantor} (hA : MeasurableSet A) :
    fairHaar (translate a ⁻¹' A) = fairHaar A := by
  rw [← Measure.map_apply (translate_continuous a).measurable hA]
  exact congrArg (fun μ : Measure Cantor=>μ A) (JPCube.fairHaar_translate a)

theorem translated_batchLow_disjoint (P : RawSubmeasure) (T : ℕ→Finset ℕ)
    (hT : Pairwise fun i j=>Disjoint (T i) (T j)) (J : Finset ℕ) (δ : ℝ≥0∞)
    (hB : ∀ j∈J,δ+δ ≤ P.mass ↑(T j)) :
    Pairwise (Disjoint on (fun b : J→Bool => (translate (wholeBlockFlip T b)) ⁻¹' (batchLow P T J δ))) := by
  intro b c hbc
  apply Set.disjoint_left.mpr
  intro x hb hc
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hbc
  let z := translate (wholeBlockFlip T b) x
  let w := translate (wholeBlockFlip T c) x
  have hb' : localBlockCost P (T j.val) z < δ := hb j.val j.property
  have hc' : localBlockCost P (T j.val) w < δ := hc j.val j.property
  have he : (support z ∩ ↑(T j.val)) ∪ (support w ∩ ↑(T j.val)) = (T j.val : Set ℕ) := by
    ext i
    constructor
    · rintro (h|h) <;> exact h.2
    · intro hi
      change i ∈ T j.val at hi
      have hb₀ := wholeBlockFlip_on hT b j hi
      have hc₀ := wholeBlockFlip_on hT c j hi
      change (z i=true ∧ i∈T j.val) ∨ (w i=true ∧ i∈T j.val)
      have hz : z i=(if b j then !x i else x i) := by simp only [z,translate,hb₀]
      have hw : w i=(if c j then !x i else x i) := by simp only [w,translate,hc₀]
      rw [hz,hw]
      cases hbj : b j <;> cases hcj : c j <;> cases hx : x i <;> simp_all
  have h := (P.subadd (support z ∩ ↑(T j.val)) (support w ∩ ↑(T j.val))).trans_lt
    (ENNReal.add_lt_add hb' hc')
  rw [he] at h
  exact (not_lt_of_ge (hB j.val j.property)) h

theorem batchLow_mass_le (P : RawSubmeasure) (T : ℕ→Finset ℕ)
    (hT : Pairwise fun i j=>Disjoint (T i) (T j)) (J : Finset ℕ) (δ : ℝ≥0∞)
    (hB : ∀ j∈J,δ+δ ≤ P.mass ↑(T j)) :
    ((2:ℝ≥0∞)^J.card) * fairHaar (batchLow P T J δ) ≤ 1 := by
  let U (b : J→Bool) := (translate (wholeBlockFlip T b)) ⁻¹' (batchLow P T J δ)
  have mB : MeasurableSet (batchLow P T J δ) := (batchLow_open P T J δ).measurableSet
  have mU (b : J→Bool) : MeasurableSet (U b) :=
    mB.preimage (translate_continuous _).measurable
  have hU := translated_batchLow_disjoint P T hT J δ hB
  have hμ : fairHaar (⋃ b,U b) = ∑' b : J→Bool, fairHaar (U b) := measure_iUnion hU mU
  have hV (b : J→Bool) : fairHaar (U b) = fairHaar (batchLow P T J δ) :=
    measure_translate_preimage _ mB
  simp only [hV,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
    Fintype.card_coe,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hμ
  rw [←hμ]
  exact (measure_mono (subset_univ _)).trans_eq measure_univ

end
end InvariantsUniversality.MarkedFreeze.IdealChoice



namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open Submeasure (RawSubmeasure)
open JPCube (Cantor fairHaar)
open scoped Classical Topology ENNReal BigOperators
noncomputable section

def PositiveBlocks.δ {P : RawSubmeasure} (T : PositiveBlocks P) (m : ℕ) : ℝ :=
  T.eta * (1/2:ℝ)^(m+2)

theorem PositiveBlocks.δ_pos {P : RawSubmeasure} (T : PositiveBlocks P) (m : ℕ) :
    0 < T.δ m := mul_pos T.eta_pos (by positivity)

theorem PositiveBlocks.δ_succ_double {P : RawSubmeasure} (T : PositiveBlocks P) (m : ℕ) :
    ENNReal.ofReal (T.δ (m+1)) + ENNReal.ofReal (T.δ (m+1))=ENNReal.ofReal (T.δ m) := by
  rw [←ENNReal.ofReal_add (T.δ_pos _).le (T.δ_pos _).le]
  congr 1
  unfold PositiveBlocks.δ
  rw [show m+1+2=m+2+1 by omega,pow_succ]
  ring

theorem PositiveBlocks.δ_double_le {P : RawSubmeasure} (T : PositiveBlocks P) (m : ℕ) :
    ENNReal.ofReal (T.δ m)+ENNReal.ofReal (T.δ m)≤ENNReal.ofReal T.eta := by
  rw [←ENNReal.ofReal_add (T.δ_pos _).le (T.δ_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hw : (1/2:ℝ)^(m+2) ≤ (1/2)^2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  norm_num at hw
  unfold PositiveBlocks.δ
  have hw₂ : T.eta * (1/2:ℝ)^(m+2) ≤ T.eta * (1/4:ℝ) :=
    mul_le_mul_of_nonneg_left hw T.eta_pos.le
  linarith [T.eta_pos.le]

def batchIdx (k : ℕ) : Finset ℕ := Finset.Ico k (2*k)

theorem batchIdx_card (k : ℕ) : (batchIdx k).card=k := by
  rw [batchIdx,Nat.card_Ico]
  omega

def PositiveBlocks.good {P : RawSubmeasure} (T : PositiveBlocks P) (m k : ℕ) : Set Cantor :=
  batchLow P T.block (batchIdx k) (ENNReal.ofReal (T.δ m))

def PositiveBlocks.H {P : RawSubmeasure} (T : PositiveBlocks P) : Set Cantor :=
  ⋂ m : ℕ,⋂ N : ℕ,⋃ k : ℕ, ⋃ _ : N ≤ k,T.good m k

theorem PositiveBlocks.good_open {P : RawSubmeasure} (T : PositiveBlocks P) (m k : ℕ) :
    IsOpen (T.good m k) := batchLow_open _ _ _ _

theorem PositiveBlocks.H_borel {P : RawSubmeasure} (T : PositiveBlocks P) :
    MeasurableSet T.H := by
  exact MeasurableSet.iInter fun m=>MeasurableSet.iInter fun _=>MeasurableSet.iUnion fun k=>
    MeasurableSet.iUnion fun _=>(T.good_open m k).measurableSet

theorem PositiveBlocks.H_comeager {P : RawSubmeasure} (T : PositiveBlocks P) :
    T.H ∈ residual Cantor := by
  apply countable_iInter_mem.mpr
  intro m
  apply countable_iInter_mem.mpr
  intro N
  have hopen : IsOpen (⋃ k : ℕ,⋃ _ : N≤k,T.good m k) :=
    isOpen_iUnion fun k=>isOpen_iUnion fun _=>T.good_open m k
  apply residual_of_dense_Gδ hopen.isGδ
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨n,_,hn⟩ := JPCube.exists_prefix hU hx 0
  let k := max N n
  let y (i : ℕ) := if i<n then x i else false
  have hUy : y∈U := hn (PiNat.mem_cylinder_iff.mpr (fun i hi=>ite_eq_left hi))
  have hgood : y∈T.good m k := by
    intro j hj
    have hj' : k≤j := (Finset.mem_Ico.mp hj).1
    have hempty : support y∩↑(T.block j)=∅ := by
      ext i
      constructor
      · intro hi
        have hni : n ≤ i :=
          ((le_max_right N n).trans (hj'.trans (T.strict_cut.id_le j))).trans
            ((Finset.mem_Ico.mp hi.2).1)
        exact (Bool.false_ne_true ((ite_eq_right (not_lt_of_ge hni) : y i=false).symm.trans hi.1)).elim
      · intro h
        exact (notMem_empty _ h).elim
    change P.mass (support y∩↑(T.block j))<ENNReal.ofReal (T.δ m)
    rw [hempty,P.empty]
    exact ENNReal.ofReal_pos.mpr (T.δ_pos _)
  exact ⟨y,hUy,mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨le_max_left _ _,hgood⟩⟩⟩

theorem PositiveBlocks.good_mass {P : RawSubmeasure} (T : PositiveBlocks P) (m k : ℕ) :
    fairHaar (T.good m k) ≤ ENNReal.ofReal (Solecki.dyadic k) := by
  have hb := batchLow_mass_le P T.block T.disjoint (batchIdx k)
    (ENNReal.ofReal (T.δ m)) (fun j _=> (T.δ_double_le m).trans (by rw [T.block_toSet]; exact T.cost j))
  rw [batchIdx_card] at hb
  change ((2:ℝ≥0∞)^k) * fairHaar (T.good m k)≤1 at hb
  have hd : ENNReal.ofReal (Solecki.dyadic k) * (2:ℝ≥0∞)^k=1 := by
    unfold Solecki.dyadic
    rw [ENNReal.ofReal_pow (by norm_num : 0≤(1/2:ℝ)), ←mul_pow]
    have h : ENNReal.ofReal (1/2:ℝ) * (2:ℝ≥0∞)=1 := by
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,
          ←ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ))]
      norm_num
    rw [h,one_pow]
  calc
    fairHaar (T.good m k) =
        ENNReal.ofReal (Solecki.dyadic k)*(((2:ℝ≥0∞)^k)*fairHaar (T.good m k)) := by
          rw [←mul_assoc,hd,one_mul]
    _ ≤ ENNReal.ofReal (Solecki.dyadic k)*1 := by gcongr
    _ = ENNReal.ofReal (Solecki.dyadic k) := mul_one _

theorem PositiveBlocks.H_null {P : RawSubmeasure} (T : PositiveBlocks P) :
    fairHaar T.H=0 := by
  have hTotal : (∑' k : ℕ,fairHaar (T.good 0 k)) ≠ ⊤ := by
    have h := ENNReal.tsum_le_tsum (T.good_mass 0)
    have hgeom : (∑' k : ℕ,ENNReal.ofReal (Solecki.dyadic k)) = 2 := by
      have he : ENNReal.ofReal (1/2:ℝ) = (2⁻¹:ℝ≥0∞) := by
        rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
        norm_num
      simp only [Solecki.dyadic,ENNReal.ofReal_pow (by norm_num : 0≤(1/2:ℝ)),he]
      rw [ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv]
    rw [hgeom] at h
    exact (h.trans_lt (by norm_num)).ne
  apply measure_mono_null _ (measure_setOfPred_frequently_eq_zero (p:=fun k x=>x∈T.good 0 k) hTotal)
  intro x hx
  apply frequently_atTop.mpr
  intro N
  obtain ⟨k,hk⟩ := mem_iUnion.mp (mem_iInter.mp (mem_iInter.mp hx 0) N)
  obtain ⟨hkN,hxk⟩ := mem_iUnion.mp hk
  exact ⟨k,hkN,hxk⟩

def difference (x y : Cantor) : Set ℕ := {i | x i ≠ y i}

theorem PositiveBlocks.H_invariant_forward {P : RawSubmeasure} (T : PositiveBlocks P)
    {x y : Cantor} (hd : P.Exh (difference x y)) (hx : x∈T.H) : y∈T.H := by
  apply mem_iInter.mpr
  intro m
  apply mem_iInter.mpr
  intro N
  obtain ⟨q,hq⟩ := hd (T.δ (m+1)) (T.δ_pos _)
  obtain ⟨k,hk⟩ := mem_iUnion.mp (mem_iInter.mp (mem_iInter.mp hx (m+1)) (max N q))
  obtain ⟨hNk,hxk⟩ := mem_iUnion.mp hk
  refine mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨(le_max_left N q).trans hNk,?_⟩⟩
  intro j hj
  have hqj : q≤T.cut j := (le_max_right N q).trans
    (hNk.trans ((Finset.mem_Ico.mp hj).1.trans (T.strict_cut.id_le j)))
  have hsub : support y∩↑(T.block j) ⊆
      (support x∩↑(T.block j)) ∪ (difference x y∩Ici q) := by
    intro i hi
    by_cases h : x i = y i
    · exact Or.inl ⟨h.trans hi.1,hi.2⟩
    · exact Or.inr ⟨h,hqj.trans (Finset.mem_Ico.mp hi.2).1⟩
  have hcost := (P.mono hsub).trans (P.subadd _ _)
  have hl : P.mass (support x∩↑(T.block j))<ENNReal.ofReal (T.δ (m+1)) := hxk j hj
  have ht := hcost.trans_lt (ENNReal.add_lt_add hl hq)
  rw [T.δ_succ_double] at ht
  exact ht

theorem PositiveBlocks.H_invariant {P : RawSubmeasure} (T : PositiveBlocks P)
    {x y : Cantor} (hd : P.Exh (difference x y)) : x∈T.H ↔ y∈T.H := by
  have he : difference y x = difference x y := by ext i; exact ne_comm
  exact ⟨T.H_invariant_forward hd,T.H_invariant_forward (he.symm ▸ hd)⟩

theorem exists_invariant_comeager_null {P : RawSubmeasure} (hP : ¬ P.Exh univ) :
    ∃ H : Set Cantor,MeasurableSet H ∧ H∈residual Cantor ∧ fairHaar H=0 ∧
      ∀ x y : Cantor,P.Exh (difference x y)→(x∈H ↔ y∈H) := by
  obtain ⟨T⟩ := exists_positiveBlocks hP
  exact ⟨T.H,T.H_borel,T.H_comeager,T.H_null,fun _ _=>T.H_invariant⟩

end
end InvariantsUniversality.MarkedFreeze.IdealChoice



namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open Submeasure (RawSubmeasure)
open Solecki (dyadic dyadic_pos mass_iUnion dyadic_tsum_offset)
open scoped Classical Topology ENNReal
noncomputable section

/-- The restriction to the physical coordinates A is tall. -/
def TallOn (small : Set ℕ → Prop) (A : Set ℕ) : Prop :=
  ∀ B ⊆ A, B.Infinite → ∃ C ⊆ B, C.Infinite ∧ small C

def NowhereTall (small : Set ℕ → Prop) : Prop :=
  ∀ A : Set ℕ, ¬ small A → ¬ TallOn small A

def highCost (P : RawSubmeasure) (k : ℕ) : Set ℕ :=
  {i | ENNReal.ofReal (dyadic k) ≤ P.mass {i}}

def CostsVanishOn (P : RawSubmeasure) (A : Set ℕ) : Prop :=
  ∀ k : ℕ, (A ∩ highCost P k).Finite

theorem exh_costsVanishOn (P : RawSubmeasure) {A : Set ℕ} (hA : P.Exh A) :
    CostsVanishOn P A := by
  intro k
  obtain ⟨n,hn⟩ := hA (dyadic k) (dyadic_pos k)
  refine (finite_Iio n).subset ?_
  intro i hi
  by_cases hni : i<n
  · exact hni
  · exfalso
    have hs : ({i} : Set ℕ) ⊆ A∩Ici n :=
      singleton_subset_iff.mpr ⟨hi.1,Nat.le_of_not_gt hni⟩
    exact (not_lt_of_ge hi.2) ((P.mono hs).trans_lt hn)

theorem exh_of_sparse_range (P : RawSubmeasure) (q : ℕ→ℕ) (hq : StrictMono q)
    (hMass : ∀ n, P.mass {q n} ≤ ENNReal.ofReal (dyadic (n+1))) :
    P.Exh (range q) := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hε (show (1/2:ℝ)<1 by norm_num)
  refine ⟨q N,?_⟩
  let A : ℕ→Set ℕ := fun i=>{q (i+N)}
  have hsub : (range q)∩Ici (q N) ⊆ ⋃ i,A i := by
    rintro _ ⟨⟨i,rfl⟩,hi⟩
    have hNi : N ≤ i := hq.le_iff_le.mp hi
    exact mem_iUnion.mpr ⟨i-N,by simp only [A,Nat.sub_add_cancel hNi,mem_singleton_iff]⟩
  have hSum : P.mass (⋃ i,A i) ≤ ENNReal.ofReal (dyadic N) :=
    (mass_iUnion P A).trans
      ((ENNReal.tsum_le_tsum fun i=>(hMass (i+N))).trans_eq (dyadic_tsum_offset N))
  exact ((P.mono hsub).trans hSum).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hN)

theorem tall_of_costsVanishOn (P : RawSubmeasure) {A : Set ℕ}
    (hA : CostsVanishOn P A) : TallOn P.Exh A := by
  intro B hBA hBi
  have choosePoint (n b : ℕ) : ∃ i∈B,b < i ∧
      P.mass {i} ≤ ENNReal.ofReal (dyadic (n+1)) := by
    let Bad := (A ∩ highCost P (n+1)) ∪ Iic b
    have hBad : Bad.Finite := (hA (n+1)).union (finite_Iic b)
    obtain ⟨i,hi,hn⟩ := hBi.exists_notMem_finite hBad
    have hLow : i∉highCost P (n+1) := fun hh=>hn (Or.inl ⟨hBA hi,hh⟩)
    have hlt : b < i := lt_of_not_ge fun h=>hn (Or.inr h)
    exact ⟨i,hi,hlt,(lt_of_not_ge hLow).le⟩
  choose f hfB hfb hfMass using choosePoint
  let q : ℕ→ℕ := Nat.rec (f 0 0) (fun n i=>f (n+1) i)
  have hMono : StrictMono q := strictMono_nat_of_lt_succ fun n=>hfb (n+1) (q n)
  have hqB (n : ℕ) : q n∈B := by
    cases n with
    | zero => exact hfB 0 0
    | succ n => exact hfB (n+1) (q n)
  have hqMass (n : ℕ) : P.mass {q n} ≤ ENNReal.ofReal (dyadic (n+1)) := by
    cases n with
    | zero => exact hfMass 0 0
    | succ n => exact hfMass (n+1) (q n)
  refine ⟨range q,range_subset_iff.mpr hqB,Set.infinite_range_of_injective hMono.injective,?_⟩
  exact exh_of_sparse_range P q hMono hqMass

theorem nowhereTall_iff_costs_exact (P : RawSubmeasure) :
    NowhereTall P.Exh ↔ ∀ A : Set ℕ, P.Exh A ↔ CostsVanishOn P A := by
  constructor
  · intro hN A
    refine ⟨exh_costsVanishOn P,fun hA=>?_⟩
    by_contra hn
    exact hN A hn (tall_of_costsVanishOn P hA)
  · intro hE A ha hTall
    have hCost : ¬ CostsVanishOn P A := fun h=>ha ((hE A).mpr h)
    obtain ⟨k,hk⟩ := not_forall.mp hCost
    obtain ⟨C,hCA,hCi,hC⟩ := hTall (A ∩ highCost P k) inter_subset_left hk
    have hfin := exh_costsVanishOn P hC k
    exact hCi (hfin.subset fun i hi=>⟨hi,(hCA hi).2⟩)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice



namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open Submeasure (RawSubmeasure)
open Solecki (dyadic)
open scoped Classical Topology ENNReal
noncomputable section

/-- Assign each coordinate to its first genuine positive dyadic threshold;
zero-weight coordinates have no layer and are not silently discarded. -/
def costLayer (P : RawSubmeasure) (k : ℕ) : Set ℕ :=
  highCost P k \ ⋃ j<k, highCost P j

theorem highCost_mono (P : RawSubmeasure) : Monotone (highCost P) := by
  intro i j hij n hn
  exact (ENNReal.ofReal_le_ofReal
    (pow_le_pow_of_le_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num) hij)).trans hn

theorem costLayer_pairwise (P : RawSubmeasure) : Pairwise (Disjoint on costLayer P) := by
  intro i j h
  apply Set.disjoint_left.mpr
  intro n hi hj
  rcases lt_or_gt_of_ne h with hl | hl
  · exact hj.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hl,hi.1⟩⟩)
  · exact hi.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hl,hj.1⟩⟩)

theorem highCost_eq_finiteLayers (P : RawSubmeasure) (k : ℕ) :
    highCost P k = ⋃ j∈Iic k,costLayer P j := by
  ext n
  constructor
  · intro hn
    have hex : ∃ j,n∈highCost P j := ⟨k,hn⟩
    let j := Nat.find hex
    have hj : j ≤ k := Nat.find_min' hex hn
    have hFound : n∈highCost P j := Nat.find_spec hex
    have hmin : n∉⋃ i<j,highCost P i := by
      intro hp
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      obtain ⟨hij,hi'⟩ := mem_iUnion.mp hi
      exact (Nat.find_min hex hij) hi'
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,⟨hFound,hmin⟩⟩⟩
  · intro hn
    obtain ⟨j,hj⟩ := mem_iUnion.mp hn
    obtain ⟨hj',hn'⟩ := mem_iUnion.mp hj
    exact (highCost_mono P hj') hn'.1

theorem costsVanish_iff_layers (P : RawSubmeasure) (A : Set ℕ) :
    CostsVanishOn P A ↔ ∀ k : ℕ,(A∩costLayer P k).Finite := by
  constructor
  · exact fun h k=>(h k).subset fun _ hi=>⟨hi.1,hi.2.1⟩
  · intro h k
    refine ((finite_Iic k).biUnion fun j _=>h j).subset ?_
    intro i hi
    have hi' : i∈⋃ j∈Iic k,costLayer P j := (highCost_eq_finiteLayers P k) ▸ hi.2
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi'
    obtain ⟨hj',hiL⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj',⟨hi.1,hiL⟩⟩⟩

def infiniteLayers (P : RawSubmeasure) : Set ℕ := {k | (costLayer P k).Infinite}

def essentialCoordinates (P : RawSubmeasure) : Set ℕ := ⋃ k∈infiniteLayers P,costLayer P k

theorem essentialCoordinates_infinite (P : RawSubmeasure) (hP : ¬P.Exh univ)
    (hN : NowhereTall P.Exh) : (essentialCoordinates P).Infinite := by
  intro hFinite
  have hAll : ∀ k : ℕ,(univ∩costLayer P k).Finite := by
    intro k
    by_cases hk : k∈infiniteLayers P
    · exact hFinite.subset fun i hi=>mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,hi.2⟩⟩
    · change ¬ (costLayer P k).Infinite at hk
      exact (not_infinite.mp hk).subset inter_subset_right
  exact hP (((nowhereTall_iff_costs_exact P).mp hN _).mpr
    ((costsVanish_iff_layers P _).mpr hAll))

theorem finite_infiniteLayers_finMod (P : RawSubmeasure) (hN : NowhereTall P.Exh)
    (hI : (infiniteLayers P).Finite) (A : Set ℕ) :
    P.Exh A ↔ (A∩essentialCoordinates P).Finite := by
  rw [(nowhereTall_iff_costs_exact P).mp hN, costsVanish_iff_layers]
  constructor
  · intro h
    refine (hI.biUnion fun k _=>h k).subset ?_
    intro i hi
    obtain ⟨k,hk⟩ := mem_iUnion.mp hi.2
    obtain ⟨hk',hL⟩ := mem_iUnion.mp hk
    exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk',⟨hi.1,hL⟩⟩⟩
  · intro h k
    by_cases hk : k∈infiniteLayers P
    · exact h.subset fun i hi=>⟨hi.1,mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,hi.2⟩⟩⟩
    · change ¬ (costLayer P k).Infinite at hk
      exact (not_infinite.mp hk).subset inter_subset_right

end
end InvariantsUniversality.MarkedFreeze.IdealChoice



namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open Submeasure (RawSubmeasure)
open JPCube (Cantor)
open scoped Classical Topology ENNReal
noncomputable section

def rawDisagree (x y : Cantor) : Set ℕ := {i | x i≠y i}
def idealE (P : RawSubmeasure) (x y : Cantor) : Prop := P.Exh (rawDisagree x y)

def readLayers (P : RawSubmeasure) (x : Cantor) (k : ℕ) (i : ℕ) : Bool :=
  if i∈costLayer P k then x i else false

theorem readLayers_continuous (P : RawSubmeasure) : Continuous (readLayers P) := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro i
  by_cases h : i∈costLayer P k
  · simpa [readLayers,h] using (continuous_apply i : Continuous (fun x : Cantor=>x i))
  · simpa [readLayers,h] using (continuous_const : Continuous (fun _ : Cantor=>false))

theorem rawDisagree_readLayers (P : RawSubmeasure) (x y : Cantor) (k : ℕ) :
    rawDisagree (readLayers P x k) (readLayers P y k)=rawDisagree x y∩costLayer P k := by
  ext i
  by_cases h : i∈costLayer P k <;> simp [rawDisagree,readLayers,h]

theorem idealE_reduces_EThree (P : RawSubmeasure) (hN : NowhereTall P.Exh) :
    BorelRed (idealE P) CubeTrace.E3 := by
  refine ⟨readLayers P,(readLayers_continuous P).measurable,fun x y=>?_⟩
  rw [idealE,(nowhereTall_iff_costs_exact P).mp hN,costsVanish_iff_layers]
  change _ ↔ ∀ k, (rawDisagree (readLayers P x k) (readLayers P y k)).Finite
  simp only [rawDisagree_readLayers]

structure InfiniteLayerBank (P : RawSubmeasure) where
  row : ℕ ↪ ℕ
  rowInf : ∀ k, row k∈infiniteLayers P
  coords : ∀ k, ℕ ≃ ↥(costLayer P (row k))

theorem exists_infiniteLayerBank (P : RawSubmeasure) (hI : (infiniteLayers P).Infinite) :
    Nonempty (InfiniteLayerBank P) := by
  let : Infinite (infiniteLayers P) := hI.to_subtype
  let : Denumerable (infiniteLayers P) :=
    (nonempty_denumerable_iff.mpr ⟨inferInstance,inferInstance⟩).some
  let f := (Denumerable.eqv (infiniteLayers P)).symm
  let row := f.toEmbedding.trans (Function.Embedding.subtype _)
  have hInf (k : ℕ) : (costLayer P (row k)).Infinite := (f k).property
  let eq (k : ℕ) : ℕ ≃ ↥(costLayer P (row k)) := by
    let : Infinite (costLayer P (row k)) := (hInf k).to_subtype
    let : Denumerable (costLayer P (row k)) :=
      (nonempty_denumerable_iff.mpr ⟨inferInstance,inferInstance⟩).some
    exact (Denumerable.eqv _).symm
  exact ⟨⟨row,hInf,eq⟩⟩

def InfiniteLayerBank.slot {P : RawSubmeasure} (B : InfiniteLayerBank P) : (ℕ×ℕ) ↪ ℕ where
  toFun p := (B.coords p.1 p.2).val
  inj' := by
    intro ⟨k,i⟩ ⟨l,j⟩ h
    have hK : (B.coords k i).val ∈ costLayer P (B.row k) := (B.coords k i).property
    change (B.coords k i).val = (B.coords l j).val at h
    have hL : (B.coords k i).val ∈ costLayer P (B.row l) := by
      rw [h]
      exact (B.coords l j).property
    have hk : k=l := B.row.injective (by
      by_contra hkl
      exact (Set.disjoint_left.mp (costLayer_pairwise P hkl)) hK hL)
    subst l
    exact Prod.ext rfl ((B.coords k).injective (Subtype.ext h))

def InfiniteLayerBank.fold {P : RawSubmeasure} (B : InfiniteLayerBank P)
    (x : ℕ→Cantor) : Cantor :=
  Function.extend B.slot (fun p=>x p.1 p.2) (fun _=>false)

theorem InfiniteLayerBank.fold_continuous {P : RawSubmeasure} (B : InfiniteLayerBank P) :
    Continuous B.fold := by
  apply continuous_pi
  intro i
  by_cases h : ∃ p, B.slot p=i
  · obtain ⟨p,rfl⟩ := h
    have he : (fun x : ℕ→Cantor=>B.fold x (B.slot p)) = fun x=>x p.1 p.2 :=
      funext fun _=>B.slot.injective.extend_apply _ _ _
    rw [he]
    exact (continuous_apply p.2).comp (continuous_apply p.1)
  · have he : (fun x : ℕ→Cantor=>B.fold x i)=fun _=>false :=
      funext fun _=>Function.extend_apply' _ _ _ h
    rw [he]
    exact continuous_const

theorem InfiniteLayerBank.fold_at {P : RawSubmeasure} (B : InfiniteLayerBank P)
    (x : ℕ→Cantor) (p : ℕ×ℕ) : B.fold x (B.slot p)=x p.1 p.2 :=
  B.slot.injective.extend_apply _ _ _

theorem InfiniteLayerBank.rawDisagree_on {P : RawSubmeasure} (B : InfiniteLayerBank P)
    (x y : ℕ→Cantor) (k : ℕ) :
    rawDisagree (B.fold x) (B.fold y)∩costLayer P (B.row k) =
      (fun i=>B.slot (k,i)) '' rawDisagree (x k) (y k) := by
  ext n
  constructor
  · intro hn
    obtain ⟨i,hi⟩ := (B.coords k).surjective ⟨n,hn.2⟩
    have he : B.slot (k,i)=n := congrArg Subtype.val hi
    refine ⟨i,?_,he⟩
    have h := hn.1
    change B.fold x n≠B.fold y n at h
    rw [←he,B.fold_at,B.fold_at] at h
    exact h
  · rintro ⟨i,hi,rfl⟩
    refine ⟨?_,(B.coords k i).property⟩
    change B.fold x (B.slot (k,i)) ≠ B.fold y (B.slot (k,i))
    rwa [B.fold_at,B.fold_at]

theorem InfiniteLayerBank.rawDisagree_off {P : RawSubmeasure} (B : InfiniteLayerBank P)
    (x y : ℕ→Cantor) (k : ℕ) (hk : k∉range B.row) :
    rawDisagree (B.fold x) (B.fold y)∩costLayer P k = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i h
  have hn : ¬ ∃ p, B.slot p=i := by
    rintro ⟨⟨j,n⟩,rfl⟩
    have hh : B.row j≠k := fun h'=>hk ⟨j,h'⟩
    exact (Set.disjoint_left.mp (costLayer_pairwise P hh)) (B.coords j n).property h.2
  exact h.1 ((Function.extend_apply' _ _ _ hn : B.fold x i=false).trans
    (Function.extend_apply' _ _ _ hn : B.fold y i=false).symm)

theorem EThree_reduces_idealE_of_infiniteLayers (P : RawSubmeasure) (hN : NowhereTall P.Exh)
    (hI : (infiniteLayers P).Infinite) : BorelRed CubeTrace.E3 (idealE P) := by
  obtain ⟨B⟩ := exists_infiniteLayerBank P hI
  refine ⟨B.fold,B.fold_continuous.measurable,fun x y=>?_⟩
  rw [idealE,(nowhereTall_iff_costs_exact P).mp hN,costsVanish_iff_layers]
  change (∀ k,(rawDisagree (x k) (y k)).Finite) ↔ _
  constructor
  · intro h k
    by_cases hk : k∈range B.row
    · obtain ⟨j,rfl⟩ := hk
      rw [B.rawDisagree_on]
      exact (h j).image _
    · rw [B.rawDisagree_off x y k hk]
      exact finite_empty
  · intro h k
    have hk := h (B.row k)
    rw [B.rawDisagree_on] at hk
    exact hk.of_finite_image (B.slot.injective.comp (Prod.mk_right_injective k)).injOn

end
end InvariantsUniversality.MarkedFreeze.IdealChoice



namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open Submeasure ClosedBankErgodicity
open TailTurbulence (RelModel relModel_polish relIso_eq_actual_orbit
  nonmeagre_tail_permutation_orbit_fiber)
open JPCube (Cantor)
open BorelCategory (sourceOrbit)
open PolishPermutation (permTopology permTopology_polish permTopology_group)
open scoped Classical Topology
noncomputable section

local instance : TopologicalSpace (Equiv.Perm ℕ) := permTopology
local instance : PolishSpace (Equiv.Perm ℕ) := permTopology_polish
local instance : IsTopologicalGroup (Equiv.Perm ℕ) := permTopology_group

def univTailHomeo : TailBits (univ : Set ℕ) ≃ₜ Cantor :=
  Homeomorph.piCongrLeft (Y:=fun _ : ℕ=>Bool) (Equiv.Set.univ ℕ)

theorem univTail_diff (x y : TailBits (univ : Set ℕ)) :
    tailDiff univ x y=rawDisagree (univTailHomeo x) (univTailHomeo y) := by
  ext i
  have hRead (z : TailBits (univ : Set ℕ)) (h : i∈(univ : Set ℕ)) :
      univTailHomeo z i = z ⟨i,h⟩ := by
    let e : ↥(univ : Set ℕ) ≃ ℕ := Equiv.Set.univ ℕ
    change (Homeomorph.piCongrLeft (Y:=fun _ : ℕ=>Bool) e) z (e ⟨i,h⟩) = _
    exact Homeomorph.piCongrLeft_apply_apply (Y:=fun _ : ℕ=>Bool) e z ⟨i,h⟩
  constructor
  · rintro ⟨h,hd⟩
    change univTailHomeo x i ≠ univTailHomeo y i
    rw [hRead x h,hRead y h]
    exact hd
  · intro h
    change univTailHomeo x i ≠ univTailHomeo y i at h
    rw [hRead x (mem_univ _),hRead y (mem_univ _)] at h
    exact ⟨mem_univ _,h⟩

theorem singleton_small_of_tall (P : RawSubmeasure) (hTall : TallOn P.Exh univ) :
    SingletonTailSmall (regularize P) univ := by
  intro ε hE
  let A := {i : ℕ | i∈(univ : Set ℕ) ∧ ε≤(regularize P).mass {i}}
  change A.Finite
  by_contra hInf
  obtain ⟨D,hDA,hDi,hD⟩ := hTall A (subset_univ _) hInf
  have hDE : (regularize P).Exh D := (Submeasure.regularize_preserves_exh P D).mpr hD
  have hL := singletonTailSmall_of_exh (regularize P) hDE ε hE
  exact hDi (hL.subset fun i hi=>⟨hi,(hDA hi).2⟩)

theorem tall_invariant_list_common_residual (P : RawSubmeasure)
    (hTall : TallOn P.Exh univ) (f : Cantor→ℕ→Cantor) (hf : Measurable f)
    (hF : ∀ x y,idealE P x y → range (f x)=range (f y)) :
    ∃ z : Cantor,∀ᶠ x in residual Cantor,z∈range (f x) := by
  let M := regularize P
  let arity := fun _ : ℕ=>1
  let : PolishSpace (RelModel arity) := relModel_polish arity
  obtain ⟨a,ha,hr⟩ := MarkedRank.jOne_classifiable_unary.trans unaryIso_to_relIso
  let g : TailBits (univ : Set ℕ)→RelModel arity := a ∘ f ∘ univTailHomeo
  have hg : Measurable g := ha.comp (hf.comp univTailHomeo.continuous.measurable)
  have hIso (x y : TailBits (univ : Set ℕ)) :
      range (f (univTailHomeo x))=range (f (univTailHomeo y)) ↔
      sourceOrbit (Equiv.Perm ℕ) (g x) (g y) :=
    (hr _ _).trans (relIso_eq_actual_orbit arity _ _)
  have hAction (b : TailGroup M) (x : TailBits (univ : Set ℕ)) :
      sourceOrbit (Equiv.Perm ℕ) (g x) (g (b • x)) := by
    apply (hIso _ _).mp
    apply hF
    change P.Exh (rawDisagree (univTailHomeo x) (univTailHomeo (b • x)))
    rw [← univTail_diff]
    exact (Submeasure.regularize_preserves_exh P _).mp ((tailDiff_orbit M univ _ _).mpr ⟨b,rfl⟩)
  obtain ⟨y₀,hNot⟩ := nonmeagre_tail_permutation_orbit_fiber
    (singleton_small_of_tall P hTall) g hg hAction
  let D : Set Cantor := {x | range (f (univTailHomeo y₀))=range (f x)}
  have hDB : MeasurableSet D :=
    EPiTrace.measurableSet_range_eq (measurable_const : Measurable (fun _ : Cantor=>f (univTailHomeo y₀))) hf
  have hNM : ¬IsMeagre D := by
    intro h
    apply hNot
    exact (h.preimage_of_isOpenMap univTailHomeo.continuous univTailHomeo.isOpenMap).mono
      (fun x hx=>(hIso _ _).mpr hx)
  have hInv (x y : Cantor) (he : CubeTrace.E0 x y) : x∈D ↔ y∈D := by
    have hE : idealE P x y := (Submeasure.regularize_preserves_exh P _).mp (M.exh_finite he)
    change range (f (univTailHomeo y₀))=range (f x) ↔ range (f (univTailHomeo y₀))=range (f y)
    rw [hF _ _ hE]
  have hR := (AnchorLookup.e0_zero_one_on_residual (univ_mem : univ∈residual Cantor)
    hDB (fun x _ y _ h=>hInv x y h)).resolve_left hNM
  refine ⟨f (univTailHomeo y₀) 0,?_⟩
  filter_upwards [hR] with x hx
  exact hx ▸ mem_range_self 0

end
end InvariantsUniversality.MarkedFreeze.IdealChoice



namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open Submeasure (RawSubmeasure)
open JPCube (Cantor fairHaar)
open scoped Classical Topology ENNReal
noncomputable section

theorem translate_comm (x y : Cantor) : translate x y=translate y x := by
  funext i
  cases hx:x i <;> cases hy:y i <;> simp [translate,hx,hy]

theorem translate_involutive (a x : Cantor) : translate a (translate a x)=x := by
  funext i
  cases ha:a i <;> simp [translate,ha]

def translateHomeo (a : Cantor) : Cantor ≃ₜ Cantor where
  toEquiv := ⟨translate a,translate a,translate_involutive a,translate_involutive a⟩
  continuous_toFun := translate_continuous a
  continuous_invFun := translate_continuous a

theorem translate_joint_continuous : Continuous (fun p : Cantor×Cantor=>translate p.1 p.2) := by
  apply continuous_pi
  intro i
  let op (p : Bool×Bool) := if p.1 then !p.2 else p.2
  have hop : Continuous op := continuous_of_discreteTopology
  have hm : Continuous (fun p : Cantor×Cantor=>(p.1 i,p.2 i)) :=
    ((continuous_apply i).comp (continuous_fst : Continuous (Prod.fst : Cantor×Cantor→Cantor))).prodMk
      ((continuous_apply i).comp (continuous_snd : Continuous (Prod.snd : Cantor×Cantor→Cantor)))
  change Continuous (fun p : Cantor×Cantor=>op (p.1 i,p.2 i))
  exact hop.comp hm

theorem difference_translate_right (x x' y : Cantor) :
    difference (translate x y) (translate x' y)=difference x x' := by
  ext i
  rw [translate_comm x y,translate_comm x' y]
  change (translate y x i≠translate y x' i) ↔ x i≠x' i
  cases hx:x i <;> cases hx':x' i <;> cases hy:y i <;> simp [translate,hx,hx',hy]

def hitField (H : Set Cantor) : Set (Cantor×Cantor) := {p | translate p.1 p.2∈H}

theorem hitField_borel {H : Set Cantor} (hH : MeasurableSet H) : MeasurableSet (hitField H) :=
  hH.preimage translate_joint_continuous.measurable

theorem hitField_invariant (P : RawSubmeasure) {H : Set Cantor}
    (hH : ∀ x y : Cantor,P.Exh (difference x y)→(x∈H ↔ y∈H))
    {x x' : Cantor} (hx : P.Exh (difference x x')) :
    Prod.mk x ⁻¹' hitField H=Prod.mk x' ⁻¹' hitField H := by
  ext y
  exact hH _ _ ((difference_translate_right x x' y).symm ▸ hx)

theorem hitField_sections_comeager {H : Set Cantor} (hH : H∈residual Cantor) (x : Cantor) :
    Prod.mk x ⁻¹' hitField H ∈ residual Cantor :=
  residual_preimage_open (translateHomeo x).continuous (translateHomeo x).isOpenMap hH

theorem missField_sections_conull {H : Set Cantor} (hH : MeasurableSet H) (hn : fairHaar H=0)
    (x : Cantor) : Prod.mk x ⁻¹' (hitField H)ᶜ ∈ ae fairHaar := by
  apply mem_ae_iff.mpr
  change fairHaar (((translate x ⁻¹' H)ᶜ)ᶜ) = 0
  rw [compl_compl,measure_translate_preimage _ hH,hn]

theorem missField_of_comeager_never_contains_common_comeager_entry
    {H : Set Cantor} (hH : H∈residual Cantor) {f : Cantor→ℕ→Cantor}
    (hf : ∀ x n,(x,f x n) ∉ hitField H)
    {z : Cantor} (hz : ∀ᶠ x in residual Cantor,z∈range (f x)) : False := by
  have h : ∀ᶠ x in residual Cantor,translate z x∈H := hitField_sections_comeager hH z
  have hn : ∀ᶠ x in residual Cantor, False := by
    filter_upwards [h,hz] with x hx hr
    obtain ⟨n,hn⟩ := hr
    apply hf x n
    change translate x (f x n)∈H
    rwa [hn,translate_comm]
  let : PolishSpace Cantor := PolishSpace.mk
  let : Nonempty Cantor := ⟨fun _=>false⟩
  have hNil : {x : Cantor | False} ∈ residual Cantor := hn
  obtain ⟨_,h⟩ := (dense_of_mem_residual hNil).nonempty
  exact h

theorem hitField_of_null_never_contains_common_ae_entry
    {H : Set Cantor} (hH : MeasurableSet H) (hn : fairHaar H=0) {f : Cantor→ℕ→Cantor}
    (hf : ∀ x n,(x,f x n) ∈ hitField H)
    {z : Cantor} (hz : ∀ᵐ x ∂fairHaar,z∈range (f x)) : False := by
  have h : ∀ᵐ x ∂fairHaar,translate z x∉H := missField_sections_conull hH hn z
  have hp : ∀ᵐ x ∂fairHaar, False := by
    filter_upwards [h,hz] with x hx hr
    obtain ⟨n,hn'⟩ := hr
    apply hx
    have h₀ := hf x n
    change translate x (f x n)∈H at h₀
    rwa [hn',translate_comm] at h₀
  exact hp.exists.choose_spec

end
end InvariantsUniversality.MarkedFreeze.IdealChoice



namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
universe u v

variable {X : Type u} {Y : Type v}

def fieldSection (P : Set (X×Y)) (x : X) : Set Y := Prod.mk x ⁻¹' P

def SectionInvariant (E : X→X→Prop) (P : Set (X×Y)) : Prop :=
  ∀ x x',E x x'→fieldSection P x=fieldSection P x'

/-- Nonempty countable choice, everywhere, presented by Borel
functions. Finite selections are covered by repeating entries. -/
def HasCountableChoice [MeasurableSpace X] [MeasurableSpace Y]
    (E : X→X→Prop) (P : Set (X×Y)) : Prop :=
  ∃ f : X→ℕ→Y, Measurable f ∧
    (∀ x n,(x,f x n)∈P) ∧ (∀ x x',E x x'→ range (f x)=range (f x'))

def EssentiallyCountable [MeasurableSpace X] (E : X→X→Prop) : Prop :=
  ∃ (Y : Type v) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (F : Setoid Y),
    MeasurableSet {p : Y×Y | F p.1 p.2} ∧ (∀ y : Y,{z | F y z}.Countable) ∧ BorelRed E F

def ChoiceM [MeasurableSpace X] (E : X→X→Prop) : Prop :=
  ∀ (Y : Type v) [MeasurableSpace Y] [StandardBorelSpace Y]
     (μ : Measure Y) [IsProbabilityMeasure μ] (P : Set (X×Y)),
    MeasurableSet P → SectionInvariant E P →
    (∀ x,0<μ (fieldSection P x)) → HasCountableChoice E P

def ChoiceC [MeasurableSpace X] (E : X→X→Prop) : Prop :=
  ∀ (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
     (P : Set (X×Y)),
    MeasurableSet P → SectionInvariant E P →
    (∀ x,¬IsMeagre (fieldSection P x)) → HasCountableChoice E P

def ChoiceK [MeasurableSpace X] (E : X→X→Prop) : Prop :=
  ∀ (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
     (P : Set (X×Y)),
    MeasurableSet P → SectionInvariant E P →
    (∀ x,(fieldSection P x).Nonempty ∧ IsSigmaCompact (fieldSection P x)) → HasCountableChoice E P

theorem HasCountableChoice.pullback {W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Y] {f : X→W} (hf : Measurable f)
    {E : X→X→Prop} {F : W→W→Prop} (hR : ∀ x y, E x y → F (f x) (f y))
    {Q : Set (W×Y)} (h : HasCountableChoice F Q) :
    HasCountableChoice E ((Prod.map f id) ⁻¹' Q) := by
  obtain ⟨r,hr,hm,hi⟩ := h
  exact ⟨r ∘ f,hr.comp hf,fun x n=>hm (f x) n,fun x y hxy=>hi (f x) (f y) (hR x y hxy)⟩

end InvariantsUniversality.MarkedFreeze.IdealChoice

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open Submeasure (RawSubmeasure)
open JPCube (Cantor fairHaar)
open scoped Classical Topology ENNReal
noncomputable section

/-- Relabel a positive physical restriction without assuming
a monotone enumeration or altering the exhaustion relation. -/
def embedMass (P : RawSubmeasure) (e : ℕ ↪ ℕ) : RawSubmeasure where
  mass A := P.mass (e '' A)
  empty := by rw [image_empty,P.empty]
  mono := by intro S T h; exact P.mono (image_mono h)
  subadd S T := by rw [image_union]; exact P.subadd _ _
  lower S c h := by
    apply P.lower
    intro N
    have hfin : (e ⁻¹' Iio N).Finite := (finite_Iio N).preimage e.injective.injOn
    obtain ⟨k,hk⟩ := hfin.bddAbove
    refine (P.mono (show e '' S∩Iio N ⊆ e '' (S∩Iio (k+1)) from ?_)).trans (h (k+1))
    rintro _ ⟨⟨i,hi,rfl⟩,hN⟩
    exact ⟨i,⟨hi,Nat.lt_succ_of_le (hk hN)⟩,rfl⟩

theorem embedMass_exh (P : RawSubmeasure) (e : ℕ ↪ ℕ) (S : Set ℕ) :
    (embedMass P e).Exh S ↔ P.Exh (e '' S) := by
  constructor
  · intro h ε hε
    obtain ⟨n,hn⟩ := h ε hε
    change P.mass (e '' (S∩Ici n)) < ENNReal.ofReal ε at hn
    obtain ⟨N,hN⟩ := ((finite_Iio n).image e).bddAbove
    refine ⟨N+1,(P.mono (show (e '' S)∩Ici (N+1) ⊆ e '' (S∩Ici n) from ?_)).trans_lt hn⟩
    rintro _ ⟨⟨i,hi,rfl⟩,hNi⟩
    refine ⟨i,⟨hi,?_⟩,rfl⟩
    by_contra hi'
    change ¬ (n ≤ i) at hi'
    have hi'' : i∈Iio n := Nat.lt_of_not_ge hi'
    exact Nat.not_succ_le_self N (hNi.trans (hN (mem_image_of_mem _ hi'')))
  · intro h ε hε
    obtain ⟨N,hN⟩ := h ε hε
    obtain ⟨n,hn⟩ := ((finite_Iio N).preimage e.injective.injOn).bddAbove
    refine ⟨n+1,?_⟩
    change P.mass (e '' (S∩Ici (n+1))) < ENNReal.ofReal ε
    refine (P.mono (show e '' (S∩Ici (n+1)) ⊆ (e '' S)∩Ici N from ?_)).trans_lt hN
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨⟨i,hi.1,rfl⟩,?_⟩
    by_contra h
    change ¬ (N ≤ e i) at h
    have he : i ∈ e ⁻¹' Iio N := Nat.lt_of_not_ge h
    exact Nat.not_succ_le_self n (hi.2.trans (hn he))

theorem embedMass_tall (P : RawSubmeasure) (e : ℕ ↪ ℕ)
    (hT : TallOn P.Exh (range e)) : TallOn (embedMass P e).Exh univ := by
  intro B _ hB
  have hI : (e '' B).Infinite := hB.image e.injective.injOn
  obtain ⟨D,hDB,hDi,hD⟩ := hT (e '' B) (image_subset_range _ _) hI
  have he : e '' (e ⁻¹' D)=D := image_preimage_eq_of_subset (hDB.trans (image_subset_range _ _))
  refine ⟨e ⁻¹' D,?_,?_,(embedMass_exh P e _).mpr (he.symm ▸ hD)⟩
  · intro i hi
    obtain ⟨j,hj,hij⟩ := hDB hi
    exact e.injective hij ▸ hj
  · intro hF
    exact hDi (he ▸ hF.image e)

def restrictTape (e : ℕ ↪ ℕ) (x : Cantor) : Cantor := x ∘ e

def extendTape (e : ℕ ↪ ℕ) (x : Cantor) : Cantor :=
  Function.extend e x (fun _=>false)

theorem restrictTape_continuous (e : ℕ ↪ ℕ) : Continuous (restrictTape e) :=
  continuous_pi fun i=>continuous_apply (e i)

theorem extendTape_continuous (e : ℕ ↪ ℕ) : Continuous (extendTape e) := by
  apply continuous_pi
  intro i
  by_cases h : ∃ j,e j=i
  · obtain ⟨j,rfl⟩ := h
    have he : (fun x : Cantor=>extendTape e x (e j))=fun x=>x j :=
      funext fun _=>e.injective.extend_apply _ _ _
    rw [he]
    exact continuous_apply j
  · have he : (fun x : Cantor=>extendTape e x i)=fun _=>false :=
      funext fun _=>Function.extend_apply' _ _ _ h
    rw [he]
    exact continuous_const

theorem restrict_extendTape (e : ℕ ↪ ℕ) (x : Cantor) :
    restrictTape e (extendTape e x)=x := by
  funext i
  change Function.extend e x (fun _=>false) (e i)=x i
  exact e.injective.extend_apply _ _ _

theorem extendTape_diff (e : ℕ ↪ ℕ) (x y : Cantor) :
    rawDisagree (extendTape e x) (extendTape e y)=e '' rawDisagree x y := by
  ext i
  by_cases h : ∃ j,e j=i
  · obtain ⟨j,rfl⟩ := h
    change extendTape e x (e j)≠extendTape e y (e j) ↔ _
    simp [extendTape,e.injective.extend_apply,rawDisagree,e.injective.eq_iff]
  · have hx : extendTape e x i=false := Function.extend_apply' _ _ _ h
    have hy : extendTape e y i=false := Function.extend_apply' _ _ _ h
    constructor
    · exact fun hxy=>False.elim (hxy (hx.trans hy.symm))
    · rintro ⟨j,_,hj⟩
      exact False.elim (h ⟨j,hj⟩)

theorem extendTape_exact (P : RawSubmeasure) (e : ℕ ↪ ℕ) (x y : Cantor) :
    idealE (embedMass P e) x y ↔ idealE P (extendTape e x) (extendTape e y) := by
  rw [idealE,idealE,extendTape_diff,embedMass_exh]

theorem restriction_rawExh_mono (P : RawSubmeasure) {A B : Set ℕ}
    (h : A⊆B) (hB : P.Exh B) : P.Exh A := by
  intro ε hε
  obtain ⟨n,hn⟩ := hB ε hε
  exact ⟨n,(P.mono (inter_subset_inter_left _ h)).trans_lt hn⟩

theorem restrictTape_hom (P : RawSubmeasure) (e : ℕ ↪ ℕ) {x y : Cantor}
    (h : idealE P x y) : idealE (embedMass P e) (restrictTape e x) (restrictTape e y) := by
  apply (embedMass_exh P e _).mpr
  apply restriction_rawExh_mono P _ h
  rintro _ ⟨i,hi,rfl⟩
  exact hi

theorem TallOn_not_choiceM_fair (P : RawSubmeasure) (e : ℕ ↪ ℕ)
    (hp : ¬P.Exh (range e)) (ht : TallOn P.Exh (range e)) :
    ∃ Q : Set (Cantor×Cantor), MeasurableSet Q ∧ SectionInvariant (idealE P) Q ∧
      (∀ x, fairHaar (fieldSection Q x)=1) ∧ ¬ HasCountableChoice (idealE P) Q := by
  let P' := embedMass P e
  have hp' : ¬P'.Exh univ := fun h=>hp (by
    have hh := (embedMass_exh P e univ).mp h
    rwa [image_univ] at hh)
  obtain ⟨H,hHB,hHC,hHN,hI⟩ := exists_invariant_comeager_null hp'
  let Q := (Prod.map (restrictTape e) id) ⁻¹' (hitField H)ᶜ
  have hQ : MeasurableSet Q := (hitField_borel hHB).compl.preimage
    (((restrictTape_continuous e).measurable.comp measurable_fst).prodMk measurable_snd)
  have hQi : SectionInvariant (idealE P) Q := by
    intro x y h
    change (Prod.mk (restrictTape e x) ⁻¹' hitField H)ᶜ =
      (Prod.mk (restrictTape e y) ⁻¹' hitField H)ᶜ
    rw [hitField_invariant P' hI (restrictTape_hom P e h)]
  refine ⟨Q,hQ,hQi,fun x=>?_,?_⟩
  · have ha := missField_sections_conull hHB hHN (restrictTape e x)
    exact (prob_compl_eq_zero_iff (hQ.preimage (measurable_const.prodMk measurable_id))).mp
      (mem_ae_iff.mp ha)
  · rintro ⟨f,hf,hm,hi⟩
    let f' := f ∘ extendTape e
    have hf' : Measurable f' := hf.comp (extendTape_continuous e).measurable
    have hi' (x y : Cantor) (h : idealE P' x y) : range (f' x)=range (f' y) :=
      hi _ _ ((extendTape_exact P e x y).mp h)
    obtain ⟨z,hz⟩ := tall_invariant_list_common_residual P' (embedMass_tall P e ht) f' hf' hi'
    apply missField_of_comeager_never_contains_common_comeager_entry hHC _ hz
    intro x n
    have hh := hm (extendTape e x) n
    change (restrictTape e (extendTape e x), f' x n)∉hitField H at hh
    rwa [restrict_extendTape] at hh

theorem choiceM_implies_nowhereTall (P : RawSubmeasure)
    (hM : ChoiceM.{0,0} (idealE P)) : NowhereTall P.Exh := by
  intro A hA hTall
  have hAi : A.Infinite := fun hF=>hA ((Submeasure.regularize_preserves_exh P _).mp
    ((Submeasure.regularize P).exh_finite hF))
  let : Infinite A := hAi.to_subtype
  let : Denumerable A := (nonempty_denumerable_iff.mpr ⟨inferInstance,inferInstance⟩).some
  let e : ℕ↪ℕ := (Denumerable.eqv A).symm.toEmbedding.trans (Function.Embedding.subtype A)
  have he : range e=A := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact ((Denumerable.eqv A).symm j).property
    · intro hi
      exact ⟨Denumerable.eqv A ⟨i,hi⟩,congrArg Subtype.val ((Denumerable.eqv A).symm_apply_apply _)⟩
  obtain ⟨Q,hQ,hI,hFull,hn⟩ := TallOn_not_choiceM_fair P e (he.symm ▸ hA) (he.symm ▸ hTall)
  exact hn (hM Cantor fairHaar Q hQ hI (fun x=>by rw [hFull]; norm_num))

end
end InvariantsUniversality.MarkedFreeze.IdealChoice



namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal
open JPCube (Cantor)
open Submeasure (RawSubmeasure costTailLE costTailLE_isClosed)
noncomputable section

def tailGauge (P : RawSubmeasure) (A : Set ℕ) : ℝ≥0∞ := ⨅ n : ℕ,P.mass (A∩Ici n)

theorem tailGauge_antitone_index (P : RawSubmeasure) (A : Set ℕ) :
    Antitone (fun n : ℕ=>P.mass (A∩Ici n)) :=
  fun _ _ h => P.mono (inter_subset_inter_right _ (Ici_subset_Ici.mpr h))

theorem tailGauge_eq_zero (P : RawSubmeasure) (A : Set ℕ) : tailGauge P A = 0 ↔ P.Exh A := by
  constructor
  · intro h ε hε
    have he : tailGauge P A < ENNReal.ofReal ε := by rw [h]; exact ENNReal.ofReal_pos.mpr hε
    exact iInf_lt_iff.mp he
  · intro h
    by_contra hn
    obtain ⟨ε,_,hε,hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr hn)
    obtain ⟨n,hn⟩ := h ε (ENNReal.ofReal_pos.mp hε)
    exact (not_lt_of_ge (iInf_le (fun n : ℕ=>P.mass (A∩Ici n)) n)) (hn.trans hlt)

theorem tailGauge_mono (P : RawSubmeasure) {A B : Set ℕ} (h : A ⊆ B) :
    tailGauge P A ≤ tailGauge P B :=
  iInf_mono fun _ => P.mono (inter_subset_inter_left _ h)

theorem tailGauge_subadd (P : RawSubmeasure) (A B : Set ℕ) :
    tailGauge P (A∪B) ≤ tailGauge P A+tailGauge P B := by
  unfold tailGauge
  rw [ENNReal.iInf_add_iInf (fun i j=>⟨max i j,
    add_le_add (tailGauge_antitone_index P A (le_max_left i j))
      (tailGauge_antitone_index P B (le_max_right i j))⟩)]
  apply iInf_mono
  intro n
  rw [union_inter_distrib_right]
  exact P.subadd _ _

def idealDist (P : RawSubmeasure) (x y : Cantor) : ℝ≥0∞ := tailGauge P (difference x y)

theorem idealDist_triangle (P : RawSubmeasure) (x y z : Cantor) :
    idealDist P x z ≤ idealDist P x y + idealDist P y z := by
  refine (tailGauge_mono P (show difference x z ⊆ difference x y ∪ difference y z from ?_)).trans
    (tailGauge_subadd _ _ _)
  intro i hi
  by_cases h : x i = y i
  · exact Or.inr (show y i ≠ z i from fun e=>hi (h.trans e))
  · exact Or.inl h

theorem idealDist_symm (P : RawSubmeasure) (x y : Cantor) : idealDist P x y = idealDist P y x := by
  exact congrArg (tailGauge P) (Set.ext fun i=>ne_comm)

theorem idealDist_zero_of_E (P : RawSubmeasure) {x y : Cantor} (h : idealE P x y) :
    idealDist P x y = 0 := (tailGauge_eq_zero P _).mpr h

theorem idealDist_congr_left (P : RawSubmeasure) {x x' : Cantor} (h : idealE P x x')
    (y : Cantor) : idealDist P x y = idealDist P x' y := by
  have h0 := idealDist_zero_of_E P h
  have h1 := idealDist_triangle P x x' y
  have h2 := idealDist_triangle P x' x y
  rw [idealDist_symm P x' x,h0,zero_add] at h2
  rw [h0,zero_add] at h1
  exact le_antisymm h1 h2

def idealBallField (P : RawSubmeasure) (r : ℝ≥0∞) : Set (Cantor×Cantor) :=
  {p | idealDist P p.1 p.2 < r}

def physicalRadius (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((1/2:ℝ)^m)

theorem translate_support (x y : Cantor) : support (translate x y) = difference x y := by
  ext i
  cases hx : x i <;> cases hy : y i <;> simp [support,difference,translate,hx,hy]

theorem idealBall_as_closed_hits (P : RawSubmeasure) (r : ℝ≥0∞) :
    idealBallField P r = ⋃ c : {q : ℚ // (Real.toNNReal q : ℝ≥0∞) < r},
      ⋃ n : ℕ, (fun p : Cantor×Cantor => translate p.1 p.2) ⁻¹'
        costTailLE P n (Real.toNNReal c.val : ℝ≥0∞) := by
  ext p
  constructor
  · intro hp
    obtain ⟨n,hn⟩ := iInf_lt_iff.mp (show tailGauge P (difference p.1 p.2)<r from hp)
    obtain ⟨q,_,hq,hr⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hn
    refine mem_iUnion.mpr ⟨⟨q,hr⟩,mem_iUnion.mpr ⟨n,?_⟩⟩
    change P.mass (support (translate p.1 p.2)∩Ici n) ≤ (Real.toNNReal q : ℝ≥0∞)
    rw [translate_support]
    exact hq.le
  · intro hp
    obtain ⟨c,hc⟩ := mem_iUnion.mp hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp hc
    change P.mass (support (translate p.1 p.2)∩Ici n) ≤ (Real.toNNReal c.val : ℝ≥0∞) at hn
    rw [translate_support] at hn
    exact (iInf_le (fun n : ℕ=>P.mass (difference p.1 p.2∩Ici n)) n).trans_lt
      (hn.trans_lt c.property)

theorem idealBallField_borel (P : RawSubmeasure) (r : ℝ≥0∞) :
    MeasurableSet (idealBallField P r) := by
  rw [idealBall_as_closed_hits]
  exact MeasurableSet.iUnion fun c=>MeasurableSet.iUnion fun n=>
    (costTailLE_isClosed P n (Real.toNNReal c.val : ℝ≥0∞)).measurableSet.preimage translate_joint_continuous.measurable

theorem idealBallField_Ksigma (P : RawSubmeasure) (r : ℝ≥0∞) (x : Cantor) :
    IsSigmaCompact (fieldSection (idealBallField P r) x) := by
  rw [fieldSection,idealBall_as_closed_hits]
  simp only [preimage_iUnion,preimage_preimage]
  refine isSigmaCompact_iUnion _ fun c=>isSigmaCompact_iUnion_of_isCompact _ fun n=>?_ 
  have hc : Continuous (fun y : Cantor => translate x y) := translate_continuous x
  exact ((costTailLE_isClosed P n (Real.toNNReal c.val : ℝ≥0∞)).preimage hc).isCompact

theorem idealBallField_invariant (P : RawSubmeasure) (r : ℝ≥0∞) :
    SectionInvariant (idealE P) (idealBallField P r) := by
  intro x x' h
  ext y
  change idealDist P x y < r ↔ idealDist P x' y < r
  rw [idealDist_congr_left P h]

theorem idealBallField_nonempty (P : RawSubmeasure) {r : ℝ≥0∞} (hr : 0 < r) (x : Cantor) :
    (fieldSection (idealBallField P r) x).Nonempty := by
  refine ⟨x,?_⟩
  change idealDist P x x < r
  have he : difference x x = ∅ := Set.ext fun i=>by simp [difference]
  have hz : idealDist P x x = 0 := by simp [idealDist,tailGauge,he,P.empty]
  rwa [hz]

theorem translateOnes_dist (P : RawSubmeasure) (x : Cantor) :
    idealDist P x (translate (fun _=>true) x) = tailGauge P univ := by
  apply congrArg (tailGauge P)
  ext i
  cases x i <;> simp [translate,difference]

theorem tall_not_choiceK (P : RawSubmeasure) (hTall : TallOn P.Exh univ)
    (hP : ¬P.Exh univ) : ¬ ChoiceK.{0,0} (idealE P) := by
  intro hK
  let : PolishSpace Cantor := PolishSpace.mk
  have hC (m : ℕ) : HasCountableChoice (idealE P) (idealBallField P (physicalRadius m)) :=
    hK Cantor _ (idealBallField_borel P _) (idealBallField_invariant P _)
      (fun x=>⟨idealBallField_nonempty P (show 0 < physicalRadius m from ENNReal.ofReal_pos.mpr (by positivity)) x,
              idealBallField_Ksigma P _ x⟩)
  simp only [HasCountableChoice] at hC
  choose f hf hIn hInv using hC
  have hR (m : ℕ) : ∃ z : Cantor, ∀ᶠ x in residual Cantor,z∈range (f m x) :=
    tall_invariant_list_common_residual P hTall (f m) (hf m) (hInv m)
  choose z hz using hR
  have hG : ∀ᶠ x in residual Cantor, ∀ m : ℕ, z m ∈ range (f m x) :=
    eventually_countable_forall.mpr hz
  have hG' : ∀ᶠ x in residual Cantor, ∀ m : ℕ, z m ∈ range (f m (translate (fun _=>true) x)) :=
    residual_preimage_open (translateHomeo (fun _=>true)).continuous
      (translateHomeo (fun _=>true)).isOpenMap hG
  obtain ⟨x,hx,hx'⟩ := (dense_of_mem_residual (hG.and hG')).nonempty
  let y := translate (fun _=>true) x
  have hBig : 0 < idealDist P x y := by
    rw [translateOnes_dist, pos_iff_ne_zero]
    exact fun h => hP ((tailGauge_eq_zero P _).mp h)
  obtain ⟨a,_,ha,hA⟩ := ENNReal.lt_iff_exists_real_btwn.mp hBig
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one
    (half_pos (ENNReal.ofReal_pos.mp ha)) (show (1/2:ℝ)<1 by norm_num)
  obtain ⟨i,hi⟩ := hx m
  obtain ⟨j,hj⟩ := hx' m
  have hxz : idealDist P x (z m) < physicalRadius m := hi ▸ hIn m x i
  have hyz : idealDist P (z m) y < physicalRadius m := by
    rw [idealDist_symm]
    exact hj ▸ hIn m y j
  have hRadius : physicalRadius m + physicalRadius m < ENNReal.ofReal a := by
    rw [physicalRadius,← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp ha)).mpr (by linarith)
  exact (not_lt_of_ge ((idealDist_triangle P _ _ _).trans (add_le_add hxz.le hyz.le)))
    (hRadius.trans hA)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open Submeasure (RawSubmeasure)
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

theorem choiceK_restriction (P : RawSubmeasure) (e : ℕ↪ℕ)
    (hK : ChoiceK.{0,0} (idealE P)) : ChoiceK.{0,0} (idealE (embedMass P e)) := by
  intro Y _ _ _ _ H hH hI hSec
  let Q := (Prod.map (restrictTape e) id) ⁻¹' H
  have hQ := hH.preimage ((restrictTape_continuous e).measurable.prodMap measurable_id)
  have hQI : SectionInvariant (idealE P) Q := by
    intro x y h
    exact hI _ _ (restrictTape_hom P e h)
  have hQSec (x : Cantor) :
      (fieldSection Q x).Nonempty ∧ IsSigmaCompact (fieldSection Q x) := hSec (restrictTape e x)
  have h := hK Y Q hQ hQI hQSec
  have hp := h.pullback (extendTape_continuous e).measurable
    (fun x y=>(extendTape_exact P e x y).mp)
  have hEq : (Prod.map (extendTape e) id) ⁻¹' Q = H := by
    ext p
    change (restrictTape e (extendTape e p.1),p.2)∈H ↔ p∈H
    rw [restrict_extendTape]
  rwa [hEq] at hp

theorem choiceK_implies_nowhereTall (P : RawSubmeasure)
    (hK : ChoiceK.{0,0} (idealE P)) : NowhereTall P.Exh := by
  intro A hA hTall
  have hAi : A.Infinite := fun hF=>hA ((Submeasure.regularize_preserves_exh P _).mp
    ((Submeasure.regularize P).exh_finite hF))
  let : Infinite A := hAi.to_subtype
  let : Denumerable A := (nonempty_denumerable_iff.mpr ⟨inferInstance,inferInstance⟩).some
  let e : ℕ↪ℕ := (Denumerable.eqv A).symm.toEmbedding.trans (Function.Embedding.subtype A)
  have he : range e=A := by
    ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact ((Denumerable.eqv A).symm j).property
    · intro hi
      exact ⟨Denumerable.eqv A ⟨i,hi⟩,congrArg Subtype.val ((Denumerable.eqv A).symm_apply_apply _)⟩
  have hne : ¬ (embedMass P e).Exh univ := by
    intro h
    apply hA
    have hh := (embedMass_exh P e univ).mp h
    rwa [image_univ,he] at hh
  exact tall_not_choiceK (embedMass P e) (embedMass_tall P e (he.symm ▸ hTall)) hne
    (choiceK_restriction P e hK)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
open Submeasure (RawSubmeasure)
open JPCube (Cantor)

noncomputable section

universe u w v
variable {X : Type u} {W : Type w} [MeasurableSpace X] [MeasurableSpace W]
variable {E : X→X→Prop} {F : W→W→Prop}

/-- Enough for all invariant-section property transfers: an exact
reduction with a Borel physical section up to the source relation. -/
structure FieldRelationRetraction (E : X→X→Prop) (F : W→W→Prop) where
  read : X→W
  lift : W→X
  mRead : Measurable read
  mLift : Measurable lift
  exactRead : ∀ x y, E x y ↔ F (read x) (read y)
  respectsLift : ∀ w w', F w w' → E (lift w) (lift w')
  restores : ∀ x,E (lift (read x)) x

variable {Y : Type v} [MeasurableSpace Y]

def FieldRelationRetraction.transportField (T : FieldRelationRetraction E F) (P : Set (X×Y)) :
    Set (W×Y) := (Prod.map T.lift id) ⁻¹' P

omit [MeasurableSpace Y] in
theorem FieldRelationRetraction.transportField_section (T : FieldRelationRetraction E F)
    (P : Set (X×Y)) (w : W) :
    fieldSection (T.transportField P) w = fieldSection P (T.lift w) := rfl

theorem FieldRelationRetraction.transportField_borel (T : FieldRelationRetraction E F)
    {P : Set (X×Y)} (hb : MeasurableSet P) : MeasurableSet (T.transportField P) :=
  hb.preimage (T.mLift.prodMap measurable_id)

omit [MeasurableSpace Y] in
theorem FieldRelationRetraction.transportField_invariant (T : FieldRelationRetraction E F)
    {P : Set (X×Y)} (hi : SectionInvariant E P) : SectionInvariant F (T.transportField P) :=
  fun w w' h=>hi (T.lift w) (T.lift w') (T.respectsLift w w' h)

theorem FieldRelationRetraction.pullChoice (T : FieldRelationRetraction E F)
    {P : Set (X×Y)} (hi : SectionInvariant E P) (h : HasCountableChoice F (T.transportField P)) :
    HasCountableChoice E P := by
  have hpc := HasCountableChoice.pullback T.mRead (fun x y=> (T.exactRead x y).mp) h
  have he : (Prod.map T.read id) ⁻¹' T.transportField P = P := by
    ext p
    exact Set.ext_iff.mp (hi _ _ (T.restores p.1)) p.2
  rwa [he] at hpc

theorem FieldRelationRetraction.choiceK_pullback (T : FieldRelationRetraction E F)
    (hK : ChoiceK.{w,v} F) : ChoiceK.{u,v} E := by
  intro Y _ _ _ _ P hB hI hP
  apply T.pullChoice hI
  exact hK Y _ (T.transportField_borel hB) (T.transportField_invariant hI)
    (fun w=>hP (T.lift w))

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.FieldRelationRetraction.choiceK_pullback

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
open JPCube (Cantor)
open Submeasure (RawSubmeasure)
noncomputable section

theorem readLayers_exact (P : RawSubmeasure) (hN : NowhereTall P.Exh) (x y : Cantor) :
    idealE P x y ↔ CubeTrace.E3 (readLayers P x) (readLayers P y) := by
  rw [idealE,(nowhereTall_iff_costs_exact P).mp hN,costsVanish_iff_layers]
  change _ ↔ ∀ k,(rawDisagree (readLayers P x k) (readLayers P y k)).Finite
  simp only [rawDisagree_readLayers]

def foldLayers (P : RawSubmeasure) (z : ℕ→Cantor) (i : ℕ) : Bool :=
  if h : ∃ k : ℕ, i∈costLayer P k then z (Nat.find h) i else false

theorem foldLayers_at (P : RawSubmeasure) (z : ℕ→Cantor) {k i : ℕ} (h : i∈costLayer P k) :
    foldLayers P z i = z k i := by
  have hex : ∃ j : ℕ, i∈costLayer P j := ⟨k,h⟩
  have he : Nat.find hex = k := by
    by_contra hne
    exact Set.disjoint_left.mp (costLayer_pairwise P hne) (Nat.find_spec hex) h
  rw [foldLayers,dite_eq_left hex,he]

theorem foldLayers_continuous (P : RawSubmeasure) : Continuous (foldLayers P) := by
  apply continuous_pi
  intro i
  by_cases h : ∃ k : ℕ, i∈costLayer P k
  · have he : (fun z : ℕ→Cantor=>foldLayers P z i) = fun z=>z (Nat.find h) i :=
      funext fun _=>dite_eq_left h
    rw [he]
    exact (continuous_apply i : Continuous (fun x : Cantor=>x i)).comp (continuous_apply (Nat.find h))
  · have he : (fun z : ℕ→Cantor=>foldLayers P z i) = fun _=>false := funext fun _=>dite_eq_right h
    rw [he]
    exact continuous_const

theorem foldLayers_respects (P : RawSubmeasure) (hN : NowhereTall P.Exh) {z z' : ℕ→Cantor}
    (h : CubeTrace.E3 z z') : idealE P (foldLayers P z) (foldLayers P z') := by
  rw [idealE,(nowhereTall_iff_costs_exact P).mp hN,costsVanish_iff_layers]
  intro k
  have hB : (rawDisagree (z k) (z' k)).Finite := h k
  refine hB.subset ?_
  rintro i ⟨hi,hk⟩
  change foldLayers P z i ≠ foldLayers P z' i at hi
  rwa [foldLayers_at P z hk,foldLayers_at P z' hk] at hi

theorem foldLayers_read_related (P : RawSubmeasure) (hN : NowhereTall P.Exh) (x : Cantor) :
    idealE P (foldLayers P (readLayers P x)) x := by
  rw [idealE,(nowhereTall_iff_costs_exact P).mp hN,costsVanish_iff_layers]
  intro k
  apply Set.Finite.subset finite_empty
  rintro i ⟨hi,hk⟩
  change foldLayers P (readLayers P x) i ≠ x i at hi
  rw [foldLayers_at P (readLayers P x) hk,readLayers,ite_eq_left hk] at hi
  exact (hi rfl).elim

def nowhereTall_fieldRetraction (P : RawSubmeasure) (hN : NowhereTall P.Exh) :
    FieldRelationRetraction (idealE P) CubeTrace.E3 where
  read := readLayers P
  lift := foldLayers P
  mRead := (readLayers_continuous P).measurable
  mLift := (foldLayers_continuous P).measurable
  exactRead := readLayers_exact P hN
  respectsLift := fun _ _=>foldLayers_respects P hN
  restores := foldLayers_read_related P hN

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.nowhereTall_fieldRetraction


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open Submeasure (RawSubmeasure)
open scoped Topology

universe v

/-- Exact two directions once the actual row-K source is supplied.
The backwards direction uses the checked separating rational-class
ball field, not a smoothness implication about arbitrary relations. -/
theorem choiceK_exact_of_rows (P : RawSubmeasure) (hRows : ChoiceK.{0,v} CubeTrace.E3)
    (hSmallTarget : ChoiceK.{0,v} (idealE P) → ChoiceK.{0,0} (idealE P)) :
    ChoiceK.{0,v} (idealE P) ↔ NowhereTall P.Exh :=
  ⟨fun h => choiceK_implies_nowhereTall P (hSmallTarget h),
    fun h=> (nowhereTall_fieldRetraction P h).choiceK_pullback hRows⟩

end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.choiceK_exact_of_rows


open Set Filter Function Topology TopologicalSpace
open scoped Topology Uniformity

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open JPCube (Cantor)
open FreshExtract (Baire residual_frozen_continuity_slice)
open FreshHull (dummy)

abbrev Rows := ℕ → Cantor

def flipRow (g : ℕ) (x : Cantor) : Cantor := fun i => x i != g.testBit i

def flipRows (g : Baire) (x : Rows) : Rows := fun n => flipRow (g n) (x n)

theorem flipRow_involutive (g : ℕ) (x : Cantor) : flipRow g (flipRow g x) = x := by
  funext i
  cases hx : x i <;> cases hg : g.testBit i <;> simp [flipRow,hx,hg]

theorem flipRows_continuous : Continuous (fun p : Rows × Baire => flipRows p.2 p.1) := by
  apply continuous_pi
  intro n
  apply continuous_pi
  intro i
  let localBit (a : Bool × ℕ) := a.1 != a.2.testBit i
  have hrow : Continuous (fun p : Rows × Baire => p.1 n) :=
    (continuous_apply n : Continuous (fun r : Rows => r n)).comp continuous_fst
  have hbit : Continuous (fun p : Rows × Baire => p.1 n i) :=
    (continuous_apply i : Continuous (fun r : Cantor => r i)).comp hrow
  have hmask : Continuous (fun p : Rows × Baire => p.2 n) :=
    (continuous_apply n : Continuous (fun r : Baire => r n)).comp continuous_snd
  have ha : Continuous (fun p : Rows × Baire => (p.1 n i,p.2 n)) := hbit.prodMk hmask
  exact (continuous_of_discreteTopology : Continuous localBit).comp ha

/-- This is the actual diagonal group-action change of variables, not just
a map with dense image. An individual row uses a finite natural-number mask. -/
def flipWarp : Rows × Baire ≃ₜ Rows × Baire where
  toEquiv :=
    ⟨fun p => (flipRows p.2 p.1,p.2),fun p => (flipRows p.2 p.1,p.2),
      fun p => Prod.ext (funext fun n => flipRow_involutive (p.2 n) (p.1 n)) rfl,
      fun p => Prod.ext (funext fun n => flipRow_involutive (p.2 n) (p.1 n)) rfl⟩
  continuous_toFun := flipRows_continuous.prodMk continuous_snd
  continuous_invFun := flipRows_continuous.prodMk continuous_snd

def rowRelation (x y : Rows) : Prop := ∀ n : ℕ, TauCeti.eZero (x n) (y n)

theorem flipRows_related (g : Baire) (x : Rows) : rowRelation x (flipRows g x) := by
  intro n
  apply TauCeti.eZero_iff.mpr
  refine eventually_atTop.mpr ⟨g n + 1,?_⟩
  intro i hi
  have hpow : i < 2 ^ i := Nat.lt_two_pow_self
  have hp : g n < 2 ^ i := (Nat.le_of_lt (lt_of_lt_of_le (Nat.lt_succ_self _) hi)).trans_lt hpow
  simp [flipRows,flipRow,Nat.testBit_eq_false_of_lt hp]

def rowMask (x y : Cantor) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if x n = y n then rowMask x y n else rowMask x y n ^^^ 2^n

theorem rowMask_bit (x y : Cantor) (m i : ℕ) :
    (rowMask x y m).testBit i = if i < m then x i != y i else false := by
  induction m with
  | zero => simp [rowMask]
  | succ n ih =>
    by_cases h : i = n
    · subst i
      cases hx : x n <;> cases hy : y n <;>
        simp [rowMask,hx,hy,ih,Nat.testBit_xor]
    · have hlt : i < n + 1 ↔ i < n := by omega
      by_cases he : x n = y n
      · rw [rowMask,ite_eq_left he,ih]
        simp only [hlt]
      · rw [rowMask,ite_eq_right he,Nat.testBit_xor,Nat.testBit_two_pow_of_ne (Ne.symm h),ih]
        simp [hlt]

theorem rowMask_hits (x y : Cantor) {m i : ℕ} (h : i < m) :
    flipRow (rowMask x y m) x i = y i := by
  rw [flipRow,rowMask_bit,ite_eq_left h]
  cases x i <;> cases y i <;> rfl

theorem rowFlip_hits_open (x y : Cantor) {O : Set Cantor} (hO : IsOpen O) (hy : y ∈ O) :
    ∃ k : ℕ, flipRow k x ∈ O := by
  obtain ⟨I,V,hV,hVO⟩ := isOpen_pi_iff.mp hO y hy
  obtain ⟨N,hN⟩ := I.bddAbove
  refine ⟨rowMask x y (N+1),hVO ?_⟩
  intro i hi
  rw [rowMask_hits x y (Nat.lt_succ_of_le (hN hi))]
  exact (hV i hi).2

def rowSlice (n : ℕ) (y : Rows) : Set Rows := {x | ∀ j : Fin n, x j.val = y j.val}

theorem flipWarp_stays_in_slice (x : Rows) (z t : Baire) (n : ℕ)
    (h : ∀ i : Fin n, t i.val = z i.val) :
    (flipWarp (x,t)).1 ∈ rowSlice n (flipWarp (x,z)).1 := by
  intro j
  change flipRow (t j.val) (x j.val) = flipRow (z j.val) (x j.val)
  rw [h j]

theorem flipWarp_dense_in_slice (x : Rows) (z : Baire) (n : ℕ) (U : Set Rows)
    (hU : IsOpen U) (hne : (U ∩ rowSlice n (flipWarp (x,z)).1).Nonempty) :
    ∃ t : Baire, (∀ i : Fin n, t i.val = z i.val) ∧ (flipWarp (x,t)).1 ∈ U := by
  classical
  obtain ⟨y,hyU,hyS⟩ := hne
  obtain ⟨I,W,hW,hWU⟩ := isOpen_pi_iff.mp hU y hyU
  have hHit (i : ℕ) (hi : i ∈ I) : ∃ k, flipRow k (x i) ∈ W i :=
    rowFlip_hits_open (x i) (y i) (hW i hi).1 (hW i hi).2
  let t (i : ℕ) : ℕ := if h : i < n then z i else if hi : i ∈ I then (hHit i hi).choose else 0
  refine ⟨t,fun i => dite_eq_left i.isLt,hWU ?_⟩
  intro i hi
  change flipRow (t i) (x i) ∈ W i
  by_cases h : i < n
  · have hEq := hyS ⟨i,h⟩
    change y i = flipRow (z i) (x i) at hEq
    rw [show t i = z i from dite_eq_left h,←hEq]
    exact (hW i hi).2
  · rw [show t i = (hHit i hi).choose from by simp [t,h,show i ∈ I from hi]]
    exact (hHit i hi).choose_spec

theorem finite_rows_capture_category {f : Rows → ℕ → Cantor} (hf : Measurable f)
    (hInv : ∀ x y : Rows, rowRelation x y → range (f x) = range (f y)) :
    ∃ C : Set Rows, IsGδ C ∧ ∀ᶠ y in residual Rows, f y 0 ≠ dummy →
      ∃ n,
      (∀ U : Set Rows, IsOpen U → (U ∩ rowSlice n y).Nonempty →
        (U ∩ (C ∩ rowSlice n y)).Nonempty) ∧
        ∀ q ∈ C ∩ rowSlice n y, f q 0 = f y 0 := by
  have hm : Measurable (fun x : Rows => f x 0) := (measurable_pi_apply 0).comp hf
  apply residual_frozen_continuity_slice flipWarp (fun x : Rows => f x 0) hm _ rowSlice
    flipWarp_stays_in_slice (Eventually.of_forall flipWarp_dense_in_slice)
  intro x
  refine (countable_range (f x)).mono ?_
  rintro y ⟨g,rfl⟩
  change f (flipRows g x) 0 ∈ range (f x)
  rw [hInv x _ (flipRows_related g x)]
  exact mem_range_self 0

end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.flipRows_related
#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.flipWarp_dense_in_slice
#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.finite_rows_capture_category


open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open JPCube (Cantor fairHaar)
open FreshExtract (residual_preserved)
open FreshHull (dummy)
open Chapter8.ClassHitTests
noncomputable section

def flipRowHomeo (g : ℕ) : Cantor ≃ₜ Cantor where
  toEquiv := ⟨flipRow g,flipRow g,flipRow_involutive g,flipRow_involutive g⟩
  continuous_toFun := by
    apply continuous_pi
    intro i
    let op (b : Bool) := b != g.testBit i
    exact (continuous_of_discreteTopology : Continuous op).comp (continuous_apply i)
  continuous_invFun := by
    apply continuous_pi
    intro i
    let op (b : Bool) := b != g.testBit i
    exact (continuous_of_discreteTopology : Continuous op).comp (continuous_apply i)

theorem flipRow_zero (x : Cantor) : flipRow 0 x = x := by
  funext i
  simp [flipRow]

theorem flipRow_xor (a b : ℕ) (x : Cantor) :
    flipRow a (flipRow b x) = flipRow (a ^^^ b) x := by
  funext i
  rw [flipRow,flipRow,flipRow,Nat.testBit_xor]
  cases x i <;> cases a.testBit i <;> cases b.testBit i <;> rfl

theorem rowMask_of_eZero {x y : Cantor} (h : TauCeti.eZero x y) :
    ∃ g : ℕ, flipRow g x = y := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (TauCeti.eZero_iff.mp h)
  refine ⟨rowMask x y n,?_⟩
  funext i
  by_cases hni : i < n
  · exact rowMask_hits x y hni
  · rw [flipRow,rowMask_bit,ite_eq_right hni]
    simpa using hn i (Nat.le_of_not_gt hni)

theorem exists_eZero_invariant_comeager_null :
    ∃ H : Set Cantor, MeasurableSet H ∧ H ∈ residual Cantor ∧ fairHaar H = 0 ∧
      (∀ x y : Cantor, TauCeti.eZero x y → (x ∈ H ↔ y ∈ H)) := by
  let b (n : ℕ) : ℝ≥0∞ := ((n+1 : ℕ) : ℝ≥0∞)⁻¹
  have hPos (n : ℕ) : 0 < b n := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  choose U hUo hUd hUb using fun n => dense_open_budget (b n) (hPos n)
  let G : Set Cantor := ⋂ n, U n
  have hGB : MeasurableSet G := MeasurableSet.iInter fun n => (hUo n).measurableSet
  have hGr : G ∈ residual Cantor := by
    filter_upwards [eventually_countable_forall.mpr (fun n => residual_of_dense_open (hUo n) (hUd n))] with x hx
    exact mem_iInter.mpr hx
  have hGzero : fairHaar G = 0 := by
    by_contra hn
    obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt hn
    have hle : b n ≤ (n : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)
    exact (not_lt_of_ge ((measure_mono (iInter_subset U n)).trans ((hUb n).trans hle))) hn
  let H : Set Cantor := ⋂ g : ℕ, flipRow g ⁻¹' G
  refine ⟨H,MeasurableSet.iInter (fun g => hGB.preimage (flipRowHomeo g).continuous.measurable),?_,?_,?_⟩
  · filter_upwards [eventually_countable_forall.mpr
      (fun g : ℕ => residual_preserved (flipRowHomeo g) hGr)] with x hx
    exact mem_iInter.mpr hx
  · refine le_antisymm ?_ bot_le
    have hsub : H ⊆ G := by
      intro x hx
      have hh := mem_iInter.mp hx 0
      change flipRow 0 x ∈ G at hh
      rwa [flipRow_zero] at hh
    exact (measure_mono hsub).trans_eq hGzero
  · intro x y hxy
    obtain ⟨g,hg⟩ := rowMask_of_eZero hxy
    have hg' : flipRow g y = x := by rw [←hg,flipRow_involutive]
    constructor <;> intro h
    · apply mem_iInter.mpr
      intro t
      change flipRow t y ∈ G
      rw [←hg,flipRow_xor]
      exact mem_iInter.mp h (t ^^^ g)
    · apply mem_iInter.mpr
      intro t
      change flipRow t x ∈ G
      rw [←hg',flipRow_xor]
      exact mem_iInter.mp h (t ^^^ g)

def rowHit (H : Set Cantor) : Set (Rows × Cantor) :=
  {p | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ rawXor (p.1 n) p.2 ∈ H}

theorem rowHit_borel {H : Set Cantor} (hH : MeasurableSet H) : MeasurableSet (rowHit H) := by
  have he : rowHit H = ⋂ N : ℕ, ⋃ n : ℕ,
      {p : Rows × Cantor | N ≤ n ∧ rawXor (p.1 n) p.2 ∈ H} := by ext p; simp [rowHit]
  rw [he]
  refine MeasurableSet.iInter (fun N => MeasurableSet.iUnion fun n => ?_)
  by_cases h : N ≤ n
  · have heq : {p : Rows × Cantor | N ≤ n ∧ rawXor (p.1 n) p.2 ∈ H} =
          (fun p : Rows × Cantor => rawXor (p.1 n) p.2) ⁻¹' H := by ext p; simp [h]
    rw [heq]
    have hr : Continuous (fun p : Rows × Cantor => p.1 n) :=
      (continuous_apply n : Continuous (fun r : Rows => r n)).comp continuous_fst
    have hm : Measurable (fun p : Rows × Cantor => rawXor (p.1 n) p.2) :=
      (rawXor_cont.comp (hr.prodMk continuous_snd)).measurable
    exact hH.preimage hm
  · have heq : {p : Rows × Cantor | N ≤ n ∧ rawXor (p.1 n) p.2 ∈ H} = ∅ := by
      ext p; simp [h]
    rw [heq]
    exact MeasurableSet.empty

theorem rowHit_invariant {H : Set Cantor}
    (hH : ∀ x y : Cantor, TauCeti.eZero x y → (x ∈ H ↔ y ∈ H))
    {x x' : Rows} (hx : rowRelation x x') (y : Cantor) :
    (x,y) ∈ rowHit H ↔ (x',y) ∈ rowHit H := by
  have hs (n : ℕ) : rawXor (x n) y ∈ H ↔ rawXor (x' n) y ∈ H := by
    apply hH
    apply TauCeti.eZero_iff.mpr
    filter_upwards [TauCeti.eZero_iff.mp (hx n)] with i hi
    simp [rawXor,hi]
  constructor <;> intro h N <;> obtain ⟨i,hi,hb⟩ := h N
  · exact ⟨i,hi,(hs i).mp hb⟩
  · exact ⟨i,hi,(hs i).mpr hb⟩

theorem rowMiss_conull_sections {H : Set Cantor} (hH : MeasurableSet H) (hz : fairHaar H = 0)
    (x : Rows) : ∀ᵐ y ∂fairHaar, (x,y) ∉ rowHit H := by
  have he (n : ℕ) : ∀ᵐ y ∂fairHaar, rawXor (x n) y ∉ H := by
    apply ae_iff.mpr
    rw [show {a | ¬ rawXor (x n) a ∉ H} = rawXor (x n) ⁻¹' H from by ext a; simp]
    exact (fairHaar_preimage_xor (x n) hH).trans hz
  filter_upwards [ae_all_iff.mpr he] with y hy hm
  obtain ⟨n,_,hn⟩ := hm 0
  exact hy n hn

abbrev RowHead (n : ℕ) := {j : ℕ // j < n} → Cantor
abbrev RowTail (n : ℕ) := {j : ℕ // ¬ j < n} → Cantor

def rowSplit (n : ℕ) : Rows ≃ₜ RowHead n × RowTail n :=
  Homeomorph.piEquivPiSubtypeProd (fun j : ℕ => j < n) (fun _ => Cantor)

theorem rowSplit_inverse_head (n : ℕ) (a : RowHead n) (b : RowTail n) (j : ℕ) (h : j < n) :
    (rowSplit n).symm (a,b) j = a ⟨j,h⟩ := by
  simp [rowSplit,Homeomorph.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,h]

theorem rowSplit_inverse_tail (n : ℕ) (a : RowHead n) (b : RowTail n) (j : ℕ) (h : ¬ j < n) :
    (rowSplit n).symm (a,b) j = b ⟨j,h⟩ := by
  simp [rowSplit,Homeomorph.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd,h]

theorem rowHit_residual_tail {H : Set Cantor} (hH : H ∈ residual Cantor)
    (n : ℕ) (a : RowHead n) (c : Cantor) :
    ∀ᶠ b in residual (RowTail n), ((rowSplit n).symm (a,b),c) ∈ rowHit H := by
  have hEvery (j : {j : ℕ // ¬ j < n}) :
      ∀ᶠ b in residual (RowTail n), rawXor c (b j) ∈ H := by
    obtain ⟨e,he⟩ := rawXor_homeomorph c
    have hr : rawXor c ⁻¹' H ∈ residual Cantor := by
      rw [← he]
      exact residual_preserved e hH
    exact (tendsto_residual_of_isOpenMap
      (continuous_apply j : Continuous (Function.eval j : RowTail n → Cantor))
      (isOpenMap_eval (X := fun _ : {j : ℕ // ¬ j < n} => Cantor) j)) hr
  filter_upwards [eventually_countable_forall.mpr hEvery] with b hb N
  let k := max n N
  have hk : ¬ k < n := Nat.not_lt_of_le (le_max_left _ _)
  refine ⟨k,le_max_right _ _,?_⟩
  change rawXor ((rowSplit n).symm (a,b) k) c ∈ H
  rw [rowSplit_inverse_tail n a b k hk,rawXor_comm]
  exact hb ⟨k,hk⟩

theorem rowHit_residual_fixed_label {H : Set Cantor} (hH : H ∈ residual Cantor) (c : Cantor) :
    ∀ᶠ x in residual Rows, (x,c) ∈ rowHit H := by
  have hEvery (j : ℕ) : ∀ᶠ x in residual Rows, rawXor c (x j) ∈ H := by
    obtain ⟨e,he⟩ := rawXor_homeomorph c
    have hr : rawXor c ⁻¹' H ∈ residual Cantor := by
      rw [← he]
      exact residual_preserved e hH
    exact (tendsto_residual_of_isOpenMap
      (continuous_apply j : Continuous (Function.eval j : Rows → Cantor))
      (isOpenMap_eval (X := fun _ : ℕ => Cantor) j)) hr
  filter_upwards [eventually_countable_forall.mpr hEvery] with x hx N
  refine ⟨N,le_rfl,?_⟩
  rw [rawXor_comm]
  exact hx N

theorem rowContinuity_has_residual_tail {C : Set Rows} (hC : C ∈ residual Rows) (n : ℕ) :
    ∀ᶠ x in residual Rows,
      ∀ᶠ b in residual (RowTail n), (rowSplit n).symm ((rowSplit n x).1,b) ∈ C := by
  have hh := TauCeti.eventually_eventually_left_of_mem_residual
    (residual_preserved (rowSplit n).symm hC)
  exact (tendsto_residual_of_isOpenMap (rowSplit n).continuous (rowSplit n).isOpenMap)
    (FreshExtract.residual_prod_left hh)

theorem rowMiss_no_invariant_borel_choice {H : Set Cantor} (hH : H ∈ residual Cantor)
    {f : Rows → ℕ → Cantor} (hf : Measurable f)
    (hInv : ∀ x y : Rows, rowRelation x y → range (f x) = range (f y))
    (hSel : ∀ x i,(x,f x i) ∉ rowHit H) : False := by
  obtain ⟨C,hCG,hC⟩ := finite_rows_capture_category hf hInv
  have hdum : ∀ᶠ x in residual Rows, f x 0 ≠ dummy := by
    filter_upwards [rowHit_residual_fixed_label hH dummy] with x hx he
    exact hSel x 0 (he.symm ▸ hx)
  have hg : ∀ᶠ x in residual Rows, ∃ n, (∀ U : Set Rows, IsOpen U →
        (U ∩ rowSlice n x).Nonempty → (U ∩ (C ∩ rowSlice n x)).Nonempty) ∧
        ∀ q ∈ C ∩ rowSlice n x, f q 0 = f x 0 := by
    filter_upwards [hC,hdum] with x hx hx'
    exact hx hx'
  have hd : Dense C := by
    refine dense_iff_inter_open.mpr ?_
    intro U hU hne
    obtain ⟨x,hx,hxU⟩ := (dense_of_mem_residual hg).exists_mem_open hU hne
    obtain ⟨n,hN,_⟩ := hx
    obtain ⟨q,hq⟩ := hN U hU ⟨x,hxU,fun _ => rfl⟩
    exact ⟨q,hq.1,hq.2.1⟩
  have ht := eventually_countable_forall.mpr fun n => rowContinuity_has_residual_tail
    (residual_of_dense_Gδ hCG hd) n
  obtain ⟨x,⟨hx,hxt⟩⟩ := (dense_of_mem_residual (hg.and ht)).nonempty
  obtain ⟨n,_,hn⟩ := hx
  let a := (rowSplit n x).1
  obtain ⟨b,hbC,hbH⟩ := (dense_of_mem_residual ((hxt n).and
      (rowHit_residual_tail hH n a (f x 0)))).nonempty
  let q := (rowSplit n).symm (a,b)
  have hqs : q ∈ rowSlice n x := by
    intro j
    change (rowSplit n).symm (a,b) j.val = x j.val
    rw [rowSplit_inverse_head n a b j.val j.isLt]
    rfl
  have hbH' : (q,f x 0) ∈ rowHit H := hbH
  rw [← hn q ⟨hbC,hqs⟩] at hbH'
  exact hSel q 0 hbH'

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.exists_eZero_invariant_comeager_null
#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.rowHit_invariant
#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.rowMiss_conull_sections
#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.rowMiss_no_invariant_borel_choice

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology
open JPCube (Cantor fairHaar)
open Chapter8.ClassHitTests (rawXor rawXor_homeomorph)
open FreshExtract (residual_preserved)

theorem rowRelation_eq_EThree (x y : Rows) : rowRelation x y ↔ CubeTrace.E3 x y := by
  constructor
  · intro h n
    exact TauCeti.eZero_iff_finite.mp (h n)
  · intro h n
    exact TauCeti.eZero_iff_finite.mpr (h n)

theorem rowHit_residual_sections {H : Set Cantor} (hH : H ∈ residual Cantor) (x : Rows) :
    ∀ᶠ y in residual Cantor, (x,y) ∈ rowHit H := by
  have hs (n : ℕ) : ∀ᶠ y in residual Cantor, rawXor (x n) y ∈ H := by
    obtain ⟨e,he⟩ := rawXor_homeomorph (x n)
    have hh := residual_preserved e hH
    change (e : Cantor→Cantor) ⁻¹' H ∈ residual Cantor at hh
    rwa [he] at hh
  filter_upwards [eventually_countable_forall.mpr hs] with y hy N
  exact ⟨N,le_rfl,hy N⟩

/-- The exact conull obstruction in the printed two-field theorem;
the same Borel invariant field's complement has comeager sections.
This declaration does not assert the separate no-choice result for
that complement. -/
theorem printed_row_conull_no_invariant_countable_choice :
    ∃ P : Set (Rows×Cantor), MeasurableSet P ∧
      (∀ x x' : Rows, CubeTrace.E3 x x' → Prod.mk x ⁻¹' P = Prod.mk x' ⁻¹' P) ∧
      (∀ x, ∀ᵐ y ∂fairHaar, (x,y) ∈ P) ∧
      (∀ x, ∀ᶠ y in residual Cantor, (x,y) ∈ Pᶜ) ∧
      ¬ ∃ f : Rows → ℕ → Cantor, Measurable f ∧
        (∀ x n,(x,f x n) ∈ P) ∧
        (∀ x x' : Rows, CubeTrace.E3 x x' → range (f x)=range (f x')) := by
  obtain ⟨H,hB,hR,h0,hInv⟩ := exists_eZero_invariant_comeager_null
  refine ⟨(rowHit H)ᶜ,(rowHit_borel hB).compl,?_,rowMiss_conull_sections hB h0,?_,?_⟩
  · intro x x' h
    ext y
    exact not_congr (rowHit_invariant hInv ((rowRelation_eq_EThree _ _).mpr h) y)
  · intro x
    simpa only [compl_compl] using rowHit_residual_sections hR x
  · rintro ⟨f,hf,hS,hI⟩
    exact rowMiss_no_invariant_borel_choice hR hf
      (fun x y h=>hI x y ((rowRelation_eq_EThree _ _).mp h)) hS

end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.printed_row_conull_no_invariant_countable_choice

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology
open FreshExtract (Baire residual_preserved)
open FreshHull (exists_captured_cell isCaptured)
open CubeTrace (actualCylinder isOpen_actualCylinder)
open JPCube (Cantor)

noncomputable section

def maskShift (a g : Baire) : Baire := fun n => g n ^^^ a n

theorem maskShift_involutive (a g : Baire) : maskShift a (maskShift a g) = g := by
  funext n
  simp [maskShift]

def maskShiftHomeo (a : Baire) : Baire ≃ₜ Baire where
  toEquiv := ⟨maskShift a,maskShift a,maskShift_involutive a,maskShift_involutive a⟩
  continuous_toFun := by
    refine continuous_pi fun n => ?_
    let F (m : ℕ) : ℕ := m ^^^ a n
    exact (continuous_of_discreteTopology : Continuous F).comp (continuous_apply n)
  continuous_invFun := by
    refine continuous_pi fun n => ?_
    let F (m : ℕ) : ℕ := m ^^^ a n
    exact (continuous_of_discreteTopology : Continuous F).comp (continuous_apply n)

theorem flipRows_shift (a g : Baire) (x : Rows) :
    flipRows (maskShift a g) x = flipRows g (flipRows a x) := by
  funext n
  exact (flipRow_xor (g n) (a n) (x n)).symm

theorem rowRelation_iff_flipRows (x y : Rows) :
    rowRelation x y ↔ ∃ g : Baire, flipRows g x = y := by
  constructor
  · intro h
    choose g hg using fun n => rowMask_of_eZero (h n)
    exact ⟨g,funext hg⟩
  · rintro ⟨g,rfl⟩
    exact flipRows_related g x


end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice


open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal BigOperators

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open JPCube (Cantor fairHaar)
open Chapter8.ClassHitTests

noncomputable section

/-- The actual independent product law of fair Haar rows. -/
def fairRows : Measure Rows := Measure.infinitePi fun _ : ℕ => fairHaar
def fairHead (n : ℕ) : Measure (RowHead n) := Measure.infinitePi fun _ => fairHaar
def fairTail (n : ℕ) : Measure (RowTail n) := Measure.infinitePi fun _ => fairHaar

instance : IsProbabilityMeasure fairRows := by unfold fairRows; infer_instance
instance (n : ℕ) : IsProbabilityMeasure (fairHead n) := by unfold fairHead; infer_instance
instance (n : ℕ) : IsProbabilityMeasure (fairTail n) := by unfold fairTail; infer_instance

theorem fairMerge (n : ℕ) :
    MeasurePreserving (rowSplit n).symm ((fairHead n).prod (fairTail n)) fairRows := by
  refine ⟨(rowSplit n).symm.continuous.measurable,?_⟩
  unfold fairRows
  refine Measure.eq_infinitePi (fun _ => fairHaar) ?_
  intro I V hV
  let p (j : ℕ) := j < n
  let A : Set (RowHead n) := ((I.subtype p : Finset {j : ℕ // j < n}) : Set _).pi
    (fun j=>V j.val)
  let B : Set (RowTail n) := ((I.subtype (fun j=>¬ p j) : Finset {j : ℕ // ¬ j < n}) : Set _).pi
    (fun j=>V j.val)
  have he : (rowSplit n).symm ⁻¹' (I : Set ℕ).pi V = A×ˢ B := by
    ext ⟨a,b⟩
    constructor
    · intro h
      refine ⟨?_ ,?_⟩
      · intro j hj
        have hj' : j.val∈I := Finset.mem_subtype.mp hj
        have hh := h j.val hj'
        rwa [rowSplit_inverse_head n a b j.val j.property] at hh
      · intro j hj
        have hj' : j.val∈I := Finset.mem_subtype.mp hj
        have hh := h j.val hj'
        rwa [rowSplit_inverse_tail n a b j.val j.property] at hh
    · rintro ⟨ha,hb⟩ j hj
      by_cases ht : j<n
      · rw [rowSplit_inverse_head n a b j ht]
        exact ha ⟨j,ht⟩ (Finset.mem_subtype.mpr hj)
      · rw [rowSplit_inverse_tail n a b j ht]
        exact hb ⟨j,ht⟩ (Finset.mem_subtype.mpr hj)
  rw [Measure.map_apply (rowSplit n).symm.continuous.measurable
    (MeasurableSet.pi I.countable_toSet (fun i _=>hV i)),he,Measure.prod_prod]
  have eA : fairHead n A = ∏ j ∈ I.subtype p, fairHaar (V j.val) :=
    Measure.infinitePi_pi _ (fun j _=>hV j.val)
  have eB : fairTail n B = ∏ j ∈ I.subtype (fun i=>¬ p i), fairHaar (V j.val) :=
    Measure.infinitePi_pi _ (fun j _=>hV j.val)
  rw [eA,eB]
  have eP : (∏ j ∈ I.subtype p, fairHaar (V j.val)) =
      ∏ j ∈ I with p j, fairHaar (V j) :=
    Finset.prod_subtype_eq_prod_filter (s:=I) (p:=p) (fun j=>fairHaar (V j))
  have eQ : (∏ j ∈ I.subtype (fun i=>¬p i), fairHaar (V j.val)) =
      ∏ j ∈ I with ¬p j, fairHaar (V j) :=
    Finset.prod_subtype_eq_prod_filter (s:=I) (p:=fun i=>¬p i) (fun j=>fairHaar (V j))
  rw [eP,eQ]
  exact Finset.prod_filter_mul_prod_filter_not I p (fun j=>fairHaar (V j))

theorem fairSplit (n : ℕ) : MeasurePreserving (rowSplit n) fairRows ((fairHead n).prod (fairTail n)) := by
  refine ⟨(rowSplit n).continuous.measurable,?_⟩
  rw [← (fairMerge n).map_eq,Measure.map_map (rowSplit n).continuous.measurable
    (rowSplit n).symm.continuous.measurable]
  have he : (rowSplit n : Rows→_) ∘ (rowSplit n).symm = id :=
    funext (rowSplit n).apply_symm_apply
  rw [he,Measure.map_id]

def xorRows (q x : Rows) : Rows := fun n=>rawXor (q n) (x n)

theorem xorRows_joint_cont : Continuous (fun p : Rows×Rows => xorRows p.1 p.2) := by
  apply continuous_pi
  intro i
  have h1 : Continuous (fun p : Rows×Rows => p.1 i) :=
    (continuous_apply i : Continuous (Function.eval i : Rows→Cantor)).comp continuous_fst
  have h2 : Continuous (fun p : Rows×Rows => p.2 i) :=
    (continuous_apply i : Continuous (Function.eval i : Rows→Cantor)).comp continuous_snd
  exact rawXor_cont.comp (h1.prodMk h2)

theorem fairRows_xor (q : Rows) : MeasurePreserving (xorRows q) fairRows fairRows := by
  refine ⟨(xorRows_joint_cont.comp (continuous_const.prodMk continuous_id)).measurable,?_⟩
  unfold fairRows
  rw [show xorRows q = fun x n=>rawXor (q n) (x n) from rfl,
    Measure.infinitePi_map_pi _ (fun i=>(rawXor_translate_cont (q i)).measurable)]
  congr 1
  funext i
  exact InvariantsUniversality.JPCube.fairHaar_translate (q i)

theorem flipRow_as_rawXor (g : ℕ) (x : Cantor) :
    flipRow g x = rawXor (fun i=>g.testBit i) x := by
  funext i
  simp only [flipRow,rawXor]
  by_cases h : g.testBit i = true
  · rw [ite_eq_left h]
    cases x i <;> simp [h]
  · rw [ite_eq_right h]
    have h' : g.testBit i = false := Bool.eq_false_of_not_eq_true h
    cases x i <;> simp [h']

theorem fairRows_flip (q : Baire) : MeasurePreserving (flipRows q) fairRows fairRows := by
  rw [show flipRows q = xorRows (fun n i=>(q n).testBit i) from
    funext fun x=>funext fun n=>flipRow_as_rawXor (q n) (x n)]
  exact fairRows_xor _

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.fairSplit
#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.fairRows_flip

/-
Copyright (c) 2024 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/


/-!
# Continuity of the preimage of a set under a measure-preserving continuous function

In this file we prove that the preimage of a null measurable set `s : Set Y`
under a measure-preserving continuous function `f : C(X, Y)` is continuous in `f`
in the sense that `μ ((f a ⁻¹' s) ∆ (g ⁻¹' s))` tends to zero as `f a` tends to `g`.

As a corollary, we show that
for a continuous family of continuous maps `f z : C(X, Y)`,
a null measurable set `s`, and a null measurable set `t` of finite measure,
the set of parameters `z` such that `f z ⁻¹' t` is a.e. equal to `s` is a closed set.
-/


open Filter Set
open scoped ENNReal symmDiff Topology

namespace MeasureTheory

variable {α X Y Z : Type*}
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [R1Space X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [R1Space Y]
  [TopologicalSpace Z]
  {μ : Measure X} {ν : Measure Y} [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ν]

/-- Let `X` and `Y` be R₁ topological spaces
with Borel σ-algebras and measures `μ` and `ν`, respectively.
Suppose that `μ` is inner regular for finite measure sets with respect to compact sets
and `ν` is a locally finite measure.
Let `f : α → C(X, Y)` be a family of continuous maps
that converges to a continuous map `g : C(X, Y)` in the compact-open topology along a filter `l`.
Suppose that `g` is a measure-preserving map
and `f a` is a measure-preserving map eventually along `l`.
Then for any finite measure measurable set `s`,
the preimages `f a ⁻¹' s` tend to the preimage `g ⁻¹' s` in measure.
More precisely, the measure of the symmetric difference of these two sets tends to zero. -/
theorem tendsto_measure_symmDiff_preimage_nhds_zero
    {l : Filter α} {f : α → C(X, Y)} {g : C(X, Y)} {s : Set Y} (hfg : Tendsto f l (𝓝 g))
    (hf : ∀ᶠ a in l, MeasurePreserving (f a) μ ν) (hg : MeasurePreserving g μ ν)
    (hs : NullMeasurableSet s ν) (hνs : ν s ≠ ∞) :
    Tendsto (fun a ↦ μ ((f a ⁻¹' s) ∆ (g ⁻¹' s))) l (𝓝 0) := by
  have : ν.InnerRegularCompactLTTop := by
    rw [← hg.map_eq]
    exact .map_of_continuous (map_continuous _)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- Without loss of generality, `s` is an open set.
  wlog hso : IsOpen s generalizing s ε
  · have H : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.coe_ne_top
    -- Indeed, we can choose an open set `U` such that `ν (U ∆ s) < ε / 3`,
    -- apply the lemma to `U`, then use the triangle inequality for `μ (_ ∆ _)`.
    rcases hs.exists_isOpen_symmDiff_lt hνs H.ne' with ⟨U, hUo, hU, hUs⟩
    have hmU : NullMeasurableSet U ν := hUo.measurableSet.nullMeasurableSet
    replace hUs := hUs.le
    filter_upwards [hf, this hmU hU.ne _ H hUo] with a hfa ha
    calc
      μ ((f a ⁻¹' s) ∆ (g ⁻¹' s))
        ≤ μ ((f a ⁻¹' s) ∆ (f a ⁻¹' U)) + μ ((f a ⁻¹' U) ∆ (g ⁻¹' U))
          + μ ((g ⁻¹' U) ∆ (g ⁻¹' s)) := by
        refine (measure_symmDiff_le _ (g ⁻¹' U) _).trans ?_
        gcongr
        apply measure_symmDiff_le
      _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        gcongr
        · rwa [← preimage_symmDiff, hfa.measure_preimage (hs.symmDiff hmU), symmDiff_comm]
        · rwa [← preimage_symmDiff, hg.measure_preimage (hmU.symmDiff hs)]
      _ = ε := by simp
  -- Take a compact closed subset `K ⊆ g ⁻¹' s` of almost full measure,
  -- `μ (g ⁻¹' s \ K) < ε / 2`.
  have hνs' : μ (g ⁻¹' s) ≠ ∞ := by rwa [hg.measure_preimage hs]
  obtain ⟨K, hKg, hKco, hKcl, hKμ⟩ :
      ∃ K, MapsTo g K s ∧ IsCompact K ∧ IsClosed K ∧ μ (g ⁻¹' s \ K) < ε / 2 :=
    (hg.measurable hso.measurableSet).exists_isCompact_isClosed_sdiff_lt hνs' <| by simp [hε.ne']
  have hKm : NullMeasurableSet K μ := hKcl.nullMeasurableSet
  -- Take `a` such that `f a` is measure preserving and maps `K` to `s`.
  -- This is possible, because `K` is a compact set and `s` is an open set.
  filter_upwards [hf, ContinuousMap.tendsto_nhds_compactOpen.mp hfg K hKco s hso hKg] with a hfa ha
  -- Then each of the sets `g ⁻¹' s ∆ K = g ⁻¹' s \ K` and `f a ⁻¹' s ∆ K = f a ⁻¹' s \ K`
  -- have measure at most `ε / 2`, thus `f a ⁻¹' s ∆ g ⁻¹' s` has measure at most `ε`.
  rw [← ENNReal.add_halves ε]
  refine (measure_symmDiff_le _ K _).trans ?_
  rw [symmDiff_of_ge ha.subset_preimage, symmDiff_of_le hKg.subset_preimage]
  gcongr
  have hK' : μ K ≠ ∞ := ne_top_of_le_ne_top hνs' <| measure_mono hKg.subset_preimage
  rw [measure_sdiff_le_iff_le_add hKm ha.subset_preimage hK', hfa.measure_preimage hs,
    ← hg.measure_preimage hs, ← measure_sdiff_le_iff_le_add hKm hKg.subset_preimage hK']
  exact hKμ.le

/-- Let `f : Z → C(X, Y)` be a continuous (in the compact open topology) family
of continuous measure-preserving maps.
Let `t : Set Y` be a null measurable set of finite measure.
Then for any `s`, the set of parameters `z`
such that the preimage of `t` under `f_z` is a.e. equal to `s`
is a closed set.

In particular, if `X = Y` and `s = t`,
then we see that the a.e. stabilizer of a set is a closed set. -/
theorem isClosed_setOfPred_preimage_ae_eq {f : Z → C(X, Y)} (hf : Continuous f)
    (hfm : ∀ z, MeasurePreserving (f z) μ ν) (s : Set X)
    {t : Set Y} (htm : NullMeasurableSet t ν) (ht : ν t ≠ ∞) :
    IsClosed {z | f z ⁻¹' t =ᵐ[μ] s} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  replace hz : ∀ᶠ ε : ℝ≥0∞ in 𝓝 0, ε < μ ((f z ⁻¹' t) ∆ s) := by
    apply gt_mem_nhds
    rwa [pos_iff_ne_zero, ne_eq, measure_symmDiff_eq_zero_iff]
  filter_upwards [(tendsto_measure_symmDiff_preimage_nhds_zero (hf.tendsto z)
    (.of_forall hfm) (hfm z) htm ht).eventually hz] with w hw
  intro (hw' : f w ⁻¹' t =ᵐ[μ] s)
  rw [measure_congr (hw'.symmDiff .rfl), symmDiff_comm] at hw
  exact hw.false

@[deprecated (since := "2026-07-09")]
alias isClosed_setOf_preimage_ae_eq := isClosed_setOfPred_preimage_ae_eq

end MeasureTheory


open Set Filter Function MeasureTheory Topology TopologicalSpace
open scoped ENNReal Topology symmDiff

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice

noncomputable section

universe u
variable {X : Type u} [MeasurableSpace X]

def disagreement {Y : Type*} (μ : Measure X) (f g : X→Y) : ℝ≥0∞ :=
  μ {x | f x ≠ g x}

theorem disagreement_triangle {Y : Type*} (μ : Measure X) (f g h : X→Y) :
    disagreement μ f h ≤ disagreement μ f g + disagreement μ g h := by
  refine (measure_mono (show {x | f x ≠ h x} ⊆
    {x | f x ≠ g x} ∪ {x | g x ≠ h x} from ?_)).trans (measure_union_le _ _)
  intro x hx
  by_cases he : f x = g x
  · exact Or.inr fun eh=>hx (he.trans eh)
  · exact Or.inl he

theorem disagreement_symm {Y : Type*} (μ : Measure X) (f g : X→Y) :
    disagreement μ f g = disagreement μ g f := congrArg μ (Set.ext fun _=>ne_comm)

/-- Finite tables covering all measurable discrete readings up to any
given positive probability of a wrong value. The tables are independent
of the reading and do not assume countable range for the real labels. -/
theorem exists_countable_discrete_read_bank (μ : Measure X) [IsProbabilityMeasure μ]
    [MeasureTheory.IsSeparable μ] :
    ∃ A : Set (X→ℕ),A.Countable ∧ ∀ f : X→ℕ,Measurable f → ∀ ε : ℝ,0 < ε →
      ∃ a ∈ A, disagreement μ f a < ENNReal.ofReal ε := by
  classical
  obtain ⟨T,hTc,hTd⟩ := MeasureTheory.exists_countable_measureDense μ
  let : Countable T := hTc.to_subtype
  let step (n : ℕ) (t : Fin n→T) (x : X) : ℕ :=
    if h : ∃ i : ℕ,∃ hi : i<n,x∈(t ⟨i,hi⟩).val then Nat.find h else n
  let A := range (fun p : Σ n : ℕ,Fin n→T => step p.1 p.2)
  refine ⟨A,countable_range _,?_⟩
  intro f hf ε hε
  have hhalf : 0<ε/2 := half_pos hε
  let tail (n : ℕ) : Set X := {x | n≤f x}
  have hm (n : ℕ) : MeasurableSet (tail n) := measurableSet_le measurable_const hf
  have hn : Antitone tail := fun _ _ e _ hx=>e.trans hx
  have hNil : (⋂ n : ℕ,tail n) = ∅ := by
    ext x
    exact iff_false_intro (fun hx=>Nat.not_succ_le_self (f x) (mem_iInter.mp hx (f x+1)))
  have hTails : Tendsto (fun n : ℕ=>μ (tail n)) atTop (𝓝 0) := by
    simpa only [hNil,measure_empty,Function.comp_def] using tendsto_measure_iInter_atTop (fun n=>(hm n).nullMeasurableSet) hn
      ⟨0,measure_ne_top μ (tail 0)⟩
  obtain ⟨n,ht⟩ := eventually_atTop.mp (hTails.eventually_lt_const (ENNReal.ofReal_pos.mpr hhalf))
  let N := n+1
  let δ : ℝ := ε / (2 * (N+1 : ℕ))
  have hδ : 0<δ := by dsimp [δ]; positivity
  let S (i : Fin N) : Set X := {x | f x=i.val}
  have hSm (i : Fin N) : MeasurableSet (S i) := measurableSet_eq_fun hf measurable_const
  choose t htT hT_err using fun i : Fin N => hTd.approx (S i) (hSm i) (measure_ne_top μ _) δ hδ
  let u (i : Fin N) : T := ⟨t i,htT i⟩
  refine ⟨step N u,⟨⟨N,u⟩,rfl⟩,?_⟩
  have hsubset : {x | f x ≠ step N u x} ⊆ tail N ∪ ⋃ i : Fin N,S i ∆ t i := by
    intro x hx
    by_contra! hh
    have hN : f x<N := Nat.lt_of_not_ge (fun h=>hh (Or.inl h))
    have hno (i : Fin N) : x ∉ S i ∆ t i := fun h=>hh (Or.inr (mem_iUnion.mpr ⟨i,h⟩))
    have htest (i : Fin N) : (x ∈ t i) ↔ f x = i.val := by
      have hh := hno i
      change ¬((x ∈ S i ∧ x ∉ t i) ∨ (x ∈ t i ∧ x ∉ S i)) at hh
      change x∈t i ↔ x∈S i
      tauto
    have hex : ∃ i : ℕ,∃ hi : i<N,x∈(u ⟨i,hi⟩).val :=
      ⟨f x,hN,(htest ⟨f x,hN⟩).mpr rfl⟩
    obtain ⟨hbound,hFind⟩ := Nat.find_spec hex
    exact hx (by
      change f x = if h : ∃ i : ℕ,∃ hi : i<N,x∈(u ⟨i,hi⟩).val then Nat.find h else N
      rw [dite_eq_left hex]
      exact (htest ⟨Nat.find hex,hbound⟩).mp hFind)
  have hErr : μ (⋃ i : Fin N,S i ∆ t i) ≤ ENNReal.ofReal (ε/2) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun i=>(hT_err i).le).trans ?_)
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2 * (N+1 : ℕ))).mpr
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) hε.le]
  have hTail : μ (tail N) < ENNReal.ofReal (ε/2) := ht N (Nat.le_succ n)
  have hb : μ (tail N)+ENNReal.ofReal (ε/2) < ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/2) :=
    (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mpr hTail
  exact (measure_mono hsubset).trans_lt
    ((measure_union_le _ _).trans_lt
      ((add_le_add le_rfl hErr).trans_lt
        (hb.trans_le (by rw [← ENNReal.ofReal_add hhalf.le hhalf.le,add_halves]))))

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.exists_countable_discrete_read_bank

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal symmDiff BigOperators
open JPCube (Cantor)
noncomputable section

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [R1Space X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [R1Space Y]
  [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
  [μ.InnerRegularCompactLTTop] [IsFiniteMeasure ν]

theorem finite_reader_disagreement_tendsto_zero
    {T : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    {ι : Type*} {l : Filter ι} {u : ι→C(X,Y)} {b : C(X,Y)}
    (hu : Tendsto u l (𝓝 b)) (hm : ∀ᶠ i in l, MeasurePreserving (u i) μ ν)
    (hb : MeasurePreserving b μ ν) {f : Y→T} (hf : Measurable f) :
    Tendsto (fun i=>disagreement μ (f ∘ u i) (f ∘ b)) l (𝓝 0) := by
  classical
  let V (t : T) : Set Y := f ⁻¹' {t}
  let E (i : ι) (t : T) : Set X := (u i ⁻¹' V t) ∆ (b ⁻¹' V t)
  have hE (i : ι) :
      {x | (f ∘ u i) x ≠ (f ∘ b) x} ⊆ ⋃ t,E i t := by
    intro x hx
    let t := f (u i x)
    refine mem_iUnion.mpr ⟨t,Or.inl ⟨rfl,?_⟩⟩
    exact fun hi=>hx hi.symm
  have hEV (i : ι) : disagreement μ (f ∘ u i) (f ∘ b) ≤ ∑ t,μ (E i t) :=
    (measure_mono (hE i)).trans (by simpa only [tsum_fintype] using measure_iUnion_le (E i))
  have ht (t : T) : Tendsto (fun i=>μ (E i t)) l (𝓝 0) :=
    tendsto_measure_symmDiff_preimage_nhds_zero hu hm hb ((hf (measurableSet_singleton t)).nullMeasurableSet)
      (measure_ne_top ν (V t))
  have hs : Tendsto (fun i=>∑ t,μ (E i t)) l (𝓝 0) := by
    simpa using (tendsto_finsetSum (Finset.univ : Finset T) (fun t _=>ht t))
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε=>?_ 
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hs ε hε] with i hi
  exact (hEV i).trans hi

def capPrefix (n : ℕ) (x : Cantor) : Fin n→Bool := fun j=>x j.val

theorem capPrefix_measurable (n : ℕ) : Measurable (capPrefix n) :=
  measurable_pi_iff.mpr fun i=>measurable_pi_apply i.val

omit [TopologicalSpace X] [R1Space X] [BorelSpace X] in
theorem disagreement_is_iSup_prefix (μ : Measure X) (g h : X→Cantor) :
    disagreement μ g h = ⨆ n : ℕ,disagreement μ (capPrefix n ∘ g) (capPrefix n ∘ h) := by
  let D (n : ℕ) : Set X := {x | capPrefix n (g x) ≠ capPrefix n (h x)}
  have hm : Monotone D := by
    intro n m le x hx hn
    apply hx
    funext i
    exact congrFun hn ⟨i.val,i.isLt.trans_le le⟩
  have he : {x | g x ≠ h x} = ⋃ n,D n := by
    ext x
    constructor
    · intro hx
      by_contra hn
      apply hx
      funext j
      have eq : capPrefix (j+1) (g x) = capPrefix (j+1) (h x) := by
        by_contra hf
        exact hn (mem_iUnion.mpr ⟨j+1,hf⟩)
      exact congrFun eq ⟨j,Nat.lt_succ_self _⟩
    · intro hx heq
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact hn (congrArg (capPrefix n) heq)
  change μ {x | g x ≠ h x} = ⨆ n,μ (D n)
  rw [he,hm.measure_iUnion]

/-- Separate fixed-marginal Borel readout is legitimate here, despite
the reader not being continuous: every finite output prefix is
controlled in measure, then the finite disagreement tests increase
to the literal nonequality event. -/
theorem disagreement_bound_at_compactOpen_limit
    {ι : Type*} {l : Filter ι} [NeBot l] {u : ι→C(X,Y)} {b : C(X,Y)}
    (hu : Tendsto u l (𝓝 b)) (hm : ∀ᶠ i in l, MeasurePreserving (u i) μ ν)
    (hb : MeasurePreserving b μ ν) {f : Y→Cantor} (hf : Measurable f)
    {g : X→Cantor} {c : ℝ≥0∞}
    (hC : ∀ᶠ i in l, disagreement μ (f ∘ u i) g ≤ c) :
    disagreement μ (f ∘ b) g ≤ c := by
  rw [disagreement_is_iSup_prefix]
  apply iSup_le
  intro n
  let fe : Y→Fin n→Bool := capPrefix n ∘ f
  let ge : X→Fin n→Bool := capPrefix n ∘ g
  let Δ (i : ι) := disagreement μ (fe ∘ u i) (fe ∘ b)
  have hΔ : Tendsto Δ l (𝓝 0) :=
    finite_reader_disagreement_tendsto_zero hu hm hb ((capPrefix_measurable n).comp hf)
  have he (i : ι) : disagreement μ (fe ∘ u i) ge ≤ disagreement μ (f ∘ u i) g :=
    measure_mono (fun x hx hEq=>hx (congrArg (capPrefix n) hEq))
  have hv : Tendsto (fun i=>c+Δ i) l (𝓝 c) := by
    simpa only [add_zero] using tendsto_const_nhds.add hΔ
  have hLe : ∀ᶠ i in l,disagreement μ (fe ∘ b) ge ≤ c+Δ i := by
    filter_upwards [hC] with i hi
    calc
      disagreement μ (fe ∘ b) ge ≤
          disagreement μ (fe ∘ b) (fe ∘ u i) + disagreement μ (fe ∘ u i) ge :=
        disagreement_triangle μ (fe ∘ b) (fe ∘ u i) ge
      _ = disagreement μ (fe ∘ u i) ge + Δ i := by
        exact (congrArg (fun t=>t+disagreement μ (fe ∘ u i) ge)
          (disagreement_symm μ (fe ∘ b) (fe ∘ u i))).trans (add_comm _ _)
      _ ≤ c+Δ i := add_le_add ((he i).trans hi) le_rfl
  exact ge_of_tendsto hv hLe

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.disagreement_bound_at_compactOpen_limit


open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology Uniformity

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open JPCube (Cantor)
open Chapter8.ClassHitTests (rawXor)
open FreshExtract (Baire)

noncomputable section

theorem compactOpen_rows_of_eventual_uniform_bits {X ι : Type*} [TopologicalSpace X] {l : Filter ι}
    {u : ι→C(X,Rows)} {b : C(X,Rows)}
    (hu : ∀ j i : ℕ,∀ᶠ t in l,∀ x : X,u t x j i=b x j i) :
    Tendsto u l (𝓝 b) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K _
  apply TendstoUniformly.tendstoUniformlyOn
  apply tendstoUniformly_iff_tendsto.mpr
  rw [Pi.uniformity]
  apply tendsto_iInf.mpr
  intro j
  rw [tendsto_comap_iff,Pi.uniformity]
  apply tendsto_iInf.mpr
  intro i
  rw [tendsto_comap_iff]
  intro U hU
  have h := (tendsto_fst : Tendsto (Prod.fst : ι×X→ι) (l×ˢ(⊤ : Filter X)) l).eventually (hu j i)
  exact mem_map.mpr (h.mono fun p hp=>by
    change (b p.2 j i,u p.1 p.2 j i) ∈ U
    rw [hp p.2]
    exact refl_mem_uniformity hU)

def untruncatedRows (n : ℕ) (z : Rows) : Rows :=
  fun j i=>if n≤j then z j i else false

def truncatedRows (n m : ℕ) (z : Rows) : Rows :=
  fun j i=>if n≤j ∧ i<m then z j i else false

def drawPrefixCode (n m : ℕ) (z : Rows) : Baire :=
  fun j=>if n≤j then rowMask (fun _=>false) (z j) m else 0

theorem drawPrefixCode_bits (n m : ℕ) (z : Rows) (j i : ℕ) :
    (drawPrefixCode n m z j).testBit i = truncatedRows n m z j i := by
  by_cases h : n≤j <;> by_cases hi : i<m <;> simp [drawPrefixCode,truncatedRows,rowMask_bit,h,hi]

theorem truncatedRows_continuous (n m : ℕ) : Continuous (truncatedRows n m) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  by_cases h : n≤j ∧ i<m
  · simpa [truncatedRows,h,Function.comp_def] using
      ((continuous_apply i : Continuous (Function.eval i : Cantor→Bool)).comp
        (continuous_apply j : Continuous (Function.eval j : Rows→Cantor)))
  · simpa [truncatedRows,h,Function.comp_def] using (continuous_const : Continuous (fun _ : Rows=>false))

theorem untruncatedRows_continuous (n : ℕ) : Continuous (untruncatedRows n) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  by_cases h : n≤j
  · simpa [untruncatedRows,h,Function.comp_def] using
      ((continuous_apply i : Continuous (Function.eval i : Cantor→Bool)).comp
        (continuous_apply j : Continuous (Function.eval j : Rows→Cantor)))
  · simpa [untruncatedRows,h,Function.comp_def] using (continuous_const : Continuous (fun _ : Rows=>false))

noncomputable def samplePartial (n m : ℕ) : C(Rows×Rows,Rows) where
  toFun p := xorRows (truncatedRows n m p.1) p.2
  continuous_toFun := xorRows_joint_cont.comp
    (((truncatedRows_continuous n m).comp continuous_fst).prodMk continuous_snd)

noncomputable def sampleFull (n : ℕ) : C(Rows×Rows,Rows) where
  toFun p := xorRows (untruncatedRows n p.1) p.2
  continuous_toFun := xorRows_joint_cont.comp
    (((untruncatedRows_continuous n).comp continuous_fst).prodMk continuous_snd)

theorem samplePartial_as_flip (n m : ℕ) (z x : Rows) :
    samplePartial n m (z,x)=flipRows (drawPrefixCode n m z) x := by
  funext j i
  change rawXor (truncatedRows n m z j) (x j) i = flipRow (drawPrefixCode n m z j) (x j) i
  rw [flipRow_as_rawXor]
  simp only [rawXor,drawPrefixCode_bits]

theorem samplePartial_tendsto_full (n : ℕ) :
    Tendsto (samplePartial n) atTop (𝓝 (sampleFull n)) := by
  apply compactOpen_rows_of_eventual_uniform_bits
  intro j i
  filter_upwards [eventually_ge_atTop (i+1)] with m hm p
  have hi : i<m := Nat.lt_of_succ_le hm
  change rawXor (truncatedRows n m p.1 j) (p.2 j) i =
    rawXor (untruncatedRows n p.1 j) (p.2 j) i
  simp [rawXor,truncatedRows,untruncatedRows,hi]

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.samplePartial_as_flip
#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.samplePartial_tendsto_full

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal
open JPCube (Cantor)
open FreshExtract (Baire prefix_sub_open)
open CubeTrace (actualCylinder)

noncomputable section

def flipOperator (a : Baire) : C(Rows,Rows) where
  toFun := flipRows a
  continuous_toFun := flipRows_continuous.comp (continuous_id.prodMk continuous_const)

theorem flipOperator_continuous : Continuous flipOperator :=
  ContinuousMap.continuous_of_continuous_uncurry _ (flipRows_continuous.comp continuous_swap)

def rowLabelDistance (f : Rows→Cantor) (a b : Baire) : ℝ≥0∞ :=
  disagreement fairRows (f ∘ flipRows a) (f ∘ flipRows b)

theorem rowLabelDistance_triangle (f : Rows→Cantor) (a b c : Baire) :
    rowLabelDistance f a c ≤ rowLabelDistance f a b + rowLabelDistance f b c :=
  disagreement_triangle _ _ _ _

theorem rowLabelDistance_shift {f : Rows→Cantor} (hf : Measurable f) (a b c : Baire) :
    rowLabelDistance f (maskShift c a) (maskShift c b) = rowLabelDistance f a b := by
  let V : Set Rows := {x | f (flipRows a x) ≠ f (flipRows b x)}
  have hV : MeasurableSet V :=
    (measurableSet_eq_fun (hf.comp (fairRows_flip a).measurable)
      (hf.comp (fairRows_flip b).measurable)).compl
  have he : {x | f (flipRows (maskShift c a) x) ≠ f (flipRows (maskShift c b) x)} =
     flipRows c ⁻¹' V := by
    ext x
    simp [V,flipRows_shift]
  change fairRows {x | f (flipRows (maskShift c a) x) ≠ f (flipRows (maskShift c b) x)}=fairRows V
  rw [he]
  exact (fairRows_flip c).measure_preimage hV.nullMeasurableSet

theorem rowLabelDistance_ball_closed {f : Rows→Cantor} (hf : Measurable f)
    (a : Baire) (r : ℝ≥0∞) : IsClosed {g | rowLabelDistance f g a≤r} := by
  refine IsSeqClosed.isClosed ?_
  intro u z hu hz
  have ht : Tendsto (fun n=>flipOperator (u n)) atTop (𝓝 (flipOperator z)) :=
    (flipOperator_continuous.tendsto z).comp hz
  have hm : ∀ᶠ n in atTop,MeasurePreserving (flipOperator (u n)) fairRows fairRows :=
    Eventually.of_forall fun n=>fairRows_flip (u n)
  exact disagreement_bound_at_compactOpen_limit ht hm (fairRows_flip z) hf
    (Eventually.of_forall hu)

theorem existsOrbitIndex {f : Rows→ℕ→Cantor}
    (hInv : ∀ x y : Rows,rowRelation x y → range (f x)=range (f y))
    (g : Baire) (x : Rows) : ∃ n,f x n=f (flipRows g x) 0 := by
  change f (flipRows g x) 0 ∈ range (f x)
  rw [hInv x _ (flipRows_related g x)]
  exact mem_range_self 0

def firstOrbitIndex {f : Rows→ℕ→Cantor}
    (hInv : ∀ x y : Rows,rowRelation x y → range (f x)=range (f y))
    (g : Baire) (x : Rows) : ℕ := by
  classical
  exact Nat.find (existsOrbitIndex hInv g x)

theorem firstOrbitIndex_eq {f : Rows→ℕ→Cantor}
    (hInv : ∀ x y : Rows,rowRelation x y→ range (f x)=range (f y))
    (g : Baire) (x : Rows) : f x (firstOrbitIndex hInv g x)=f (flipRows g x) 0 := by
  classical
  exact (Nat.find_spec (existsOrbitIndex hInv g x))

theorem firstOrbitIndex_measurable {f : Rows→ℕ→Cantor}
    (hf : Measurable f) (hInv : ∀ x y : Rows,rowRelation x y→ range (f x)=range (f y))
    (g : Baire) : Measurable (firstOrbitIndex hInv g) := by
  classical
  refine measurable_find (existsOrbitIndex hInv g) fun n=>?_
  have h0 : Measurable (fun x=>f (flipRows g x) 0) :=
    ((measurable_pi_apply 0).comp hf).comp (fairRows_flip g).measurable
  exact measurableSet_eq_fun ((measurable_pi_apply n).comp hf) h0

theorem firstOrbitIndex_same_iff {f : Rows→ℕ→Cantor}
    (hInv : ∀ x y : Rows,rowRelation x y→ range (f x)=range (f y))
    (g b : Baire) (x : Rows) :
    firstOrbitIndex hInv g x = firstOrbitIndex hInv b x ↔ f (flipRows g x) 0=f (flipRows b x) 0 := by
  constructor
  · intro h
    have xg := firstOrbitIndex_eq hInv g x
    have xb := firstOrbitIndex_eq hInv b x
    rwa [h,xb,eq_comm] at xg
  · intro h
    classical
    apply le_antisymm
    · exact Nat.find_min' (existsOrbitIndex hInv g x)
        ((firstOrbitIndex_eq hInv b x).trans h.symm)
    · exact Nat.find_min' (existsOrbitIndex hInv b x)
        ((firstOrbitIndex_eq hInv g x).trans h)

theorem firstOrbitIndex_distance {f : Rows→ℕ→Cantor}
    (hInv : ∀ x y : Rows,rowRelation x y→ range (f x)=range (f y))
    (g b : Baire) :
    rowLabelDistance (fun x=> f x 0) g b =
      disagreement fairRows (firstOrbitIndex hInv g) (firstOrbitIndex hInv b) := by
  exact congrArg fairRows (Set.ext fun x=>not_congr (firstOrbitIndex_same_iff hInv g b x).symm)

theorem zero_mask_identity (x : Rows) : flipRows (fun _=>0) x=x := funext fun n=>flipRow_zero (x n)

theorem rowLabel_small_on_finite_stabilizer {f : Rows→ℕ→Cantor}
    (hf : Measurable f) (hInv : ∀ x y : Rows,rowRelation x y→ range (f x)=range (f y)) :
    ∃ n : ℕ,∀ g : Baire,(∀ i : Fin n,g i.val=0) →
      rowLabelDistance (fun x=>f x 0) g (fun _=>0) ≤ 1/4 := by
  classical
  let : MeasureTheory.IsSeparable fairRows := MeasureTheory.isSeparable_of_sigmaFinite _
  obtain ⟨A,hAc,hA⟩ := exists_countable_discrete_read_bank fairRows
  let : Countable A := hAc.to_subtype
  let b : ℝ≥0∞ := ENNReal.ofReal (1/16:ℝ)
  let r : ℝ≥0∞ := b+b
  let ind (g : Baire) := firstOrbitIndex hInv g
  let Near (g : Baire) (a : A) := disagreement fairRows (ind g) a.val < b
  let center (a : A) : Baire := if h : ∃ g,Near g a then h.choose else fun _=>0
  let C (a : A) : Set Baire := {g | rowLabelDistance (fun x=>f x 0) g (center a) ≤ r}
  have mF : Measurable (fun x=>f x 0) := (measurable_pi_apply 0).comp hf
  have hC (a : A) : IsClosed (C a) := rowLabelDistance_ball_closed mF (center a) r
  have hAll : (⋃ a,C a)=univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨u,hu,hgu⟩ := hA (ind g) (firstOrbitIndex_measurable hf hInv g)
      (1/16:ℝ) (by norm_num)
    let a : A := ⟨u,hu⟩
    have hN : ∃ g',Near g' a := ⟨g,hgu⟩
    refine mem_iUnion.mpr ⟨a,?_⟩
    have hca : Near (center a) a := by unfold center; rw [dite_eq_left hN]; exact hN.choose_spec
    change rowLabelDistance (fun x=>f x 0) g (center a) ≤ r
    rw [firstOrbitIndex_distance]
    refine (disagreement_triangle _ _ a.val _).trans (add_le_add hgu.le ?_)
    rw [disagreement_symm]
    exact hca.le
  have he : ∃ a : A,(interior (C a)).Nonempty := by
    by_contra! hno
    have hm (a : A) : IsMeagre (C a) := by
      apply IsNowhereDense.isMeagre
      change interior (closure (C a))=∅
      rw [(hC a).closure_eq]
      exact hno a
    have hU := isMeagre_iUnion hm
    rw [hAll] at hU
    exact (not_isMeagre_of_isOpen isOpen_univ univ_nonempty) hU
  obtain ⟨a,z,hz⟩ := he
  obtain ⟨n,hn⟩ := prefix_sub_open isOpen_interior hz
  have hzC := interior_subset hz
  refine ⟨n,fun g hg=>?_⟩
  have hMem : maskShift z g ∈ interior (C a) := by
    apply hn
    intro i
    change g i.val ^^^ z i.val=z i.val
    simp [hg i]
  have hmC := interior_subset hMem
  have hZero : maskShift z (fun _=>0)=z := funext fun i=>Nat.zero_xor (z i)
  have h := rowLabelDistance_triangle (fun x=>f x 0) (maskShift z g) (center a) z
  have hsymm : rowLabelDistance (fun x=>f x 0) (center a) z =
      rowLabelDistance (fun x=>f x 0) z (center a) := disagreement_symm _ _ _
  have heq : rowLabelDistance (fun x=>f x 0) (maskShift z g) z =
      rowLabelDistance (fun x=>f x 0) g (fun _=>0) := by
    calc
      _ = rowLabelDistance (fun x=>f x 0) (maskShift z g) (maskShift z (fun _=>0)) :=
        congrArg (rowLabelDistance (fun x=>f x 0) (maskShift z g)) hZero.symm
      _ = _ := rowLabelDistance_shift mF g (fun _=>0) z
  rw [heq,hsymm] at h
  have hr : r+r ≤ (1/4:ℝ≥0∞) := by
    have hB : ENNReal.ofReal (1/16:ℝ) + ENNReal.ofReal (1/16:ℝ) =
        ENNReal.ofReal (1/8:ℝ) := by
      rw [←ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hR : r = ENNReal.ofReal (1/8:ℝ) := hB
    have hQ : ENNReal.ofReal (1/4:ℝ) = (1/4:ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (show (0:ℝ)<4 by norm_num),ENNReal.ofReal_one]
      norm_num
    rw [hR,←hQ,←ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact h.trans ((add_le_add hmC hzC).trans hr)

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.rowLabel_small_on_finite_stabilizer

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal
open JPCube (Cantor fairHaar)
open Chapter8.ClassHitTests
open FreshExtract (Baire)

noncomputable section

theorem preserve_rows_by_fibre {F : Rows×Rows→Rows}
    (mF : Measurable F) (hF : ∀ z,MeasurePreserving (fun x=>F (z,x)) fairRows fairRows) :
    MeasurePreserving F (fairRows.prod fairRows) fairRows := by
  refine ⟨mF,?_⟩
  ext U hU
  rw [Measure.map_apply mF hU,Measure.prod_apply (mF hU)]
  have he (z : Rows) : fairRows (Prod.mk z ⁻¹' (F ⁻¹' U)) = fairRows U :=
    (hF z).measure_preimage hU.nullMeasurableSet
  simp only [he,lintegral_const,measure_univ,mul_one]

theorem samplePartial_preserves (n m : ℕ) :
    MeasurePreserving (samplePartial n m) (fairRows.prod fairRows) fairRows :=
  preserve_rows_by_fibre (samplePartial n m).continuous.measurable
    (fun z=>fairRows_xor (truncatedRows n m z))

theorem sampleFull_preserves (n : ℕ) :
    MeasurePreserving (sampleFull n) (fairRows.prod fairRows) fairRows :=
  preserve_rows_by_fibre (sampleFull n).continuous.measurable
    (fun z=>fairRows_xor (untruncatedRows n z))

def spliceNewTail (n : ℕ) (z x : Rows) : Rows :=
  (rowSplit n).symm ((rowSplit n x).1,(rowSplit n z).2)

theorem spliceNewTail_cont (n : ℕ) : Continuous (fun p : Rows×Rows=>spliceNewTail n p.1 p.2) := by
  apply (rowSplit n).symm.continuous.comp
  exact (continuous_fst.comp ((rowSplit n).continuous.comp continuous_snd)).prodMk
    (continuous_snd.comp ((rowSplit n).continuous.comp continuous_fst))

theorem sampleFull_is_splice (n : ℕ) (z x : Rows) :
    sampleFull n (z,x)=spliceNewTail n (xorRows z x) x := by
  funext j
  change rawXor (untruncatedRows n z j) (x j) =
    (rowSplit n).symm ((rowSplit n x).1,(rowSplit n (xorRows z x)).2) j
  by_cases h : j<n
  · rw [rowSplit_inverse_head n _ _ j h]
    have he : untruncatedRows n z j = fun _=>false := by
      funext i
      exact ite_eq_right (Nat.not_le_of_gt h)
    rw [he]
    rfl
  · rw [rowSplit_inverse_tail n _ _ j h]
    have he : untruncatedRows n z j=z j := funext fun _=>ite_eq_left (Nat.le_of_not_gt h)
    rw [he]
    rfl

theorem xor_sample_twist_preserves :
    MeasurePreserving (fun p : Rows×Rows=>(xorRows p.1 p.2,p.2))
      (fairRows.prod fairRows) (fairRows.prod fairRows) := by
  have hMeas : Measurable (fun p : Rows×Rows=>xorRows p.2 p.1) :=
    (xorRows_joint_cont.comp continuous_swap).measurable
  have hF (a : Rows) : MeasurePreserving (fun z=>xorRows z a) fairRows fairRows := by
    have he : (fun z=>xorRows z a)=xorRows a :=
      funext fun z=>funext fun j=>rawXor_comm (z j) (a j)
    rw [he]
    exact fairRows_xor a
  have hz := (MeasurePreserving.id fairRows).skew_product hMeas
    (ae_of_all _ fun a=>(hF a).map_eq)
  exact Measure.measurePreserving_swap.comp (hz.comp Measure.measurePreserving_swap)

theorem otherwise_tail_hit_ae_null {H : Set Cantor} (mH : MeasurableSet H) (hH : fairHaar H=0)
    (n : ℕ) (a : RowHead n) (c : Cantor) :
    ∀ᵐ t ∂fairTail n, ((rowSplit n).symm (a,t),c) ∉ rowHit H := by
  have hNull : ∀ᵐ x ∂fairHaar, rawXor x c ∉ H := by
    apply ae_iff.mpr
    have he : {x | ¬rawXor x c ∉ H} = rawXor c ⁻¹' H := by
      ext x
      simp [rawXor_comm x c]
    rw [he]
    exact (fairHaar_preimage_xor c mH).trans hH
  have ht (j : {j : ℕ // ¬ j < n}) :
      ∀ᵐ t ∂fairTail n,rawXor (t j) c ∉ H :=
    (measurePreserving_eval_infinitePi (fun _ : {j : ℕ // ¬ j < n}=>fairHaar) j).quasiMeasurePreserving.ae hNull
  filter_upwards [ae_all_iff.mpr ht] with t ht'
  intro h
  obtain ⟨j,hj,hY⟩ := h n
  have hj' := Nat.not_lt_of_le hj
  apply ht' ⟨j,hj'⟩
  change rawXor ((rowSplit n).symm (a,t) j) c ∈ H at hY
  rwa [rowSplit_inverse_tail n a t j hj'] at hY

theorem rowHit_independent_splice_ae_null {H : Set Cantor} (mH : MeasurableSet H) (hH : fairHaar H=0)
    {f : Rows→Cantor} (hf : Measurable f) (n : ℕ) :
    ∀ᵐ p ∂fairRows.prod fairRows, (p.2,f (spliceNewTail n p.1 p.2))∉rowHit H := by
  have mHit := rowHit_borel mH
  have mp : Measurable (fun p : Rows×Rows=>(p.2,f (spliceNewTail n p.1 p.2))) :=
    measurable_snd.prodMk (hf.comp (spliceNewTail_cont n).measurable)
  apply (Measure.ae_prod_iff_ae_ae (mHit.compl.preimage mp)).mpr
  refine ae_of_all _ fun z=>?_ 
  have me : Measurable (fun x : Rows=>(x,f (spliceNewTail n z x))) :=
    measurable_id.prodMk (hf.comp ((spliceNewTail_cont n).comp
      (continuous_const.prodMk continuous_id)).measurable)
  rw [←(fairMerge n).map_eq]
  apply (ae_map_iff (fairMerge n).measurable.aemeasurable (mHit.compl.preimage me)).mpr
  apply (Measure.ae_prod_iff_ae_ae ((mHit.compl.preimage me).preimage
    (fairMerge n).measurable)).mpr
  apply ae_of_all
  intro a
  let c := f ((rowSplit n).symm (a,(rowSplit n z).2))
  filter_upwards [otherwise_tail_hit_ae_null mH hH n a c] with t ht
  change ((rowSplit n).symm (a,t),f (spliceNewTail n z ((rowSplit n).symm (a,t))))∉rowHit H
  unfold spliceNewTail
  rw [(rowSplit n).apply_symm_apply]
  exact ht

theorem sampleFull_avoids_actual_rowHit {H : Set Cantor} (mH : MeasurableSet H) (hH : fairHaar H=0)
    {f : Rows→Cantor} (hf : Measurable f) (n : ℕ) :
    ∀ᵐ p ∂fairRows.prod fairRows, (p.2,f (sampleFull n p))∉rowHit H := by
  filter_upwards [xor_sample_twist_preserves.quasiMeasurePreserving.ae
    (rowHit_independent_splice_ae_null mH hH hf n)] with p hp
  rw [sampleFull_is_splice n p.1 p.2]
  exact hp

theorem rowHit_no_invariant_borel_choice {H : Set Cantor} (mH : MeasurableSet H) (hH : fairHaar H=0)
    {f : Rows→ℕ→Cantor} (hf : Measurable f)
    (hInv : ∀ x y : Rows,rowRelation x y → range (f x) = range (f y))
    (hSel : ∀ x i,(x,f x i) ∈ rowHit H) : False := by
  obtain ⟨n,hn⟩ := rowLabel_small_on_finite_stabilizer hf hInv
  let F (x : Rows) := f x 0
  have mF : Measurable F := (measurable_pi_apply 0).comp hf
  let g (p : Rows×Rows) := F p.2
  have mg : Measurable g := mF.comp measurable_snd
  have hPrefix (m : ℕ) :
      disagreement (fairRows.prod fairRows) (F ∘ samplePartial n m) g ≤ 1/4 := by
    let V : Set (Rows×Rows) := {p | F (samplePartial n m p) ≠ g p}
    have mV : MeasurableSet V :=
      (measurableSet_eq_fun (mF.comp (samplePartial n m).continuous.measurable) mg).compl
    change (fairRows.prod fairRows) V ≤ 1/4
    rw [Measure.prod_apply mV]
    have hB (z : Rows) : fairRows (Prod.mk z ⁻¹' V) ≤ 1/4 := by
      let a := drawPrefixCode n m z
      have hHead (i : Fin n) : a i.val=0 := ite_eq_right (Nat.not_le_of_gt i.isLt)
      have hb := hn a hHead
      have he : Prod.mk z ⁻¹' V = {x | F (flipRows a x) ≠ F x} := by
        ext x
        change F (samplePartial n m (z,x)) ≠ F x ↔ F (flipRows a x) ≠ F x
        rw [samplePartial_as_flip]
      rw [he]
      simpa [rowLabelDistance,disagreement,zero_mask_identity] using hb
    have hInt : (∫⁻ z, fairRows (Prod.mk z ⁻¹' V) ∂fairRows) ≤
        ∫⁻ _ : Rows, (1/4 : ℝ≥0∞) ∂fairRows := lintegral_mono hB
    simpa using hInt
  let : (uniformity Bool).IsCountablyGenerated := by
    change (𝓟 (SetRel.id : Set (Bool×Bool))).IsCountablyGenerated
    infer_instance
  let : IsCompletelyPseudoMetrizableSpace Bool :=
    IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable
  let : BorelSpace Cantor := inferInstanceAs (BorelSpace (ℕ→Bool))
  let : BorelSpace Rows := inferInstanceAs (BorelSpace (ℕ→Cantor))
  let : BorelSpace (Rows×Rows) := Prod.borelSpace
  let : (fairRows.prod fairRows).InnerRegularCompactLTTop :=
    MeasureTheory.instInnerRegularCompactLTTopOfIsCompletelyPseudoMetrizableSpace _
  have hFinal : disagreement (fairRows.prod fairRows) (F ∘ sampleFull n) g ≤ 1/4 :=
    disagreement_bound_at_compactOpen_limit (samplePartial_tendsto_full n)
      (Eventually.of_forall (samplePartial_preserves n)) (sampleFull_preserves n) mF
      (Eventually.of_forall hPrefix)
  have ha : ∀ᵐ p ∂fairRows.prod fairRows,F (sampleFull n p) ≠ g p := by
    filter_upwards [sampleFull_avoids_actual_rowHit mH hH mF n] with p hp he
    exact hp (he.symm ▸ hSel p.2 0)
  have hMass : disagreement (fairRows.prod fairRows) (F ∘ sampleFull n) g = 1 := by
    have h := (ae_iff_measure_eq
      ((measurableSet_eq_fun (mF.comp (sampleFull n).continuous.measurable) mg).compl.nullMeasurableSet)).mp ha
    simpa [disagreement] using h
  rw [hMass] at hFinal
  norm_num at hFinal

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.rowHit_no_invariant_borel_choice

namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)

abbrev NoRowInvariantCountableChoice (P : Set (Rows×Cantor)) : Prop :=
  ¬ ∃ f : Rows→ℕ→Cantor,Measurable f ∧ (∀ x n,(x,f x n)∈P) ∧
    ∀ x x' : Rows,CubeTrace.E3 x x' → range (f x)=range (f x')

/-- The printed conull and comeager two-field theorem, with the exact
E₀^ω carrier and everywhere Borel lists. The comeager field is the
literal complement of the conull field. -/
theorem printed_row_two_field_obstruction_2_1_2 :
    ∃ P Q : Set (Rows×Cantor), MeasurableSet P ∧ MeasurableSet Q ∧
      (∀ x x' : Rows, CubeTrace.E3 x x' → Prod.mk x ⁻¹' P = Prod.mk x' ⁻¹' P) ∧
      (∀ x x' : Rows, CubeTrace.E3 x x' → Prod.mk x ⁻¹' Q = Prod.mk x' ⁻¹' Q) ∧
      (∀ x, ∀ᵐ y ∂fairHaar, (x,y)∈P) ∧
      (∀ x, ∀ᶠ y in residual Cantor, (x,y)∈Q) ∧
      NoRowInvariantCountableChoice P ∧ NoRowInvariantCountableChoice Q := by
  obtain ⟨H,hB,hR,h0,hI⟩ := exists_eZero_invariant_comeager_null
  have hInv (x x' : Rows) (h : CubeTrace.E3 x x') :
      Prod.mk x ⁻¹' rowHit H = Prod.mk x' ⁻¹' rowHit H :=
    Set.ext fun y=>rowHit_invariant hI ((rowRelation_eq_EThree _ _).mpr h) y
  refine ⟨(rowHit H)ᶜ,rowHit H,(rowHit_borel hB).compl,rowHit_borel hB,?_,hInv,
    rowMiss_conull_sections hB h0,rowHit_residual_sections hR,?_ ,?_⟩
  · intro x x' h
    ext y
    exact not_congr (Set.ext_iff.mp (hInv x x' h) y)
  · rintro ⟨f,hf,hSel,hI⟩
    exact rowMiss_no_invariant_borel_choice hR hf
      (fun x x' h=>hI x x' ((rowRelation_eq_EThree _ _).mp h)) hSel
  · rintro ⟨f,hf,hSel,hI⟩
    exact rowHit_no_invariant_borel_choice hB h0 hf
      (fun x x' h=>hI x x' ((rowRelation_eq_EThree _ _).mp h)) hSel

end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.printed_row_two_field_obstruction_2_1_2


namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
open FreshExtract (Baire residual_preserved)
open FreshHull (exists_captured_cell isCaptured)
open CubeTrace (actualCylinder isOpen_actualCylinder)
open JPCube (Cantor)

noncomputable section


abbrev PrefixName := Σ n : ℕ, Fin n → ℕ

def cosetCell (t : PrefixName) : Set Baire := actualCylinder t.2

def cosetShift (a : Baire) (t : PrefixName) : PrefixName :=
  ⟨t.1,fun i=>t.2 i ^^^ a i.val⟩

theorem cosetShift_involutive (a : Baire) (t : PrefixName) : cosetShift a (cosetShift a t) = t := by
  cases t with
  | mk n w =>
    suffices hh : (fun i : Fin n => w i ^^^ a i.val ^^^ a i.val) = w from
      congrArg (Sigma.mk n) hh
    funext i
    rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem maskShift_mem_cosetShift (a g : Baire) (t : PrefixName) :
    maskShift a g ∈ cosetCell (cosetShift a t) ↔ g ∈ cosetCell t := by
  constructor <;> intro h i
  · have hh := congrArg (fun m : ℕ=>m ^^^ a i.val) (h i)
    simpa [maskShift,cosetShift,Nat.xor_assoc] using hh
  · exact congrArg (fun m : ℕ=>m ^^^ a i.val) (h i)

theorem cosetCell_nonempty (t : PrefixName) : (cosetCell t).Nonempty := by
  refine ⟨fun i=>if h : i<t.1 then t.2 ⟨i,h⟩ else 0,?_⟩
  intro i
  exact dite_eq_left i.isLt

universe w
variable {Y : Type w} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def categoryCompactGraph (D : Set (Rows×Y)) (t : PrefixName) : Set (Rows×Y) :=
  {p | ∀ᶠ g in residual Baire, g ∈ cosetCell t → (flipRows g p.1,p.2) ∈ D}

theorem categoryCompactGraph_borel {D : Set (Rows×Y)} (mD : MeasurableSet D)
    (t : PrefixName) : MeasurableSet (categoryCompactGraph D t) := by
  let : BorelSpace Cantor := inferInstanceAs (BorelSpace (ℕ→Bool))
  let : BorelSpace Rows := inferInstanceAs (BorelSpace (ℕ→Cantor))
  let : BorelSpace Baire := inferInstanceAs (BorelSpace (ℕ→ℕ))
  let : BorelSpace (Rows×Y) := Prod.borelSpace
  let : BorelSpace ((Rows×Y)×Baire) := Prod.borelSpace
  let bad : Set ((Rows×Y)×Baire) :=
    (fun p : (Rows×Y)×Baire=>(flipRows p.2 p.1.1,p.1.2)) ⁻¹' Dᶜ
  have hf : Continuous (fun p : (Rows×Y)×Baire=>(flipRows p.2 p.1.1,p.1.2)) :=
    (flipRows_continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)
  have hb : MeasurableSet bad := mD.compl.preimage hf.measurable
  have he : categoryCompactGraph D t = (BorelCategory.largeParameters bad (cosetCell t))ᶜ := by
    ext p
    change (∀ᶠ g in residual Baire, g ∈ cosetCell t → (flipRows g p.1,p.2) ∈ D) ↔
      ¬¬ IsMeagre (BorelCategory.Section bad p ∩ cosetCell t)
    rw [not_not]
    change _ ↔ ∀ᶠ g in residual Baire, g ∈ (BorelCategory.Section bad p ∩ cosetCell t)ᶜ
    apply eventually_congr
    exact Eventually.of_forall fun _ => by simp [BorelCategory.Section,bad]; tauto
  rw [he]
  exact (BorelCategory.measurableSet_largeParameters hb (isOpen_actualCylinder t.2)).compl

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem categoryCompactGraph_closed {D : Set (Rows×Y)}
    (cD : ∀ x : Rows, IsCompact (Prod.mk x ⁻¹' D)) (t : PrefixName) (x : Rows) :
    IsClosed (Prod.mk x ⁻¹' categoryCompactGraph D t) := by
  refine IsSeqClosed.isClosed ?_
  intro q y hq hy
  have hp (n : ℕ) : ∀ᶠ g in residual Baire, g ∈ cosetCell t → (flipRows g x,q n) ∈ D := hq n
  filter_upwards [eventually_countable_forall.mpr hp] with g hg hG
  exact (cD (flipRows g x)).isClosed.mem_of_tendsto hy
    (Eventually.of_forall fun n=>hg n hG)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem categoryCompactGraph_compact {D : Set (Rows×Y)}
    (cD : ∀ x : Rows, IsCompact (Prod.mk x ⁻¹' D)) (t : PrefixName) (x : Rows) :
    IsCompact (Prod.mk x ⁻¹' categoryCompactGraph D t) := by
  let A := Prod.mk x ⁻¹' categoryCompactGraph D t
  obtain ⟨L,hLc,hLA,hAd⟩ := TopologicalSpace.exists_countable_dense_subset A
  let : Countable L := hLc.to_subtype
  have hR (y : L) : ∀ᶠ g in residual Baire, g ∈ cosetCell t → (flipRows g x,y.val) ∈ D :=
    hLA y.property
  obtain ⟨g,hg,hgt⟩ := (dense_of_mem_residual (eventually_countable_forall.mpr hR)).exists_mem_open
    (show IsOpen (cosetCell t) from isOpen_actualCylinder (X:=fun _ : ℕ=>ℕ) t.2) (cosetCell_nonempty t)
  have hs : L ⊆ Prod.mk (flipRows g x) ⁻¹' D := fun y hy=>hg ⟨y,hy⟩ hgt
  have hs' := hAd.trans (closure_minimal hs (cD (flipRows g x)).isClosed)
  exact (cD (flipRows g x)).of_isClosed_subset (categoryCompactGraph_closed cD t x) hs'

omit [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem categoryCompactGraph_transports (D : Set (Rows×Y)) (t : PrefixName) (x : Rows) (a : Baire) :
    Prod.mk (flipRows a x) ⁻¹' categoryCompactGraph D t =
      Prod.mk x ⁻¹' categoryCompactGraph D (cosetShift a t) := by
  ext y
  have forward (b : Baire) (p : Rows) (u : PrefixName)
      (h : (flipRows b p,y) ∈ categoryCompactGraph D u) :
      (p,y) ∈ categoryCompactGraph D (cosetShift b u) := by
    let W := {g | g ∈ cosetCell u → (flipRows g (flipRows b p),y) ∈ D}
    have hW : W ∈ residual Baire := h
    have hpre := residual_preserved (maskShiftHomeo b) hW
    filter_upwards [hpre] with g hg hu
    have hctx : maskShift b g ∈ cosetCell u := by
      have he := (maskShift_mem_cosetShift b g (cosetShift b u)).mpr hu
      rwa [cosetShift_involutive] at he
    have hh : (flipRows (maskShift b g) (flipRows b p),y) ∈ D := hg hctx
    rw [← flipRows_shift,maskShift_involutive] at hh
    exact hh
  constructor
  · exact forward a x t
  · intro h
    have ep : flipRows a (flipRows a x) = x :=
      funext fun n=>flipRow_involutive (a n) (x n)
    have hQ : (flipRows a (flipRows a x),y) ∈ categoryCompactGraph D (cosetShift a t) := by
      rw [ep]
      exact h
    have h' := forward a (flipRows a x) (cosetShift a t) hQ
    rwa [cosetShift_involutive] at h'

theorem categoryCompactGraph_cover {D : ℕ→Set (Rows×Y)} (mD : ∀ n,MeasurableSet (D n))
    {P : Set (Rows×Y)} (hCover : (⋃ n,D n) = P)
    (hInv : ∀ x y, rowRelation x y → Prod.mk x ⁻¹' P = Prod.mk y ⁻¹' P)
    (x : Rows) : (⋃ n : ℕ, ⋃ t : PrefixName, Prod.mk x ⁻¹' categoryCompactGraph (D n) t) =
      Prod.mk x ⁻¹' P := by
  ext y
  constructor
  · intro h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    obtain ⟨t,ht⟩ := mem_iUnion.mp hn
    have hr : ∀ᶠ g in residual Baire, g ∈ cosetCell t → (flipRows g x,y) ∈ D n := ht
    obtain ⟨g,hg,hgt⟩ := (dense_of_mem_residual hr).exists_mem_open
      (show IsOpen (cosetCell t) from isOpen_actualCylinder (X:=fun _ : ℕ=>ℕ) t.2) (cosetCell_nonempty t)
    rw [hInv x _ (flipRows_related g x)]
    change (flipRows g x,y) ∈ P
    rw [← hCover]
    exact mem_iUnion.mpr ⟨n,hg hgt⟩
  · intro hy
    let v : Cantor := fun _=>false
    let F (n : ℕ) (g : Baire) : Cantor :=
      if (flipRows g x,y) ∈ D n then v else fun _=>true
    have hF (n : ℕ) : Measurable (F n) := by
      apply Measurable.ite _ measurable_const measurable_const
      have hc : Continuous (fun g : Baire => (flipRows g x,y)) :=
        (flipRows_continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const
      exact (mD n).preimage hc.measurable
    have hEach (g : Baire) : ∃ n, F n g = v := by
      have hgy : y ∈ Prod.mk (flipRows g x) ⁻¹' P := hInv x _ (flipRows_related g x) ▸ hy
      change (flipRows g x,y) ∈ P at hgy
      rw [← hCover] at hgy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hgy
      exact ⟨n,ite_eq_left hn⟩
    obtain ⟨r,n,t,ht⟩ := exists_captured_cell hF hEach
    refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨r+1,t⟩,?_⟩⟩
    have hh : ∀ᶠ g in residual Baire, ¬(F n g ≠ v ∧ g ∈ actualCylinder t) := ht
    filter_upwards [hh] with g hg hgt
    by_contra hb
    have hne : F n g ≠ v := by
      unfold F
      rw [ite_eq_right hb]
      exact fun h=>Bool.noConfusion (congrFun h 0)
    exact hg ⟨hne,hgt⟩

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice






open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology

namespace InvariantsUniversality.MarkedFreeze.CanonicalCompactRead

noncomputable section

universe u v

variable {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def sec (D : Set (X×Y)) (x : X) : Set Y := Prod.mk x ⁻¹' D

def minPart (f : Y → ℝ) (D : Set (X×Y)) : Set (X×Y) :=
  {p | p ∈ D ∧ ∀ y' ∈ sec D p.1, f p.2 ≤ f y'}

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem minPart_subset (f : Y → ℝ) (D : Set (X×Y)) : minPart f D ⊆ D :=
  fun _ hp=>hp.1

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem minPart_extensional (f : Y → ℝ) {D E : Set (X×Y)} {x x' : X}
    (h : sec D x = sec E x') : sec (minPart f D) x = sec (minPart f E) x' := by
  ext y
  change (y ∈ sec D x ∧ ∀ z ∈ sec D x, f y ≤ f z) ↔
    (y ∈ sec E x' ∧ ∀ z ∈ sec E x', f y ≤ f z)
  rw [h]

theorem minPart_borel {f : Y → ℝ} (cf : Continuous f) {D : Set (X×Y)} (mD : MeasurableSet D)
    (compactD : ∀ x,IsCompact (sec D x)) : MeasurableSet (minPart f D) := by
  let Bad (q : ℚ) : Set (X×Y) := {p | (q : ℝ) < f p.2} ∩
    Prod.fst ⁻¹' {x | (sec D x ∩ f ⁻¹' Iio (q : ℝ)).Nonempty}
  have hBad (q : ℚ) : MeasurableSet (Bad q) :=
    ((isOpen_lt continuous_const (cf.comp continuous_snd)).measurableSet).inter
      ((CountableNovikov.compact_graph_open_hit_borel mD compactD
        (isOpen_Iio.preimage cf)).preimage measurable_fst)
  have he : minPart f D = D \ (⋃ q, Bad q) := by
    ext p
    constructor
    · rintro ⟨hp,hm⟩
      refine ⟨hp,?_⟩
      intro hn
      obtain ⟨q,hq,hx⟩ := mem_iUnion.mp hn
      obtain ⟨z,hz,hz'⟩ := hx
      exact (not_lt_of_ge (hm z hz)) ((show f z < (q : ℝ) from hz').trans hq)
    · rintro ⟨hp,hno⟩
      refine ⟨hp,fun z hz=>?_⟩
      by_contra! hn
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hn
      exact hno (mem_iUnion.mpr ⟨q,hq',⟨z,hz,hq⟩⟩)
  rw [he]
  exact mD.diff (MeasurableSet.iUnion hBad)

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem minPart_compact {f : Y → ℝ} (cf : Continuous f) {D : Set (X×Y)} {x : X}
    (hc : IsCompact (sec D x)) : IsCompact (sec (minPart f D) x) := by
  by_cases hne : (sec D x).Nonempty
  · obtain ⟨y,hy,hmin⟩ := hc.exists_isMinOn hne cf.continuousOn
    have he : sec (minPart f D) x = sec D x ∩ {z | f z = f y} := by
      ext z
      change (z ∈ sec D x ∧ ∀ k ∈ sec D x, f z ≤ f k) ↔
        (z ∈ sec D x ∧ f z = f y)
      constructor
      · rintro ⟨hz,hh⟩
        exact ⟨hz,le_antisymm (hh y hy) (hmin hz)⟩
      · rintro ⟨hz,hh⟩
        exact ⟨hz,fun k hk=>hh.symm ▸ hmin hk⟩
    rw [he]
    exact hc.inter_right (isClosed_eq cf continuous_const)
  · have he : sec (minPart f D) x = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun y hy=>hne ⟨y,hy.1⟩
    rw [he]
    exact isCompact_empty

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem minPart_nonempty {f : Y → ℝ} (cf : Continuous f) {D : Set (X×Y)} {x : X}
    (hc : IsCompact (sec D x)) (hne : (sec D x).Nonempty) :
    (sec (minPart f D) x).Nonempty := by
  obtain ⟨y,hy,hm⟩ := hc.exists_isMinOn hne cf.continuousOn
  exact ⟨y,hy,fun _ hz=>hm hz⟩

def stage (f : ℕ → Y → ℝ) (D : Set (X×Y)) : ℕ → Set (X×Y)
  | 0 => D
  | n+1 => minPart (f n) (stage f D n)

theorem stage_borel {f : ℕ → Y → ℝ} (cf : ∀ n,Continuous (f n)) {D : Set (X×Y)}
    (mD : MeasurableSet D) (hc : ∀ x,IsCompact (sec D x)) :
    ∀ n, MeasurableSet (stage f D n) ∧ ∀ x,IsCompact (sec (stage f D n) x)
  | 0 => ⟨mD,hc⟩
  | n+1 => by
    have h := stage_borel cf mD hc n
    exact ⟨minPart_borel (cf n) h.1 h.2,fun x=>minPart_compact (cf n) (h.2 x)⟩

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem stage_extensional (f : ℕ → Y → ℝ) {D E : Set (X×Y)} {x x' : X}
    (h : sec D x = sec E x') : ∀ n, sec (stage f D n) x = sec (stage f E n) x'
  | 0 => h
  | n+1 => minPart_extensional (f n) (stage_extensional f h n)

def canonicalGraph (f : ℕ → Y → ℝ) (D : Set (X×Y)) : Set (X×Y) := ⋂ n,stage f D n

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem canonicalGraph_subset (f : ℕ → Y → ℝ) (D : Set (X×Y)) :
    canonicalGraph f D ⊆ D := fun _ h=>mem_iInter.mp h 0

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem canonicalGraph_extensional (f : ℕ→Y→ℝ) {D E : Set (X×Y)} {x x' : X}
    (h : sec D x = sec E x') :
    sec (canonicalGraph f D) x = sec (canonicalGraph f E) x' := by
  simp only [sec,canonicalGraph,preimage_iInter]
  exact iInter_congr (stage_extensional f h)

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem canonicalGraph_countable {f : ℕ → Y → ℝ}
    (fSep : ∀ y z, (∀ n, f n y = f n z) → y=z) {D : Set (X×Y)} (x : X) :
    (sec (canonicalGraph f D) x).Countable := by
  refine Set.Subsingleton.countable ?_
  intro y hy z hz
  apply fSep
  intro n
  have hys : y ∈ sec (minPart (f n) (stage f D n)) x := mem_iInter.mp hy (n+1)
  have hzs : z ∈ sec (minPart (f n) (stage f D n)) x := mem_iInter.mp hz (n+1)
  exact le_antisymm (hys.2 z hzs.1) (hzs.2 y hys.1)

theorem canonicalGraph_nonempty {f : ℕ → Y → ℝ} (cf : ∀ n,Continuous (f n))
    {D : Set (X×Y)} (mD : MeasurableSet D) (hc : ∀ x,IsCompact (sec D x))
    {x : X} (hne : (sec D x).Nonempty) :
    (sec (canonicalGraph f D) x).Nonempty := by
  have hh (n : ℕ) : IsCompact (sec (stage f D n) x) := (stage_borel cf mD hc n).2 x
  have hn (n : ℕ) : (sec (stage f D n) x).Nonempty := by
    induction n with
    | zero => exact hne
    | succ n ih => exact minPart_nonempty (cf n) (hh n) ih
  have he : (⋂ n : ℕ,sec (stage f D n) x).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
      (fun n=>preimage_mono (minPart_subset (f n) _)) hn (hh 0) (fun n=>(hh n).isClosed)
  simpa [sec,canonicalGraph,preimage_iInter] using he

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem exists_separating_real_observables :
    ∃ f : ℕ → Y → ℝ, (∀ n,Continuous (f n)) ∧ ∀ y z, (∀ n,f n y=f n z) → y=z := by
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let : SeparableSpace Y := SecondCountableTopology.to_separableSpace
  obtain ⟨e,he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := Y)
  refine ⟨fun n y=>(e y n).val,fun n=>continuous_subtype_val.comp ((continuous_apply n).comp he.continuous),?_⟩
  intro y z heq
  exact he.injective (funext fun n=>Subtype.ext (heq n))

end
end InvariantsUniversality.MarkedFreeze.CanonicalCompactRead


namespace InvariantsUniversality.MarkedFreeze.RowFiniteChoice
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology
open CanonicalCompactRead
open JPCube (Cantor)
noncomputable section

universe v
variable {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Actual K for the rowwise finite-flip relation. The target is arbitrary
Polish, and the enumeration is invariant only as a range, as printed. -/
theorem actual_rowRelation_compact_choice {P : Set (Rows×Y)} (mP : MeasurableSet P)
    (hInv : ∀ x x',rowRelation x x' → Prod.mk x ⁻¹' P = Prod.mk x' ⁻¹' P)
    (hP : ∀ x,(Prod.mk x ⁻¹' P).Nonempty ∧ IsSigmaCompact (Prod.mk x ⁻¹' P)) :
    ∃ f : Rows→ℕ→Y, Measurable f ∧ (∀ x i,(x,f x i)∈P) ∧
      ∀ x x',rowRelation x x' → range (f x)=range (f x') := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  let : PolishSpace Rows := PolishSpace.mk
  let : BorelSpace Cantor := inferInstanceAs (BorelSpace (ℕ→Bool))
  let : BorelSpace Rows := inferInstanceAs (BorelSpace (ℕ→Cantor))
  obtain ⟨D,mD,cD,hCover⟩ :=
    CountableNovikov.ordinary_borel_compact_decomposition mP (fun x=>(hP x).2)
  obtain ⟨v,cv,sep⟩ := exists_separating_real_observables (Y := Y)
  let C (n : ℕ) (t : PrefixName) : Set (Rows×Y) := categoryCompactGraph (D n) t
  let S (n : ℕ) (t : PrefixName) : Set (Rows×Y) := canonicalGraph v (C n t)
  let A : Set (Rows×Y) := ⋃ n,⋃ t,S n t
  have cm (n : ℕ) (t : PrefixName) : MeasurableSet (C n t) :=
    categoryCompactGraph_borel (mD n) t
  have cc (n : ℕ) (t : PrefixName) (x : Rows) : IsCompact (sec (C n t) x) :=
    categoryCompactGraph_compact (cD n) t x
  have mA : MeasurableSet A := MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun t=>
      MeasurableSet.iInter fun k=>(stage_borel cv (cm n t) (cc n t) k).1
  have hA (x : Rows) : (sec A x).Countable := by
    rw [show sec A x = ⋃ n : ℕ,⋃ t : PrefixName,sec (S n t) x from
      by simp [A,sec,preimage_iUnion]]
    exact countable_iUnion fun n=>countable_iUnion fun t=>canonicalGraph_countable sep x
  have hNonempty (x : Rows) : ∃ y : Y,(x,y)∈A := by
    obtain ⟨y,hy⟩ := (hP x).1
    rw [← categoryCompactGraph_cover mD hCover hInv x] at hy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hy
    obtain ⟨t,ht⟩ := mem_iUnion.mp hn
    obtain ⟨z,hz⟩ := canonicalGraph_nonempty cv (cm n t) (cc n t) ⟨y,ht⟩
    exact ⟨z,mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨t,hz⟩⟩⟩
  have hSub : A⊆P := by
    rintro ⟨x,y⟩ h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    obtain ⟨t,ht⟩ := mem_iUnion.mp hn
    have hct : (x,y)∈C n t := canonicalGraph_subset v (C n t) ht
    have hcu : y ∈ ⋃ n : ℕ,⋃ t : PrefixName,Prod.mk x ⁻¹' categoryCompactGraph (D n) t :=
      mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨t,hct⟩⟩
    rwa [categoryCompactGraph_cover mD hCover hInv x] at hcu
  have hMove (a : Baire) (x : Rows) : sec A (flipRows a x) = sec A x := by
    ext y
    have hEq (n : ℕ) (t : PrefixName) :
        sec (S n t) (flipRows a x) = sec (S n (cosetShift a t)) x :=
      canonicalGraph_extensional v (categoryCompactGraph_transports (D n) t x a)
    constructor
    · intro hy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      obtain ⟨t,ht⟩ := mem_iUnion.mp hn
      have hh : y ∈ sec (S n (cosetShift a t)) x := hEq n t ▸ ht
      exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨cosetShift a t,hh⟩⟩
    · intro hy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      obtain ⟨t,ht⟩ := mem_iUnion.mp hn
      have heq := hEq n (cosetShift a t)
      rw [cosetShift_involutive] at heq
      have hh : y ∈ sec (S n (cosetShift a t)) (flipRows a x) := heq.symm ▸ ht
      exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨cosetShift a t,hh⟩⟩
  have hfC (x : Rows) : {y | (x,y) ∈ A}.Countable := hA x
  obtain ⟨e,he,hEq⟩ := LusinNovikov.exists_total_borel_enumerator mA hfC hNonempty
  let f (x : Rows) (n : ℕ) := e n x
  have hr (x : Rows) (y : Y) : y∈range (f x) ↔ (x,y)∈A := (hEq x y).symm
  refine ⟨f,measurable_pi_iff.mpr he,fun x n=>hSub ((hr x (f x n)).mp (mem_range_self n)),?_⟩
  intro x x' he
  obtain ⟨g,rfl⟩ := (rowRelation_iff_flipRows x x').mp he
  ext y
  rw [hr,hr]
  exact (Set.ext_iff.mp (hMove g x) y).symm

end
end InvariantsUniversality.MarkedFreeze.RowFiniteChoice

#print axioms InvariantsUniversality.MarkedFreeze.RowFiniteChoice.actual_rowRelation_compact_choice


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open FreshExtract (residual_preserved)
open JPCube (Cantor)
open scoped Topology ENNReal
noncomputable section

universe u v w
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
variable {E : X→X→Prop} {Q : Set (X×Y)}

def TargetLift (Q : Set (X×Y)) : Set (X×ULift.{w} Y) :=
  (Prod.map id ULift.down) ⁻¹' Q

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem targetLift_section (x : X) :
    fieldSection (TargetLift.{u,v,w} Q) x = ULift.down ⁻¹' fieldSection Q x := rfl

theorem targetLift_borel (hm : MeasurableSet Q) :
    MeasurableSet (TargetLift.{u,v,w} Q) :=
  hm.preimage (measurable_id.prodMap MeasurableEquiv.ulift.measurable)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem targetLift_invariant (hi : SectionInvariant E Q) :
    SectionInvariant E (TargetLift.{u,v,w} Q) :=
  fun x x' h=> congrArg (fun S : Set Y=>ULift.down ⁻¹' S) (hi x x' h)

theorem targetLift_descend (h : HasCountableChoice E (TargetLift.{u,v,w} Q)) :
    HasCountableChoice E Q := by
  obtain ⟨f,mf,hs,hi⟩ := h
  refine ⟨fun x n=>(f x n).down,measurable_pi_iff.mpr (fun n=>
    MeasurableEquiv.ulift.measurable.comp ((measurable_pi_apply n).comp mf)),hs,fun x x' h=>?_⟩
  have he (x : X) : range (fun n=>(f x n).down) = ULift.down '' range (f x) :=
    range_comp ULift.down (f x)
  calc
    _ = ULift.down '' range (f x) := he x
    _ = ULift.down '' range (f x') := congrArg (fun S : Set (ULift.{w} Y)=>ULift.down '' S) (hi x x' h)
    _ = _ := (he x').symm

variable [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y]

omit [MeasurableSpace X] [MeasurableSpace Y] [PolishSpace Y] [BorelSpace Y] in
theorem targetLift_sigmaCompact (h : ∀ x,(fieldSection Q x).Nonempty ∧ IsSigmaCompact (fieldSection Q x)) :
    ∀ x,(fieldSection (TargetLift.{u,v,w} Q) x).Nonempty ∧
      IsSigmaCompact (fieldSection (TargetLift.{u,v,w} Q) x) := by
  intro x
  obtain ⟨hx,hc⟩ := h x
  have he : fieldSection (TargetLift.{u,v,w} Q) x =
      (Homeomorph.ulift (X:=Y)).symm '' fieldSection Q x := by
    ext y
    constructor
    · exact fun h'=>⟨y.down,h',rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact hz
  rw [he]
  exact ⟨hx.image _,hc.image Homeomorph.ulift.symm.continuous⟩

end
end InvariantsUniversality.MarkedFreeze.IdealChoice


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal
noncomputable section
universe u v
variable {X : Type u} [MeasurableSpace X] {E : X→X→Prop}

theorem ChoiceK.zeroUniverse (h : ChoiceK.{u,v} E) : ChoiceK.{u,0} E := by
  intro Y _ _ _ _ Q mQ iQ hQ
  let : PolishSpace (ULift.{v} Y) :=
    (Homeomorph.ulift : ULift.{v} Y ≃ₜ Y).isClosedEmbedding.polishSpace
  apply targetLift_descend.{u,0,v}
  exact h (ULift.{v} Y) (TargetLift Q) (targetLift_borel mQ)
    (targetLift_invariant iQ) (targetLift_sigmaCompact hQ)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice



namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open RowFiniteChoice
open Submeasure (RawSubmeasure)
universe v

/-- The full K clause of the printed ideal theorem, with actual
arbitrary-universe Polish targets and exact nowhere-tallness. -/
theorem choiceK_exact_ideal (P : RawSubmeasure) :
    ChoiceK.{0,v} (idealE P) ↔ NowhereTall P.Exh := by
  apply choiceK_exact_of_rows P _ ChoiceK.zeroUniverse
  intro Y _ _ _ _ Q mQ hInv hK
  obtain ⟨f,mf,hf,hfInv⟩ :=
    actual_rowRelation_compact_choice mQ
      (fun x x' hx=>hInv x x' ((rowRelation_eq_EThree x x').mp hx)) hK
  exact ⟨f,mf,hf,fun x x' hx=>hfInv x x' ((rowRelation_eq_EThree x x').mpr hx)⟩

end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.choiceK_exact_ideal


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
open Submeasure (RawSubmeasure)
open JPCube (Cantor)

noncomputable section

def InfiniteLayerBank.read {P : RawSubmeasure} (B : InfiniteLayerBank P) (x : Cantor) :
    ℕ → Cantor := fun k i=>x (B.slot (k,i))

theorem InfiniteLayerBank.read_continuous {P : RawSubmeasure} (B : InfiniteLayerBank P) :
    Continuous B.read :=
  continuous_pi fun k=>continuous_pi fun i=>continuous_apply (B.slot (k,i))

theorem InfiniteLayerBank.read_fold {P : RawSubmeasure} (B : InfiniteLayerBank P)
    (x : ℕ→Cantor) : B.read (B.fold x)=x :=
  funext fun k=>funext fun i=>B.fold_at x (k,i)

theorem InfiniteLayerBank.physical_difference_read {P : RawSubmeasure} (B : InfiniteLayerBank P)
    (x y : Cantor) (k : ℕ) :
    rawDisagree x y ∩ costLayer P (B.row k) =
      (fun i=>B.slot (k,i)) '' rawDisagree (B.read x k) (B.read y k) := by
  ext n
  constructor
  · intro hn
    obtain ⟨i,hi⟩ := (B.coords k).surjective ⟨n,hn.2⟩
    have he : B.slot (k,i)=n := congrArg Subtype.val hi
    refine ⟨i,?_ ,he⟩
    change x (B.slot (k,i)) ≠ y (B.slot (k,i))
    rw [he]
    exact hn.1
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hi,(B.coords k i).property⟩


end
end InvariantsUniversality.MarkedFreeze.IdealChoice

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open scoped Topology ENNReal
noncomputable section

/-- For transporting obstructions, a read need only preserve the
relation; on the physical row bank no global type of extra coordinates
needs to be chosen. -/
theorem InfiniteLayerBank.read_hom {P : RawSubmeasure} (B : InfiniteLayerBank P)
    {x y : Cantor} (h : idealE P x y) : CubeTrace.E3 (B.read x) (B.read y) := by
  have hh := (costsVanish_iff_layers P _).mp (exh_costsVanishOn P h)
  intro k
  have h' := hh (B.row k)
  rw [B.physical_difference_read] at h'
  exact h'.of_finite_image (B.slot.injective.comp (Prod.mk_right_injective k)).injOn

theorem InfiniteLayerBank.fold_hom {P : RawSubmeasure} (B : InfiniteLayerBank P)
    (hN : NowhereTall P.Exh) {x y : ℕ→Cantor}
    (h : CubeTrace.E3 x y) : idealE P (B.fold x) (B.fold y) := by
  rw [idealE,(nowhereTall_iff_costs_exact P).mp hN,costsVanish_iff_layers]
  intro k
  by_cases hk : k∈range B.row
  · obtain ⟨j,rfl⟩ := hk
    rw [B.rawDisagree_on]
    exact (h j).image _
  · rw [B.rawDisagree_off x y k hk]
    exact finite_empty

universe u w v
variable {X : Type u} {W : Type w} {Y : Type v}
  [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
variable {E : X→X→Prop} {F : W→W→Prop}

/-- A literal Borel retract transfers every invariant-field obstruction
with its sections and the original choice quantifiers intact. -/
theorem choice_obstruction_of_borel_retract {Q : Set (W×Y)} (mQ : MeasurableSet Q)
    (iQ : SectionInvariant F Q) (nQ : ¬HasCountableChoice F Q)
    {r : X→W} {l : W→X} (mr : Measurable r) (ml : Measurable l)
    (hr : ∀ x x',E x x'→F (r x) (r x')) (hl : ∀ y y',F y y'→E (l y) (l y'))
    (hId : LeftInverse r l) :
    ∃ P : Set (X×Y),MeasurableSet P ∧ SectionInvariant E P ∧ ¬HasCountableChoice E P ∧
      (∀ x,fieldSection P x=fieldSection Q (r x)) := by
  let P : Set (X×Y) := (Prod.map r id) ⁻¹' Q
  refine ⟨P,mQ.preimage (mr.prodMap measurable_id),
    fun x x' h=>iQ (r x) (r x') (hr x x' h),fun h=>?_,fun _=>rfl⟩
  have hp := HasCountableChoice.pullback ml hl h
  have hP : (Prod.map l id) ⁻¹' P = Q := by
    ext p
    change (r (l p.1),p.2) ∈ Q ↔ p ∈ Q
    have hp : (r (l p.1),p.2) = p := Prod.ext (hId p.1) rfl
    rw [hp]
  exact nQ (hP ▸ hp)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open scoped Classical Topology
noncomputable section

def FinMod (P : RawSubmeasure) (B : Set ℕ) : Prop :=
  ∀ A : Set ℕ,P.Exh A ↔ (A∩B).Finite

theorem exists_enum_pos {B : Set ℕ} (hB : B.Infinite) :
    ∃ e : ℕ ↪ ℕ,range e=B := by
  let : Infinite B := hB.to_subtype
  let : Denumerable B := (nonempty_denumerable_iff.mpr ⟨inferInstance,inferInstance⟩).some
  let e : ℕ↪ℕ := (Denumerable.eqv B).symm.toEmbedding.trans (Function.Embedding.subtype B)
  refine ⟨e,?_⟩
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    exact ((Denumerable.eqv B).symm j).property
  · intro hi
    exact ⟨Denumerable.eqv B ⟨i,hi⟩,congrArg Subtype.val ((Denumerable.eqv B).symm_apply_apply _)⟩

theorem finMod_read_exact (P : RawSubmeasure) {B : Set ℕ} (hP : FinMod P B) (e : ℕ↪ℕ)
    (he : range e=B) (x y : Cantor) :
    idealE P x y ↔ TauCeti.eZero (restrictTape e x) (restrictTape e y) := by
  have hImage :
      e '' rawDisagree (restrictTape e x) (restrictTape e y)=rawDisagree x y∩B := by
    ext i
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨hj,he ▸ mem_range_self j⟩
    · intro hi
      obtain ⟨j,rfl⟩ := he.symm ▸ hi.2
      exact ⟨j,hi.1,rfl⟩
  rw [idealE,hP,←hImage,TauCeti.eZero_iff_finite]
  exact ⟨fun h=>h.of_finite_image e.injective.injOn,fun h=>h.image e⟩

theorem eZero_borel_relation : MeasurableSet {p : Cantor×Cantor | TauCeti.eZero p.1 p.2} := by
  have he : {p : Cantor×Cantor | TauCeti.eZero p.1 p.2} =
      ⋃ n : ℕ,⋂ i : ℕ,⋂ (_ : n ≤ i),{p : Cantor×Cantor | p.1 i=p.2 i} := by
    ext p
    change TauCeti.eZero p.1 p.2 ↔ _
    rw [TauCeti.eZero_iff,Filter.eventually_atTop]
    simp only [mem_iUnion,mem_iInter,mem_ofPred_eq]
  rw [he]
  refine MeasurableSet.iUnion fun n=>MeasurableSet.iInter fun i=>MeasurableSet.iInter fun _=>?_
  exact measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd)

theorem finMod_Borely_essentiallyCountable (P : RawSubmeasure) {B : Set ℕ}
    (hB : B.Infinite) (hP : FinMod P B) : EssentiallyCountable.{0,0} (idealE P) := by
  obtain ⟨e,he⟩ := exists_enum_pos hB
  let : BorelSpace Cantor := inferInstanceAs (BorelSpace (ℕ→Bool))
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  have hClass (x : Cantor) : {y : Cantor | TauCeti.eZero x y}.Countable :=
    (countable_range (fun n=>RowFiniteChoice.flipRow n x)).mono
      (fun _ h=>RowFiniteChoice.rowMask_of_eZero h)
  let F : Setoid Cantor :=
    ⟨TauCeti.eZero,⟨fun _ => Filter.Eventually.of_forall fun _ => rfl,
      fun h => h.mono fun _ he => he.symm,fun h j => (h.and j).mono fun _ e => e.1.trans e.2⟩⟩
  exact ⟨Cantor,inferInstance,inferInstance,F,eZero_borel_relation,hClass,
    ⟨restrictTape e,(restrictTape_continuous e).measurable,finMod_read_exact P hP e he⟩⟩

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.finMod_Borely_essentiallyCountable


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open RowFiniteChoice
open scoped Classical Topology ENNReal
noncomputable section

theorem nowhereTall_infiniteLayers_not_M (P : RawSubmeasure)
    (hN : NowhereTall P.Exh) (hI : (infiniteLayers P).Infinite) :
    ¬ChoiceM.{0,0} (idealE P) := by
  intro hM
  obtain ⟨B⟩ := exists_infiniteLayerBank P hI
  obtain ⟨Q,mQ,iQ,hFull,_,hNo⟩ := printed_row_conull_no_invariant_countable_choice
  obtain ⟨A,mA,iA,nA,hSect⟩ := choice_obstruction_of_borel_retract
    mQ iQ hNo B.read_continuous.measurable B.fold_continuous.measurable
    (fun _ _ h=>B.read_hom h) (fun _ _ h=>B.fold_hom hN h) B.read_fold
  apply nA (hM Cantor fairHaar A mA iA (fun x=>?_))
  rw [hSect]
  have h1 : fairHaar (fieldSection Q (B.read x))=1 := by
    have h := (ae_iff_measure_eq (mQ.preimage measurable_prodMk_left).nullMeasurableSet).mp
      (hFull (B.read x))
    simpa only [fieldSection,Set.preimage,measure_univ] using h
  rw [h1]
  norm_num

/-- Necessity in the exact measured-choice dichotomy. Both structural
possibilities are ruled out by the actual printed counterfields. -/
theorem choiceM_implies_FinMod (P : RawSubmeasure) (hProper : ¬P.Exh univ)
    (hM : ChoiceM.{0,0} (idealE P)) : ∃ B : Set ℕ,B.Infinite ∧ FinMod P B := by
  have hN := choiceM_implies_nowhereTall P hM
  have hF : (infiniteLayers P).Finite := by
    by_contra hInf
    exact nowhereTall_infiniteLayers_not_M P hN hInf hM
  exact ⟨essentialCoordinates P,essentialCoordinates_infinite P hProper hN,
    finite_infiniteLayers_finMod P hN hF⟩

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.nowhereTall_infiniteLayers_not_M
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.choiceM_implies_FinMod

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal
noncomputable section
universe u v
variable {X : Type u} [MeasurableSpace X] {E : X→X→Prop}

theorem ChoiceM.zeroUniverse (h : ChoiceM.{u,v} E) : ChoiceM.{u,0} E := by
  intro Y _ _ μ _ Q mQ iQ hQ
  let := upgradeStandardBorel Y
  let e : ULift.{v} Y ≃ᵐ Y := MeasurableEquiv.ulift
  let : PolishSpace (ULift.{v} Y) :=
    (Homeomorph.ulift : ULift.{v} Y ≃ₜ Y).isClosedEmbedding.polishSpace
  let ν := μ.comap (ULift.down : ULift.{v} Y→Y)
  let : IsProbabilityMeasure ν := by unfold ν; infer_instance
  apply targetLift_descend.{u,0,v}
  refine h (ULift.{v} Y) ν (TargetLift Q) (targetLift_borel mQ) (targetLift_invariant iQ) (fun x=>?_ )
  rw [targetLift_section]
  change 0 < μ.comap e (e ⁻¹' fieldSection Q x)
  rw [e.comap_apply]
  have hE : e.symm ⁻¹' (e ⁻¹' fieldSection Q x) = fieldSection Q x := by
    ext y
    change e (e.symm y) ∈ fieldSection Q x ↔ y ∈ fieldSection Q x
    rw [e.apply_symm_apply]
  rw [hE]
  exact hQ x

theorem ChoiceC.zeroUniverse (h : ChoiceC.{u,v} E) : ChoiceC.{u,0} E := by
  intro Y _ _ _ _ Q mQ iQ hQ
  let e : ULift.{v} Y ≃ₜ Y := Homeomorph.ulift
  let : PolishSpace (ULift.{v} Y) := e.isClosedEmbedding.polishSpace
  apply targetLift_descend.{u,0,v}
  refine h (ULift.{v} Y) (TargetLift Q) (targetLift_borel mQ) (targetLift_invariant iQ)
    (fun x hx=>hQ x ?_)
  rw [targetLift_section] at hx
  have ht := hx.preimage_of_isOpenMap e.symm.continuous e.symm.isOpenMap
  convert ht using 1
  ext y
  change (y∈fieldSection Q x) ↔ (e (e.symm y)∈fieldSection Q x)
  rw [e.apply_symm_apply]

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.ChoiceM.zeroUniverse
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.ChoiceC.zeroUniverse


namespace InvariantsUniversality.MarkedFreeze.CanonicalCompactRead
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped ENNReal Topology

universe u v

/-- Ordinary selection for positive sections of an arbitrary fixed
probability on an arbitrary standard Borel target. The Cantor coding
only chooses a compact approximation, not an invariant representative. -/
theorem exists_borel_selection_of_positive_sections {X : Type u} {Y : Type v}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    {P : Set (X×Y)} (hP : MeasurableSet P) (hPos : ∀ x,0 < μ (Prod.mk x ⁻¹' P)) :
    ∃ f : X→Y,Measurable f ∧ ∀ x,(x,f x)∈P := by
  let := upgradeStandardBorel X
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  let : BorelSpace Cantor := inferInstanceAs (BorelSpace (ℕ→Bool))
  obtain ⟨e,me,he⟩ : ∃ e : Y→Cantor,Measurable e ∧ Injective e :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  let j : X×Y→X×Cantor := Prod.map id e
  have hj : MeasurableEmbedding j := MeasurableEmbedding.id.prodMap (me.measurableEmbedding he)
  let Q : Set (X×Cantor) := j '' P
  have hQ : MeasurableSet Q := hj.measurableSet_image' hP
  let ν := μ.map e
  let : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let : ν.InnerRegularCompactLTTop :=
    MeasureTheory.instInnerRegularCompactLTTopOfIsCompletelyPseudoMetrizableSpace ν
  let : ν.OuterRegular := inferInstance
  have hQPos (x : X) : 0 < ν (Prod.mk x ⁻¹' Q) := by
    unfold ν
    have mSec : MeasurableSet (Prod.mk x ⁻¹' Q) := hQ.preimage measurable_prodMk_left
    rw [Measure.map_apply me mSec]
    have heq : e ⁻¹' (Prod.mk x ⁻¹' Q) = Prod.mk x ⁻¹' P := by
      ext y
      change j (x,y) ∈ j '' P ↔ (x,y) ∈ P
      rw [hj.injective.mem_set_image]
    rw [heq]
    exact hPos x
  obtain ⟨K,hK,hKQ,hKC,hKPos⟩ :=
    HyperfiniteFlips.exists_borel_positive_closed_subsections (μ:=ν) hQ hQPos
  obtain ⟨s,sc,ss⟩ := exists_separating_real_observables (Y:=Cantor)
  have hkk (x : X) : IsCompact (sec K x) := (hKC x).isCompact
  let G : Set (X×Y) := j ⁻¹' canonicalGraph s K
  have hG : MeasurableSet G := (MeasurableSet.iInter
    fun n=>(stage_borel sc hK hkk n).1).preimage hj.measurable
  have hSub : G⊆P := by
    intro p hp
    have h := hKQ (canonicalGraph_subset s K hp)
    exact hj.injective.mem_set_image.mp h
  have hCnt (x : X) : {y | (x,y)∈G}.Countable :=
    (canonicalGraph_countable ss (D:=K) x).preimage he
  have hNE (x : X) : ∃ y, (x,y)∈G := by
    have hn : (sec K x).Nonempty := by
      by_contra hz
      have heq := Set.not_nonempty_iff_eq_empty.mp hz
      have hp := hKPos x
      change 0 < ν (sec K x) at hp
      rw [heq,measure_empty] at hp
      exact lt_irrefl 0 hp
    obtain ⟨y,hy⟩ := canonicalGraph_nonempty sc hK hkk hn
    obtain ⟨p,hp,hpy⟩ := hKQ (canonicalGraph_subset s K hy)
    have hxp := congrArg Prod.fst hpy
    change p.1=x at hxp
    have hyp := congrArg Prod.snd hpy
    change e p.2=y at hyp
    refine ⟨p.2,?_⟩
    change (x,e p.2)∈canonicalGraph s K
    rwa [hyp]
  obtain ⟨f,hf,hE⟩ := LusinNovikov.exists_total_borel_enumerator hG hCnt hNE
  refine ⟨f 0,hf 0,fun x=>hSub ((hE x _).mpr ⟨0,rfl⟩)⟩

end InvariantsUniversality.MarkedFreeze.CanonicalCompactRead

#print axioms InvariantsUniversality.MarkedFreeze.CanonicalCompactRead.exists_borel_selection_of_positive_sections


open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology

namespace InvariantsUniversality.MarkedFreeze.CategoryFieldRead

universe u v
variable {X : Type u} {Y : Type v}
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

structure OpenCode (U : ℕ→Set Y) where
  permit : ℕ→Set X
  measurable_permit : ∀ j,MeasurableSet (permit j)

namespace OpenCode

variable {U : ℕ→Set Y}
def value (C : OpenCode (X:=X) U) (x : X) : Set Y :=
  ⋃ j ∈ {j | x∈C.permit j}, U j

omit [TopologicalSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem mem_value (C : OpenCode (X:=X) U) (x : X) (y : Y) :
    y∈C.value x ↔ ∃ j, x∈C.permit j ∧ y∈U j := by simp [value]

omit [TopologicalSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem value_open (C : OpenCode (X:=X) U) (oU : ∀ j,IsOpen (U j)) (x : X) :
    IsOpen (C.value x) := isOpen_iUnion fun j=>isOpen_iUnion fun _=>oU j

def empty : OpenCode (X:=X) U := ⟨fun _=>∅,fun _=>MeasurableSet.empty⟩
def whole : OpenCode (X:=X) U := ⟨fun _=>univ,fun _=>MeasurableSet.univ⟩

omit [TopologicalSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem whole_value (basis : IsTopologicalBasis (range U)) (x : X) :
    (whole (X:=X) (U:=U)).value x = univ := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨_,⟨i,rfl⟩,hi,_⟩ := basis.exists_subset_of_mem_open (mem_univ y) isOpen_univ
  exact (mem_value _ _ _).mpr ⟨i,mem_univ _,hi⟩

def union (C D : OpenCode (X:=X) U) : OpenCode (X:=X) U :=
  ⟨fun j=>C.permit j ∪ D.permit j,fun j=>(C.measurable_permit j).union (D.measurable_permit j)⟩

omit [TopologicalSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem union_value (C D : OpenCode (X:=X) U) (x : X) :
    (C.union D).value x = C.value x ∪ D.value x := by
  ext y
  simp only [mem_value,union,mem_union]
  constructor
  · rintro ⟨j,(hj|hj),hy⟩
    · exact Or.inl ⟨j,hj,hy⟩
    · exact Or.inr ⟨j,hj,hy⟩
  · rintro (⟨j,hj,hy⟩|⟨j,hj,hy⟩)
    · exact ⟨j,Or.inl hj,hy⟩
    · exact ⟨j,Or.inr hj,hy⟩

def iUnion (C : ℕ→OpenCode (X:=X) U) : OpenCode (X:=X) U :=
  ⟨fun j=>⋃ n,(C n).permit j,fun j=>MeasurableSet.iUnion fun n=>(C n).measurable_permit j⟩

omit [TopologicalSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem iUnion_value (C : ℕ→OpenCode (X:=X) U) (x : X) :
    (iUnion C).value x = ⋃ n,(C n).value x := by
  ext y
  simp only [mem_value,iUnion,mem_iUnion]
  constructor
  · rintro ⟨j,⟨n,hn⟩,hy⟩
    exact ⟨n,j,hn,hy⟩
  · rintro ⟨n,j,hn,hy⟩
    exact ⟨j,⟨n,hn⟩,hy⟩

def openComplement (C : OpenCode (X:=X) U) : OpenCode (X:=X) U where
  permit j := {x | ∀ i, x∈C.permit i → Disjoint (U j) (U i)}
  measurable_permit j := by
    let B (i : ℕ) : Set X := if Disjoint (U j) (U i) then univ else (C.permit i)ᶜ
    have he : {x | ∀ i,x∈C.permit i → Disjoint (U j) (U i)} = ⋂ i,B i := by
      ext x
      simp only [mem_ofPred_eq,mem_iInter]
      apply forall_congr'
      intro i
      by_cases h : Disjoint (U j) (U i) <;> simp [B,h]
    rw [he]
    exact MeasurableSet.iInter fun i=>by
      by_cases h : Disjoint (U j) (U i)
      · simp [B,h]
      · simpa [B,h] using (C.measurable_permit i).compl

omit [TopologicalSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem openComplement_value (C : OpenCode (X:=X) U) (basis : IsTopologicalBasis (range U))
    (oU : ∀ j,IsOpen (U j)) (x : X) :
    C.openComplement.value x = interior (C.value x)ᶜ := by
  ext y
  constructor
  · intro h
    obtain ⟨j,hj,hy⟩ := (mem_value _ _ _).mp h
    refine interior_maximal ?_ (oU j) hy
    intro z hz hz'
    obtain ⟨i,hi,hzi⟩ := (mem_value _ _ _).mp hz'
    exact Set.disjoint_left.mp (hj i hi) hz hzi
  · intro hy
    obtain ⟨_,⟨j,rfl⟩,hjy,hj⟩ := basis.exists_subset_of_mem_open hy isOpen_interior
    refine (mem_value _ _ _).mpr ⟨j,?_,hjy⟩
    intro i hi
    rw [Set.disjoint_left]
    intro z hz hzi
    exact interior_subset (hj hz) ((mem_value _ _ _).mpr ⟨i,hi,hzi⟩)

omit [TopologicalSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem union_openComplement_dense (C : OpenCode (X:=X) U)
    (basis : IsTopologicalBasis (range U)) (oU : ∀ j,IsOpen (U j)) (x : X) :
    Dense ((C.union C.openComplement).value x) := by
  rw [union_value,openComplement_value C basis oU]
  refine dense_iff_inter_open.mpr fun V ho hn=>?_ 
  by_cases h : (V∩C.value x).Nonempty
  · obtain ⟨y,hy,hc⟩ := h
    exact ⟨y,hy,Or.inl hc⟩
  · obtain ⟨y,hy⟩ := hn
    have hV : V ⊆ (C.value x)ᶜ := fun z hz hz'=>h ⟨z,hz,hz'⟩
    exact ⟨y,hy,Or.inr (interior_maximal hV ho hy)⟩

def fromProductOpen (P : Set (X×Y)) : OpenCode (X:=X) U where
  permit j := {x | ∃ V : Set X, IsOpen V ∧ x∈V ∧ V×ˢ U j ⊆ P}
  measurable_permit j := by
    apply IsOpen.measurableSet
    refine isOpen_iff_forall_mem_open.mpr fun x hx=>?_
    obtain ⟨V,hV,hx,hsub⟩ := hx
    exact ⟨V,fun z hz=>⟨V,hV,hz,hsub⟩,hV,hx⟩

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem fromProductOpen_value {P : Set (X×Y)} (oP : IsOpen P)
    (basis : IsTopologicalBasis (range U)) (x : X) :
    (fromProductOpen (U:=U) P).value x = Prod.mk x ⁻¹' P := by
  ext y
  constructor
  · intro hy
    obtain ⟨j,⟨V,_,hx,hsub⟩,hjy⟩ := (mem_value _ _ _).mp hy
    exact hsub ⟨hx,hjy⟩
  · intro hp
    obtain ⟨V,W,hV,hW,hx,hy,hw⟩ := isOpen_prod_iff.mp oP x y hp
    obtain ⟨_,⟨j,rfl⟩,hjy,hsub⟩ := basis.exists_subset_of_mem_open hy hW
    exact (mem_value _ _ _).mpr ⟨j,⟨V,hV,hx,fun _ h=>hw ⟨h.1,hsub h.2⟩⟩,hjy⟩

end OpenCode

omit [BorelSpace Y] in
theorem actual_borel_field_open_dense_approximation [BorelSpace (X×Y)]
    {U : ℕ→Set Y} (basis : IsTopologicalBasis (range U)) (oU : ∀ j,IsOpen (U j))
    {P : Set (X×Y)} (mP : MeasurableSet P) :
    ∃ O : OpenCode (X:=X) U, ∃ D : ℕ→OpenCode (X:=X) U,
       (∀ n x,Dense ((D n).value x)) ∧
       ∀ x y,(∀ n, y∈(D n).value x) → ((x,y)∈P ↔ y∈O.value x) := by
  induction P,mP using MeasurableSet.induction_on_open with
  | isOpen P oP =>
      refine ⟨OpenCode.fromProductOpen P,fun _=>OpenCode.whole,fun _ x=>?_ ,?_⟩
      · rw [OpenCode.whole_value basis]
        exact dense_univ
      · intro x y _
        rw [OpenCode.fromProductOpen_value oP basis]
        rfl
  | compl P _ h =>
      obtain ⟨O,D,hD,h⟩ := h
      let W : ℕ→OpenCode (X:=X) U
        | 0 => O.union O.openComplement
        | n+1 => D n
      refine ⟨O.openComplement,W,?_ ,?_⟩
      · intro n x
        cases n with
        | zero => exact O.union_openComplement_dense basis oU x
        | succ n => exact hD n x
      · intro x y hy
        have he := h x y (fun n=>hy (n+1))
        have hw := hy 0
        change y∈(O.union O.openComplement).value x at hw
        rw [OpenCode.union_value] at hw
        change ¬ (x,y)∈P ↔ y∈O.openComplement.value x
        rw [he]
        constructor
        · exact hw.resolve_left
        · intro hp hp'
          rw [O.openComplement_value basis oU] at hp
          exact interior_subset hp hp'
  | iUnion P _ _ h =>
      choose O D hD h using h
      let W (n : ℕ) := D n.unpair.1 n.unpair.2
      refine ⟨OpenCode.iUnion O,W,(fun n=>hD n.unpair.1 n.unpair.2),?_⟩
      intro x y hy
      have hn (i j : ℕ) : y∈(D i j).value x := by simpa [W] using hy (Nat.pair i j)
      rw [OpenCode.iUnion_value]
      simp only [mem_iUnion]
      exact exists_congr fun i=>h i x y (hn i)

end InvariantsUniversality.MarkedFreeze.CategoryFieldRead

#print axioms InvariantsUniversality.MarkedFreeze.CategoryFieldRead.actual_borel_field_open_dense_approximation

namespace InvariantsUniversality.MarkedFreeze.CategoryFieldRead
open Set Function Filter Topology TopologicalSpace MeasureTheory
open Metric
open scoped Topology
noncomputable section

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable [BorelSpace (X×Y)]

theorem exists_borel_selection_of_nonmeager_sections [Nonempty Y]
    {P : Set (X×Y)} (mP : MeasurableSet P) (hP : ∀ x,¬ IsMeagre (Prod.mk x ⁻¹' P)) :
    ∃ f : X→Y, Measurable f ∧ ∀ x,(x,f x)∈P := by
  classical
  let := upgradeIsCompletelyMetrizable Y
  obtain ⟨B,hBc,_,hBB⟩ := exists_countable_basis Y
  let : Countable B := hBc.to_subtype
  have hb : Nonempty B := by
    obtain ⟨V,hV,_,_⟩ := hBB.exists_subset_of_mem_open (mem_univ (Classical.arbitrary Y)) isOpen_univ
    exact ⟨⟨V,hV⟩⟩
  let : Nonempty B := hb
  obtain ⟨e,he⟩ := exists_surjective_nat B
  let U (j : ℕ) := (e j).val
  have hbU : IsTopologicalBasis (range U) := by
    have heq : range U = B := (he.range_comp (Subtype.val : B→Set Y)).trans Subtype.range_coe
    exact heq.symm ▸ hBB
  have oU (j : ℕ) : IsOpen (U j) := hbU.isOpen (mem_range_self j)
  obtain ⟨O,D,hD,h⟩ := actual_borel_field_open_dense_approximation hbU oU mP
  have hO (x : X) : (O.value x).Nonempty := by
    by_contra hEmpty
    apply hP x
    have hd (n : ℕ) : IsMeagre ((D n).value x)ᶜ :=
      (by simpa [IsMeagre] using residual_of_dense_open ((D n).value_open oU x) (hD n x))
    apply (isMeagre_iUnion hd).mono
    intro y hy
    apply mem_iUnion.mpr
    by_contra! hy'
    exact hEmpty ⟨y,(h x y (fun n=>not_not.mp (hy' n))).mp hy⟩
  have hStart (x : X) : ∃ j,x∈O.permit j ∧ (U j).Nonempty := by
    obtain ⟨y,hy⟩ := hO x
    obtain ⟨j,hj,hjy⟩ := (OpenCode.mem_value O x y).mp hy
    exact ⟨j,hj,⟨y,hjy⟩⟩
  let Start (x : X) := Nat.find (hStart x)
  have mStart : Measurable Start := measurable_find hStart fun j=>
    ((measurableSet_setOfPred.mp (O.measurable_permit j)).and measurable_const).setOf
  let δ (n : ℕ) : ℝ := (1/2:ℝ)^n
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let Good (n : ℕ) (x : X) (i j : ℕ) : Prop :=
    (U j).Nonempty ∧ closure (U j)⊆U i ∧
      (∃ c : Y,U j⊆ball c (δ n/2)) ∧
      ∃ k, x∈(D n).permit k ∧ closure (U j)⊆U k
  have mGood (n i j : ℕ) : MeasurableSet {x | Good n x i j} := by
    have hmem (k : ℕ) : Measurable (fun x : X=>x∈(D n).permit k ∧ closure (U j)⊆U k) :=
      (measurableSet_setOfPred.mp ((D n).measurable_permit k)).and measurable_const
    exact (measurable_const.and (measurable_const.and
      (measurable_const.and (Measurable.exists hmem)))).setOf
  have hStep (n : ℕ) (x : X) (i : ℕ) (hne : (U i).Nonempty) : ∃ j,Good n x i j := by
    obtain ⟨c,hc,hci⟩ := (hD n x).exists_mem_open (oU i) hne
    obtain ⟨k,hk,hck⟩ := (OpenCode.mem_value (D n) x c).mp hc
    obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp (((oU i).inter (oU k)).mem_nhds ⟨hci,hck⟩)
    let a := min (r/2) (δ n/2)
    have hap : 0 < a := lt_min (half_pos hr) (half_pos (hδ n))
    have hac : a < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    obtain ⟨_,⟨j,rfl⟩,hj,hsub⟩ := hbU.exists_subset_of_mem_open
      (mem_ball_self hap) isOpen_ball
    have hClosure : closure (U j) ⊆ U i ∩ U k :=
      (closure_mono hsub).trans (closure_ball_subset_closedBall.trans
        ((closedBall_subset_ball hac).trans hrsub))
    exact ⟨j,⟨c,hj⟩,hClosure.trans inter_subset_left,
      ⟨c,hsub.trans (ball_subset_ball (min_le_right _ _))⟩,
      ⟨k,hk,hClosure.trans inter_subset_right⟩⟩
  let I : ℕ → X → {j : ℕ // (U j).Nonempty} := Nat.rec
    (fun x=>⟨Start x,(Nat.find_spec (hStart x)).2⟩)
    (fun n prev x=>let hit := hStep n x (prev x).val (prev x).property
      ⟨Nat.find hit,(Nat.find_spec hit).1⟩)
  have hGood (n : ℕ) (x : X) : Good n x (I n x).val (I (n+1) x).val := Nat.find_spec _
  have hIB (n : ℕ) : Measurable (fun x => (I n x).val) := by
    induction n with
    | zero => exact mStart
    | succ n ih =>
      refine measurable_find (fun x=>hStep n x (I n x).val (I n x).property) fun j=>?_
      have heq : {x | Good n x (I n x).val j} =
        ⋃ i : ℕ,{x | (I n x).val=i} ∩ {x | Good n x i j} := by
        ext x
        simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
        constructor
        · exact fun h=>⟨_,rfl,h⟩
        · rintro ⟨i,hi,hh⟩
          rwa [hi]
      rw [heq]
      exact MeasurableSet.iUnion fun i=>(measurableSet_eq_fun ih measurable_const).inter (mGood n i j)
  let center (j : {j : ℕ // (U j).Nonempty}) : Y := j.property.choose
  let a (n : ℕ) (x : X) : Y := center (I n x)
  have hA (n : ℕ) (x : X) : a n x∈U (I n x).val := (I n x).property.choose_spec
  have mA (n : ℕ) : Measurable (a n) := by
    have hI : Measurable (I n) := (hIB n).subtype_mk
    exact (measurable_of_countable center).comp hI
  have hAnti (x : X) : Antitone (fun n => U (I n x).val) :=
    antitone_nat_of_succ_le fun n=>subset_closure.trans (hGood n x).2.1
  have hLimit (x : X) : ∃ y : Y,Tendsto (fun n=>a n x) atTop (𝓝 y) := by
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr (fun ε hε=>?_ )
    obtain ⟨p,hp⟩ := exists_pow_lt_of_lt_one hε (show (1/2:ℝ)<1 by norm_num)
    refine ⟨p+1,fun n hn m hm=>?_ ⟩
    obtain ⟨c,hc⟩ := (hGood p x).2.2.1
    have hn' : dist (a n x) c < δ p/2 := hc (hAnti x hn (hA n x))
    have hm' : dist (a m x) c < δ p/2 := hc (hAnti x hm (hA m x))
    have hdist := dist_triangle (a n x) c (a m x)
    rw [dist_comm c (a m x)] at hdist
    change δ p < ε at hp
    linarith
  choose f hf using hLimit
  have mF := measurable_of_tendsto_metrizable mA (tendsto_pi_nhds.mpr hf)
  refine ⟨f,mF,fun x=>?_⟩
  have hClose (n : ℕ) : f x∈closure (U (I n x).val) :=
    isClosed_closure.mem_of_tendsto (hf x)
      (eventually_ge_atTop n |>.mono fun j hj=>subset_closure (hAnti x hj (hA j x)))
  have hDense (n : ℕ) : f x∈(D n).value x := by
    obtain ⟨k,hk,hsub⟩ := (hGood n x).2.2.2
    exact (OpenCode.mem_value _ _ _).mpr ⟨k,hk,hsub (hClose (n+1))⟩
  apply (h x (f x) hDense).mpr
  have hh : f x∈U (I 0 x).val := (hGood 0 x).2.1 (hClose 1)
  exact (OpenCode.mem_value _ _ _).mpr ⟨(I 0 x).val,(Nat.find_spec (hStart x)).1,hh⟩

end
end InvariantsUniversality.MarkedFreeze.CategoryFieldRead

#print axioms InvariantsUniversality.MarkedFreeze.CategoryFieldRead.exists_borel_selection_of_nonmeager_sections

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Topology

universe u v w
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
variable {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y]
variable {E : X→X→Prop}

theorem essentiallyCountable_choice_of_uniformizer
    (hEC : EssentiallyCountable.{u,w} E) (large : Set Y→Prop) (hUniv : large univ)
    (mLarge : ∀ (W : Type w) [MeasurableSpace W] [StandardBorelSpace W]
      (Q : Set (W×Y)),MeasurableSet Q → MeasurableSet {w | large (fieldSection Q w)})
    (chooseLarge : ∀ (W : Type w) [MeasurableSpace W] [StandardBorelSpace W]
      (Q : Set (W×Y)),MeasurableSet Q → (∀ w,large (fieldSection Q w)) →
      ∃ f : W→Y, Measurable f ∧ ∀ w,(w,f w)∈Q)
    {P : Set (X×Y)} (hP : MeasurableSet P) (hInv : SectionInvariant E P)
    (hLarge : ∀ x,large (fieldSection P x)) : HasCountableChoice E P := by
  classical
  obtain ⟨W,mW,stdW,F,hF,cF,e,me,he⟩ := hEC
  let : MeasurableSpace W := mW
  let : StandardBorelSpace W := stdW
  let := upgradeStandardBorel W
  let := upgradeStandardBorel Y
  let R : Set (X×(W×Y)) := {p | F (e p.1) p.2.1}
  have mR : MeasurableSet R := hF.preimage
    ((me.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  let D : Set (X×(W×Y)) := (fun p : X×(W×Y)=>(p.1,p.2.2)) ⁻¹' P
  have mD : MeasurableSet D := hP.preimage (measurable_fst.prodMk
    (measurable_snd.comp measurable_snd))
  let A : Set (W×Y) := Prod.snd '' (R∩D)
  let B : Set (W×Y) := Prod.snd '' (R∩Dᶜ)
  have aA : AnalyticSet A := (mR.inter mD).analyticSet_image measurable_snd
  have aB : AnalyticSet B := (mR.inter mD.compl).analyticSet_image measurable_snd
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro ⟨w,y⟩ ⟨⟨x,w',y'⟩,ha,ha'⟩ ⟨⟨z,w'',y''⟩,hb,hb'⟩
    have hWa : w'=w := congrArg Prod.fst ha'
    have hYa : y'=y := congrArg Prod.snd ha'
    have hWb : w''=w := congrArg Prod.fst hb'
    have hYb : y''=y := congrArg Prod.snd hb'
    have hWa' : F (e x) w := hWa ▸ ha.1
    have hWb' : F (e z) w := hWb ▸ hb.1
    have hxz : E x z := (he x z).mpr (F.trans hWa' (F.symm hWb'))
    have hx : y∈fieldSection P x := hYa ▸ ha.2
    have hz : y∈fieldSection P z := hInv x z hxz ▸ hx
    exact hb.2 (hYb.symm ▸ hz)
  obtain ⟨S,hAS,hSB,hS⟩ := aA.measurablySeparable aB hAB
  have hSecEq (x : X) (w : W) (h : F (e x) w) :
      fieldSection S w = fieldSection P x := by
    ext y
    constructor
    · intro hy
      by_contra hp
      exact Set.disjoint_left.mp hSB.symm hy ⟨(x,w,y),⟨h,hp⟩,rfl⟩
    · exact fun hp=>hAS ⟨(x,w,y),⟨h,hp⟩,rfl⟩
  let L : Set W := {w | large (fieldSection S w)}
  have mL : MeasurableSet L := mLarge W S hS
  let Q : Set (W×Y) := S ∪ Lᶜ×ˢ univ
  have mQ : MeasurableSet Q := hS.union (mL.compl.prod MeasurableSet.univ)
  have hSq (w : W) (h : w∈L) : fieldSection Q w = fieldSection S w := by
    ext y
    change (w,y)∈S ∨ (w∉L ∧ y∈univ) ↔ (w,y)∈S
    simp [h]
  have hQ (w : W) : large (fieldSection Q w) := by
    by_cases hw : w∈L
    · rwa [hSq w hw]
    · have heq : fieldSection Q w = univ := Set.eq_univ_of_forall fun y=>Or.inr ⟨hw,mem_univ y⟩
      rwa [heq]
  obtain ⟨g,hg,hgQ⟩ := chooseLarge W Q mQ hQ
  obtain ⟨r,hr,hR⟩ := LusinNovikov.exists_total_borel_enumerator hF cF (fun w=>⟨w,F.refl w⟩)
  let f (x : X) (n : ℕ) := g (r n (e x))
  refine ⟨f,measurable_pi_iff.mpr (fun n=>hg.comp ((hr n).comp me)),?_ ,?_⟩
  · intro x n
    let w := r n (e x)
    have hw : F (e x) w := (hR _ _).mpr ⟨n,rfl⟩
    have heq := hSecEq x w hw
    have hL : w ∈ L := by
      change large (fieldSection S w)
      rw [heq]
      exact hLarge x
    have hh : g w∈fieldSection Q w := hgQ w
    rwa [hSq w hL,heq] at hh
  · intro x x' h
    have hxx' := (he x x').mp h
    have hTransport (n : ℕ) : ∃ m,r m (e x')=r n (e x) :=
      (hR _ _).mp (F.trans (F.symm hxx') ((hR _ _).mpr ⟨n,rfl⟩))
    have hTransport' (n : ℕ) : ∃ m,r m (e x)=r n (e x') :=
      (hR _ _).mp (F.trans hxx' ((hR _ _).mpr ⟨n,rfl⟩))
    ext y
    constructor
    · rintro ⟨n,rfl⟩
      obtain ⟨m,hm⟩ := hTransport n
      exact ⟨m,congrArg g hm⟩
    · rintro ⟨n,rfl⟩
      obtain ⟨m,hm⟩ := hTransport' n
      exact ⟨m,congrArg g hm⟩

end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.essentiallyCountable_choice_of_uniformizer


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal

universe u v w
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
variable {E : X→X→Prop}

theorem essentiallyCountable_implies_choiceM (hEC : EssentiallyCountable.{u,w} E) :
    ChoiceM.{u,v} E := by
  intro Y _ _ μ _ P hP hI hPos
  exact essentiallyCountable_choice_of_uniformizer hEC (fun S=>0<μ S) (by simp)
    (fun W _ _ Q hQ=>measurableSet_lt measurable_const (measurable_measure_prodMk_left hQ))
    (fun W _ _ Q hQ hPos'=>CanonicalCompactRead.exists_borel_selection_of_positive_sections μ hQ hPos')
    hP hI hPos

theorem essentiallyCountable_implies_choiceC [Nonempty X]
    (hEC : EssentiallyCountable.{u,w} E) : ChoiceC.{u,v} E := by
  intro Y _ _ _ _ P hP hI hLarge
  let : Nonempty Y :=
    ⟨(nonempty_of_not_isMeagre (hLarge (Classical.arbitrary X))).choose⟩
  have hU : ¬IsMeagre (univ : Set Y) := not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  refine essentiallyCountable_choice_of_uniformizer hEC (fun S : Set Y=>¬IsMeagre S) hU ?_ ?_ hP hI hLarge
  · intro W _ _ Q hQ
    let := upgradeStandardBorel W
    simpa only [BorelCategory.largeParameters,BorelCategory.Section,fieldSection,inter_univ] using
      (BorelCategory.measurableSet_largeParameters hQ (isOpen_univ : IsOpen (univ : Set Y)))
  · intro W _ _ Q hQ hQL
    let := upgradeStandardBorel W
    exact CategoryFieldRead.exists_borel_selection_of_nonmeager_sections hQ hQL

end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.essentiallyCountable_implies_choiceM
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.essentiallyCountable_implies_choiceC


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open Submeasure (RawSubmeasure)
open scoped Classical Topology ENNReal BigOperators
noncomputable section


theorem rawExh_of_subset_mask (P : RawSubmeasure) (A : Set ℕ) {B : Set ℕ}
    (hB : P.Exh B) (h : A⊆B) : P.Exh A := by
  intro ε hε
  obtain ⟨n,hn⟩ := hB ε hε
  exact ⟨n,(P.mono (inter_subset_inter_left _ h)).trans_lt hn⟩

theorem rawMass_biUnion_finset {I : Type*} (P : RawSubmeasure) (t : Finset I) (F : I→Set ℕ) :
    P.mass (⋃ i∈t,F i) ≤ ∑ i∈t,P.mass (F i) := by
  induction t using Finset.induction_on with
  | empty => simp [P.empty]
  | insert i t hi ih =>
    have e : (⋃ j∈insert i t,F j)=F i∪(⋃ j∈t,F j) := by
      ext x
      simp only [mem_iUnion,Finset.mem_insert,mem_union]
      constructor
      · rintro ⟨j,hj,hx⟩
        rcases hj with rfl|hj
        · exact Or.inl hx
        · exact Or.inr ⟨j,hj,hx⟩
      · rintro (hx|⟨j,hj,hx⟩)
        · exact ⟨i,Or.inl rfl,hx⟩
        · exact ⟨j,Or.inr hj,hx⟩
    rw [e,Finset.sum_insert hi]
    exact (P.subadd _ _).trans (add_le_add le_rfl ih)

theorem rawExh_iUnion_of_dyadic_cost {P : RawSubmeasure} {A : ℕ→Set ℕ}
    (hA : ∀ k,P.Exh (A k))
    (hMass : ∀ k,P.mass (A k) ≤ ENNReal.ofReal (Solecki.dyadic (k+1))) :
    P.Exh (⋃ k,A k) := by
  intro ε hε
  have hhalf : 0<ε/2 := by positivity
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hhalf (show (1/2:ℝ)<1 by norm_num)
  obtain ⟨m,hm⟩ := Solecki.rawExh_firstSets P A hA N (ε/2) hhalf
  let V : Set ℕ := ⋃ i : ℕ,A (i+N)
  have hV : P.mass V ≤ ENNReal.ofReal (Solecki.dyadic N) :=
    (Solecki.mass_iUnion P (fun i=>A (i+N))).trans
      ((ENNReal.tsum_le_tsum fun i=>hMass (i+N)).trans_eq (Solecki.dyadic_tsum_offset N))
  have hsubset : (⋃ k,A k)∩Ici m ⊆ (Solecki.firstSets A N∩Ici m)∪V := by
    rintro x ⟨hx,hxm⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    by_cases hlt : i<N
    · exact Or.inl ⟨mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hlt,hi⟩⟩,hxm⟩
    · exact Or.inr (mem_iUnion.mpr ⟨i-N,by rwa [Nat.sub_add_cancel (Nat.le_of_not_gt hlt)]⟩)
  have hb : P.mass V < ENNReal.ofReal (ε/2) :=
    hV.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hhalf).mpr hN)
  have hh := ENNReal.add_lt_add hm hb
  rw [← ENNReal.ofReal_add hhalf.le hhalf.le,add_halves] at hh
  exact ⟨m,((P.mono hsubset).trans (P.subadd _ _)).trans_lt hh⟩

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace
open Submeasure
open scoped Classical Topology BigOperators
noncomputable section

def DomWeight (M : ExhaustionMass) (w : ℕ→ℝ) : Prop :=
  (∀ i,0≤w i) ∧ ∀ A : Finset ℕ, (∑ i∈A,w i)≤M.mass (A : Set ℕ)

structure PositiveTailWeights (M : ExhaustionMass) where
  η : ℝ
  hη : 0<η
  cells : ℕ→Finset ℕ
  later : ∀ n i, i∈cells n → n ≤ i
  weight : ℕ→ℕ→ℝ
  dom : ∀ n,DomWeight M (weight n)
  lower : ∀ n,η ≤ ∑ i∈cells n,weight n i

def PositiveTailWeights.total {M : ExhaustionMass} (W : PositiveTailWeights M) (n : ℕ) : ℝ :=
  ∑ i∈W.cells n,W.weight n i

theorem PositiveTailWeights.total_pos {M : ExhaustionMass} (W : PositiveTailWeights M) (n : ℕ) :
    0<W.total n := W.hη.trans_le (W.lower n)

def PositiveTailWeights.eval {M : ExhaustionMass} (W : PositiveTailWeights M) (n : ℕ) (A : Set ℕ) : ℝ :=
  (∑ i∈(W.cells n).filter (·∈A),W.weight n i) / W.total n

theorem PositiveTailWeights.eval_nonneg {M : ExhaustionMass} (W : PositiveTailWeights M)
    (n : ℕ) (A : Set ℕ) : 0≤W.eval n A :=
  div_nonneg (Finset.sum_nonneg fun i _=>(W.dom n).1 i) (W.total_pos n).le

theorem PositiveTailWeights.eval_univ {M : ExhaustionMass} (W : PositiveTailWeights M) (n : ℕ) :
    W.eval n univ=1 := by
  simp only [PositiveTailWeights.eval,mem_univ,Finset.filter_true]
  exact div_self (W.total_pos n).ne'

theorem PositiveTailWeights.eval_decay {M : ExhaustionMass} (W : PositiveTailWeights M)
    {A : Set ℕ} (hA : M.Exh A) : Tendsto (fun n=>W.eval n A) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := hA (ε*W.η) (mul_pos hε W.hη)
  refine ⟨N,fun n hn=>?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (W.eval_nonneg n A)]
  let F := (W.cells n).filter (·∈A)
  have hF : (F : Set ℕ) ⊆ A∩Ici N := fun i hi=>
    ⟨(Finset.mem_filter.mp hi).2,hn.trans (W.later n i (Finset.mem_filter.mp hi).1)⟩
  have hDom := ((W.dom n).2 F).trans (M.mono hF)
  change (∑ i∈F,W.weight n i)/W.total n<ε
  apply (div_lt_iff₀ (W.total_pos n)).mpr
  exact (hDom.trans_lt hN).trans_le (mul_le_mul_of_nonneg_left (W.lower n) hε.le)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.PositiveTailWeights.eval_decay

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open Submeasure
open scoped Classical Topology ENNReal BigOperators
noncomputable section

/-- The second branch of the weight test can be stated without
introducing a supremum of dominated measures on all subsets. -/
def NoLargeDomTail (M : ExhaustionMass) : Prop :=
  ∀ δ : ℝ,0<δ→∃ N : ℕ,∀ F : Finset ℕ,(∀ i∈F,N ≤ i)→
    ∀ w : ℕ→ℝ,DomWeight M w → (∑ i∈F,w i)≤δ

theorem positiveTailWeights_or_noLargeDomTail (M : ExhaustionMass) :
    Nonempty (PositiveTailWeights M) ∨ NoLargeDomTail M := by
  by_cases h : NoLargeDomTail M
  · exact Or.inr h
  · left
    change ¬ (∀ δ : ℝ,0<δ→∃ N : ℕ,∀ F : Finset ℕ,(∀ i∈F,N ≤ i)→
      ∀ w : ℕ→ℝ,DomWeight M w → (∑ i∈F,w i)≤δ) at h
    push Not at h
    obtain ⟨δ,hδ,h⟩ := h
    choose F hF w hw hmass using h
    exact ⟨⟨δ,hδ,F,hF,w,hw,fun i=>(hmass i).le⟩⟩

def realMass_asRaw (M : ExhaustionMass) : RawSubmeasure where
  mass A := ENNReal.ofReal (M.mass A)
  empty := by rw [M.empty,ENNReal.ofReal_zero]
  mono := by
    intro S T h
    exact ENNReal.ofReal_le_ofReal (M.mono h)
  subadd S T := (ENNReal.ofReal_le_ofReal (M.subadd _ _)).trans_eq
    (ENNReal.ofReal_add (M.nonneg S) (M.nonneg T))
  lower S c h := by
    by_cases hc : c=⊤
    · simp [hc]
    · have hh (n : ℕ) : M.mass (S∩Iio n)≤c.toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hc).mp (h n)
      exact (ENNReal.ofReal_le_iff_le_toReal hc).mpr (M.lower _ _ hh)

theorem realMass_asRaw_exh (M : ExhaustionMass) (A : Set ℕ) : (realMass_asRaw M).Exh A ↔ M.Exh A := by
  constructor
  · intro h ε hε
    obtain ⟨n,hn⟩ := h ε hε
    change ENNReal.ofReal (M.mass (A∩Ici n)) < ENNReal.ofReal ε at hn
    exact ⟨n,(ENNReal.ofReal_lt_ofReal_iff hε).mp hn⟩
  · intro h ε hε
    obtain ⟨n,hn⟩ := h ε hε
    refine ⟨n,?_⟩
    change ENNReal.ofReal (M.mass (A∩Ici n)) < ENNReal.ofReal ε
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hn

def cheapBudget (k : ℕ) : ℝ := Solecki.dyadic (k+1) / (k+1 : ℝ)

theorem cheapBudget_pos (k : ℕ) : 0<cheapBudget k := by
  exact div_pos (Solecki.dyadic_pos _) (by positivity)

structure LowDomBlockBank (M : ExhaustionMass) where
  η : ℝ
  hη : 0<η
  F : ℕ→Finset ℕ
  alllate : ∀ (k i : ℕ), i ∈ F k → k ≤ i
  separated : Pairwise fun i j=>Disjoint (F i) (F j)
  hHigh : ∀ k,η≤M.mass (F k : Set ℕ)
  hLow : ∀ k (w : ℕ→ℝ),DomWeight M w → (∑ i∈F k,w i)≤cheapBudget k/8

theorem lowDomBlockBank_exists {M : ExhaustionMass} (hP : ¬M.Exh univ) (hL : NoLargeDomTail M) :
    Nonempty (LowDomBlockBank M) := by
  obtain ⟨B⟩ := exists_positiveBlocks (P:=realMass_asRaw M)
    (fun h=>hP ((realMass_asRaw_exh M _).mp h))
  choose N hN using fun k : ℕ=>hL (cheapBudget k/8) (div_pos (cheapBudget_pos k) (by norm_num))
  let q : ℕ→ℕ := Nat.rec (N 0) (fun n j=>max (j+1) (N (n+1)))
  have hq : StrictMono q := strictMono_nat_of_lt_succ fun n=>(Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have hNq (n : ℕ) : N n ≤ q n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  refine ⟨⟨B.eta,B.eta_pos,B.block ∘ q,?_,?_,?_,?_⟩⟩
  · intro k i hi
    exact (hq.id_le k).trans ((B.strict_cut.id_le (q k)).trans (Finset.mem_Ico.mp hi).1)
  · intro i j hij
    exact B.disjoint (fun h=>hij (hq.injective h))
  · intro k
    have h := B.cost (q k)
    rw [←B.block_toSet] at h
    exact (ENNReal.ofReal_le_ofReal_iff (M.nonneg _)).mp h
  · intro k w hw
    refine hN k (B.block (q k)) (fun i hi=>?_) w hw
    exact (hNq k).trans ((B.strict_cut.id_le (q k)).trans (Finset.mem_Ico.mp hi).1)

theorem LowDomBlockBank.union_positive {M : ExhaustionMass} (B : LowDomBlockBank M) :
    ¬M.Exh (⋃ k,(B.F k : Set ℕ)) := by
  intro h
  obtain ⟨N,hN⟩ := h B.η B.hη
  have hsub : (B.F N : Set ℕ) ⊆ (⋃ k,(B.F k : Set ℕ)) ∩ Ici N := fun i hi=>
    ⟨mem_iUnion.mpr ⟨N,hi⟩,B.alllate N i hi⟩
  exact not_lt_of_ge ((B.hHigh N).trans (M.mono hsub)) hN

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.positiveTailWeights_or_noLargeDomTail
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.lowDomBlockBank_exists
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.LowDomBlockBank.union_positive

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace
open Submeasure
open scoped Classical Topology BigOperators
noncomputable section

theorem PositiveTailWeights.eventually_small_atoms_of_tall {M : ExhaustionMass}
    (W : PositiveTailWeights M) (ht : TallOn M.Exh univ)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ i∈W.cells n,W.weight n i / W.total n<ε := by
  by_contra hfail
  have hbad (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ ∃ i∈W.cells n,ε≤W.weight n i/W.total n := by
    by_contra h
    exact hfail (eventually_atTop.mpr ⟨N,fun n hn i hi=>lt_of_not_ge
      (fun hk=>h ⟨n,hn,i,hi,hk⟩)⟩)
  choose ni hni pt hpt hp using hbad
  let bound (z : ℕ×ℕ) := max z.1 z.2 + 1
  let q : ℕ→ℕ×ℕ := Nat.rec (ni 0,pt 0) (fun _ z=>(ni (bound z),pt (bound z)))
  have hphys (k : ℕ) : (q k).2∈W.cells (q k).1 := by
    cases k with
    | zero => exact hpt 0
    | succ k => exact hpt (bound (q k))
  have hmass (k : ℕ) : ε≤W.weight (q k).1 (q k).2/W.total (q k).1 := by
    cases k with
    | zero => exact hp 0
    | succ k => exact hp (bound (q k))
  have hmono1 : StrictMono (fun k=>(q k).1) :=
    strictMono_nat_of_lt_succ fun k=> (Nat.lt_succ_of_le (le_max_left _ _)).trans_le (hni (bound (q k)))
  have hmono2 : StrictMono (fun k=>(q k).2) :=
    strictMono_nat_of_lt_succ fun k=> ((Nat.lt_succ_of_le (le_max_right _ _)).trans_le
      (hni (bound (q k)))).trans_le (W.later _ _ (hphys (k+1)))
  let A := range (fun k=>(q k).2)
  obtain ⟨B,hBA,hBi,hBE⟩ := ht A (subset_univ _)
    (Set.infinite_range_of_injective hmono2.injective)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (W.eval_decay hBE) ε hε
  obtain ⟨i,hiB,hiNo⟩ := hBi.exists_notMem_finite ((finite_Iio N).image (fun k=>(q k).2))
  obtain ⟨k,rfl⟩ := hBA hiB
  have hk : N ≤ k := le_of_not_gt (fun h=>hiNo (mem_image_of_mem _ h))
  have h0 : N ≤ (q k).1 := hk.trans (hmono1.id_le k)
  have hTop := hN (q k).1 h0
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (W.eval_nonneg _ _)] at hTop
  have hmass' : W.weight (q k).1 (q k).2/W.total (q k).1 ≤ W.eval (q k).1 B := by
    apply div_le_div_of_nonneg_right _ (W.total_pos _).le
    exact Finset.single_le_sum (fun i _=>(W.dom _).1 i) (Finset.mem_filter.mpr ⟨hphys k,hiB⟩)
  exact (not_lt_of_ge ((hmass k).trans hmass')) hTop

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.PositiveTailWeights.eventually_small_atoms_of_tall

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open Submeasure (RawSubmeasure)
open scoped Classical Topology BigOperators
noncomputable section

/-- The actual finite probabilities pushed by positive dominated tail
weights; coordinates are never inserted outside their physical block. -/
structure DensityChoiceBoard (P : RawSubmeasure) where
  block : ℕ→Finset ℕ
  p : ℕ→ℕ→ℝ
  p_nonneg : ∀ k i,0≤p k i
  p_sum : ∀ k,∑ i∈block k,p k i=1
  escape : ∀ N : ℕ, ∀ᶠ k in atTop, ∀ i ∈ block k, N ≤ i
  small_set : ∀ S : Set ℕ,P.Exh S →
    Tendsto (fun k => ∑ i∈block k,if i∈S then p k i else 0) atTop (𝓝 0)

def DensityChoiceBoard.score {P : RawSubmeasure} (D : DensityChoiceBoard P)
    (k : ℕ) (x : Cantor) : ℝ :=
  ∑ i∈D.block k,if x i then D.p k i else 0

theorem DensityChoiceBoard.score_continuous {P : RawSubmeasure} (D : DensityChoiceBoard P)
    (k : ℕ) : Continuous (D.score k) := by
  apply continuous_finsetSum _ 
  intro i _
  let f (b : Bool) : ℝ := if b then D.p k i else 0
  exact (continuous_of_discreteTopology : Continuous f).comp (continuous_apply i)

theorem DensityChoiceBoard.score_le_change {P : RawSubmeasure} (D : DensityChoiceBoard P)
    (k : ℕ) (x y : Cantor) :
    |D.score k x-D.score k y| ≤
      ∑ i∈D.block k,if i∈difference x y then D.p k i else 0 := by
  unfold score
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>?_ )
  cases hx : x i <;> cases hy : y i <;> simp [difference,hx,hy,abs_of_nonneg (D.p_nonneg k i)]

def densityThreshold (m : ℕ) : ℝ := (1/4:ℝ) - 1/((m:ℝ)+1)

theorem densityThreshold_strict (m : ℕ) : densityThreshold m < densityThreshold (m+1) := by
  unfold densityThreshold
  apply sub_lt_sub_left
  apply one_div_lt_one_div_of_lt
  · positivity
  · push_cast
    linarith

def DensityChoiceBoard.badTape {P : RawSubmeasure} (D : DensityChoiceBoard P) : Set Cantor :=
  {x | ∀ m N : ℕ, ∃ k : ℕ,N≤k ∧ densityThreshold m ≤ |D.score k x-1/2|}

theorem DensityChoiceBoard.badTape_borel {P : RawSubmeasure} (D : DensityChoiceBoard P) :
    MeasurableSet D.badTape := by
  have e : D.badTape = ⋂ m : ℕ,⋂ N : ℕ,⋃ k : ℕ,
      {x : Cantor | N ≤ k ∧ densityThreshold m ≤ |D.score k x-1/2|} := by
    ext x
    simp [DensityChoiceBoard.badTape]
  rw [e]
  refine MeasurableSet.iInter fun m=>MeasurableSet.iInter fun N=>MeasurableSet.iUnion fun k=>?_
  by_cases h : N≤k
  · simp only [h,true_and]
    exact measurableSet_le measurable_const ((D.score_continuous k).sub continuous_const).abs.measurable
  · simp [h]

theorem DensityChoiceBoard.badTape_invariant {P : RawSubmeasure} (D : DensityChoiceBoard P)
    {x y : Cantor} (h : idealE P x y) : x∈D.badTape ↔ y∈D.badTape := by
  have hAux (a b : Cantor) (h : P.Exh (difference a b)) (ha : a∈D.badTape) :
      b∈D.badTape := by
    intro m N
    have hδ : 0 < densityThreshold (m+1)-densityThreshold m :=
      sub_pos.mpr (densityThreshold_strict m)
    have hT := (D.small_set _ h).eventually_lt_const hδ
    obtain ⟨j,hj⟩ := eventually_atTop.mp hT
    obtain ⟨k,hk,hScore⟩ := ha (m+1) (max N j)
    refine ⟨k,(le_max_left _ _).trans hk,?_⟩
    have hBad := hj k ((le_max_right _ _).trans hk)
    have hChange := (D.score_le_change k a b).trans_lt hBad
    have hs := abs_sub_le (D.score k a) (D.score k b) (1/2:ℝ)
    linarith
  exact ⟨hAux x y h,hAux y x (by
    have he : difference y x=difference x y := Set.ext fun _=>ne_comm
    rwa [he])⟩

theorem DensityChoiceBoard.badTape_comeager {P : RawSubmeasure} (D : DensityChoiceBoard P) :
    D.badTape ∈ residual Cantor := by
  let Z (k : ℕ) : Set Cantor := (↑(D.block k) : Set ℕ).pi fun _=>({false} : Set Bool)
  have oZ (k : ℕ) : IsOpen (Z k) :=
    isOpen_set_pi (D.block k).finite_toSet (fun _ _=>isOpen_discrete _)
  let U (N : ℕ) : Set Cantor := ⋃ k : ℕ,⋃ _ : N≤k,Z k
  have hOpen (N : ℕ) : IsOpen (U N) := isOpen_iUnion fun k=>isOpen_iUnion fun _=>oZ k
  have hDense (N : ℕ) : Dense (U N) := by
    refine dense_iff_inter_open.mpr fun V hV hne=>?_ 
    obtain ⟨x,hx⟩ := hne
    obtain ⟨n,_,hCover⟩ := JPCube.exists_prefix hV hx 0
    obtain ⟨j,hj⟩ := eventually_atTop.mp (D.escape n)
    let k := max j N
    let z (i : ℕ) : Bool := if i<n then x i else false
    have hV' : z∈V := hCover (PiNat.mem_cylinder_iff.mpr (fun i hi=>ite_eq_left hi))
    have hZ : z∈Z k := by
      intro i hi
      exact ite_eq_right (not_lt_of_ge (hj k (le_max_left _ _) i hi))
    exact ⟨z,hV',mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨le_max_right _ _,hZ⟩⟩⟩
  filter_upwards [eventually_countable_forall.mpr (fun N=>residual_of_dense_open (hOpen N) (hDense N))]
    with x hx m N
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hx N)
  obtain ⟨hNk,hz⟩ := mem_iUnion.mp hk
  have hz' : D.score k x=0 := Finset.sum_eq_zero fun i hi=>by
    have he : x i=false := mem_singleton_iff.mp (hz i hi)
    simp [he]
  refine ⟨k,hNk,?_⟩
  rw [hz']
  unfold densityThreshold
  have hn : 0 ≤ (1:ℝ)/((m:ℝ)+1) := by positivity
  exact (sub_le_self (1/4:ℝ) hn).trans (by norm_num)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.DensityChoiceBoard.badTape_invariant
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.DensityChoiceBoard.badTape_comeager

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace
open Submeasure
open scoped Classical Topology ENNReal BigOperators
noncomputable section

def densityPinBudget (k : ℕ) : ℝ :=
  Solecki.dyadic (k+1) / (k+1 : ℝ)^6

theorem densityPinBudget_pos (k : ℕ) : 0<densityPinBudget k :=
  div_pos (Solecki.dyadic_pos _) (by positivity)

structure DensityInspectionBoard (P : RawSubmeasure) extends DensityChoiceBoard P where
  separate : Pairwise (Disjoint on fun k=>(block k : Set ℕ))
  smallMass : ∀ k i,i∈block k → P.mass {i} ≤ ENNReal.ofReal (densityPinBudget k)
  smallAtom : ∀ k i,i∈block k → p k i ≤ densityPinBudget k

theorem eventually_small_singletons_of_tall {M : ExhaustionMass} (ht : TallOn M.Exh univ)
    {ε : ℝ} (hε : 0<ε) : ∀ᶠ i : ℕ in atTop,M.mass {i}<ε := by
  by_contra hFail
  let A : Set ℕ := {i | ε ≤ M.mass {i}}
  have hInf : A.Infinite := by
    intro hF
    obtain ⟨n,hn⟩ := hF.bddAbove
    exact hFail (eventually_atTop.mpr ⟨n+1,fun i hi=>lt_of_not_ge
      (fun h=>Nat.not_succ_le_self n (hi.trans (hn h)))⟩)
  obtain ⟨B,hBA,hBi,hBE⟩ := ht A (subset_univ _) hInf
  obtain ⟨n,hn⟩ := hBE ε hε
  obtain ⟨i,hi,hi'⟩ := hBi.exists_notMem_finite (finite_Iio n)
  have hni : n ≤ i := Nat.le_of_not_gt (show ¬ i < n from hi')
  have hs : {i} ⊆ B∩Ici n := by
    intro j hj
    have e : j=i := mem_singleton_iff.mp hj
    rw [e]
    exact ⟨hi,hni⟩
  exact not_lt_of_ge ((hBA hi).trans (M.mono hs)) hn

/-- Finite board cutting is explicit: every next stage starts strictly
after the max of the previous finite support, before sampling anything. -/
theorem PositiveTailWeights.inspectionBoard_exists {M : ExhaustionMass}
    (W : PositiveTailWeights M) (ht : TallOn M.Exh univ) :
    Nonempty (DensityInspectionBoard (realMass_asRaw M)) := by
  have hN (k : ℕ) : ∃ N : ℕ,∀ n≥N,∀ i∈W.cells n,
      M.mass {i}<densityPinBudget k ∧ W.weight n i/W.total n<densityPinBudget k := by
    obtain ⟨N₀,h₀⟩ := eventually_atTop.mp
      (eventually_small_singletons_of_tall ht (densityPinBudget_pos k))
    obtain ⟨N₁,h₁⟩ := eventually_atTop.mp
      (W.eventually_small_atoms_of_tall ht (densityPinBudget_pos k))
    refine ⟨max N₀ N₁,fun n hn i hi=>?_⟩
    exact ⟨h₀ i ((le_max_left _ _).trans (hn.trans (W.later n i hi))),
      h₁ n ((le_max_right _ _).trans hn) i hi⟩
  choose cutoff hcut using hN
  let q : ℕ→ℕ := Nat.rec (cutoff 0)
    (fun k n=>max (cutoff (k+1)) (max (n+1) ((W.cells n).sup id + 1)))
  have hq : StrictMono q := strictMono_nat_of_lt_succ fun k=>
    (Nat.lt_succ_self (q k)).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hqN (k : ℕ) : cutoff k≤q k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  have hsep : Pairwise (Disjoint on fun k=>(W.cells (q k) : Set ℕ)) := by
    intro k l hkl
    suffices hh : ∀ a b : ℕ,a<b→Disjoint (W.cells (q a) : Set ℕ) (W.cells (q b) : Set ℕ) from
      ((lt_or_gt_of_ne hkl).elim (hh k l) (fun h=>(hh l k h).symm))
    intro a b hab
    apply Set.disjoint_left.mpr
    intro i hiA hiB
    have htop : i≤(W.cells (q a)).sup id := Finset.le_sup (f:=id) hiA
    have hlo : (W.cells (q a)).sup id + 1 ≤ q (a+1) :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hi : (W.cells (q a)).sup id + 1 ≤ i :=
      hlo.trans ((hq.monotone (Nat.succ_le_of_lt hab)).trans (W.later _ _ hiB))
    omega
  let p (k i : ℕ) := W.weight (q k) i/W.total (q k)
  refine ⟨{
    block := fun k=>W.cells (q k)
    p := p
    p_nonneg := fun k i=>div_nonneg ((W.dom (q k)).1 i) (W.total_pos (q k)).le
    p_sum := by
      intro k
      change (∑ i∈W.cells (q k), W.weight (q k) i/W.total (q k))=1
      rw [←Finset.sum_div]
      exact div_self (W.total_pos (q k)).ne'
    escape := fun n=>eventually_atTop.mpr ⟨n,fun k hk i hi=>
      hk.trans ((hq.id_le k).trans (W.later (q k) i hi))⟩
    small_set := by
      intro S hS
      have he (k : ℕ) : (∑ i∈W.cells (q k),if i∈S then p k i else 0)=W.eval (q k) S := by
        rw [←Finset.sum_filter]
        simp only [PositiveTailWeights.eval,p,Finset.sum_div]
      simp only [he]
      exact (W.eval_decay ((realMass_asRaw_exh _ _).mp hS)).comp (hq.tendsto_atTop)
    separate := hsep
    smallMass := fun k i hi=>ENNReal.ofReal_le_ofReal
      (hcut k (q k) (hqN k) i hi).1.le
    smallAtom := fun k i hi=>(hcut k (q k) (hqN k) i hi).2.le
    }⟩

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.PositiveTailWeights.inspectionBoard_exists

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open Submeasure (RawSubmeasure)
open scoped Classical Topology ENNReal BigOperators
noncomputable section

theorem densityBudget_sampled_mass (k : ℕ) :
    (((k+1)^2 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (densityPinBudget k) ≤
      ENNReal.ofReal (Solecki.dyadic (k+1)) := by
  have hk : (1:ℝ) ≤ (k+1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have h2 : (k+1 : ℝ)^2 ≤ (k+1 : ℝ)^6 :=
    pow_le_pow_right₀ hk (by norm_num)
  have he : (k+1 : ℝ)^2 * (Solecki.dyadic (k+1)/(k+1 : ℝ)^6) ≤ Solecki.dyadic (k+1) := by
    exact (mul_le_mul_of_nonneg_right h2 (div_nonneg (Solecki.dyadic_pos _).le (by positivity))).trans_eq
      (by field_simp [(show (k+1 : ℝ) ≠ 0 by positivity)])
  have hh := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul (sq_nonneg _)] at hh
  simpa only [densityPinBudget,ENNReal.ofReal_pow (by positivity : 0≤(k+1:ℝ)),
    ENNReal.ofReal_add (by positivity : 0≤(k:ℝ)) zero_le_one,
    ENNReal.ofReal_natCast,ENNReal.ofReal_one,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hh

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Topology ENNReal
open JPCube (Cantor fairHaar)
open Chapter8.ClassHitTests

noncomputable section

/-- Commutative translation invariance characterizes a probability by
one Fubini calculation. No ambient algebraic structure instance is
needed, so this applies to the literal coordinate switch on tape pairs. -/
theorem invariant_probability_eq_of_commutative_translation {A : Type*} [MeasurableSpace A]
    (op : A→A→A) (mOp : Measurable (fun p : A×A=>op p.1 p.2))
    (comm : ∀ a b,op a b=op b a)
    (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ a, μ.map (op a)=μ) (hν : ∀ a,ν.map (op a)=ν) : μ=ν := by
  ext U hU
  let W : Set (A×A) := (fun p : A×A=>op p.1 p.2) ⁻¹' U
  have mW : MeasurableSet W := hU.preimage mOp
  have eqSec (ρ : Measure A) (a : A) (h : ρ.map (op a)=ρ) :
      ρ (Prod.mk a ⁻¹' W)=ρ U := by
    have hm : Measurable (op a) := mOp.comp (measurable_const.prodMk measurable_id)
    change ρ (op a ⁻¹' U)=ρ U
    rw [←Measure.map_apply hm hU,h]
  have h1 : (ν.prod μ) W=μ U := by
    rw [Measure.prod_apply mW]
    simp [eqSec μ _ (hμ _)]
  have h2 : (μ.prod ν) W=ν U := by
    rw [Measure.prod_apply mW]
    simp [eqSec ν _ (hν _)]
  have hs : Prod.swap ⁻¹' W = W := by
    ext p
    change op p.2 p.1∈U ↔ op p.1 p.2∈U
    rw [comm]
  rw [←h1,←h2,←Measure.prod_swap,Measure.map_apply measurable_swap mW,hs]

def tapePairXor (a x : Cantor×Cantor) : Cantor×Cantor :=
  (rawXor a.1 x.1,rawXor a.2 x.2)

theorem tapePairXor_joint_cont :
    Continuous (fun p : (Cantor×Cantor)×(Cantor×Cantor)=>tapePairXor p.1 p.2) := by
  apply Continuous.prodMk
  · exact rawXor_cont.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))
  · exact rawXor_cont.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))

theorem tapePairXor_comm (a x : Cantor×Cantor) : tapePairXor a x=tapePairXor x a :=
  Prod.ext (rawXor_comm _ _) (rawXor_comm _ _)

theorem fairPair_xor (a : Cantor×Cantor) :
    MeasurePreserving (tapePairXor a) (fairHaar.prod fairHaar) (fairHaar.prod fairHaar) :=
  (show MeasurePreserving (rawXor a.1) fairHaar fairHaar from
    ⟨(rawXor_translate_cont a.1).measurable,JPCube.fairHaar_translate a.1⟩).prod
  (show MeasurePreserving (rawXor a.2) fairHaar fairHaar from
    ⟨(rawXor_translate_cont a.2).measurable,JPCube.fairHaar_translate a.2⟩)

def physicalMaskedSwap (s : Cantor) (p : Cantor×Cantor) : Cantor×Cantor :=
  (fun i=>if s i then p.2 i else p.1 i,fun i=>if s i then p.1 i else p.2 i)

theorem physicalMaskedSwap_joint_cont :
    Continuous (fun p : Cantor×(Cantor×Cantor)=>physicalMaskedSwap p.1 p.2) := by
  have hLeft (i : ℕ) : Continuous (fun p : Cantor×(Cantor×Cantor)=>p.1 i) :=
    (continuous_apply i : Continuous (Function.eval i : Cantor→Bool)).comp continuous_fst
  have hFirst (i : ℕ) : Continuous (fun p : Cantor×(Cantor×Cantor)=>p.2.1 i) :=
    (continuous_apply i : Continuous (Function.eval i : Cantor→Bool)).comp
      (continuous_fst.comp continuous_snd)
  have hSecond (i : ℕ) : Continuous (fun p : Cantor×(Cantor×Cantor)=>p.2.2 i) :=
    (continuous_apply i : Continuous (Function.eval i : Cantor→Bool)).comp
      (continuous_snd.comp continuous_snd)
  let op (b : Bool×Bool×Bool) : Bool := if b.1 then b.2.1 else b.2.2
  exact (continuous_pi fun i=>(continuous_of_discreteTopology : Continuous op).comp
      ((hLeft i).prodMk ((hSecond i).prodMk (hFirst i)))).prodMk
    (continuous_pi fun i=>(continuous_of_discreteTopology : Continuous op).comp
      ((hLeft i).prodMk ((hFirst i).prodMk (hSecond i))))

theorem physicalMaskedSwap_involutive (s : Cantor) (p : Cantor×Cantor) :
    physicalMaskedSwap s (physicalMaskedSwap s p)=p := by
  apply Prod.ext <;> funext i <;> cases h : s i <;> simp [physicalMaskedSwap,h]

theorem physicalMaskedSwap_xor (s : Cantor) (a x : Cantor×Cantor) :
    physicalMaskedSwap s (tapePairXor a x)=
      tapePairXor (physicalMaskedSwap s a) (physicalMaskedSwap s x) := by
  apply Prod.ext <;> funext i <;> cases h : s i <;> simp [physicalMaskedSwap,tapePairXor,rawXor,h]

theorem physicalMaskedSwap_preserves (s : Cantor) :
    MeasurePreserving (physicalMaskedSwap s) (fairHaar.prod fairHaar) (fairHaar.prod fairHaar) := by
  let μ := fairHaar.prod fairHaar
  let M := physicalMaskedSwap s
  let ν := μ.map M
  have mM : Measurable M :=
    (physicalMaskedSwap_joint_cont.comp (continuous_const.prodMk continuous_id)).measurable
  have hν (a : Cantor×Cantor) : ν.map (tapePairXor a)=ν := by
    have mX := (fairPair_xor a).measurable
    have mX' := (fairPair_xor (M a)).measurable
    have he : tapePairXor a ∘ M = M ∘ tapePairXor (M a) := by
      funext p
      have hh := physicalMaskedSwap_xor s (M a) p
      change M (tapePairXor (M a) p)=tapePairXor (M (M a)) (M p) at hh
      rw [show M (M a)=a from physicalMaskedSwap_involutive s a] at hh
      exact hh.symm
    unfold ν
    rw [Measure.map_map mX mM,he,← Measure.map_map mM mX',(fairPair_xor (M a)).map_eq]
  exact ⟨mM,invariant_probability_eq_of_commutative_translation tapePairXor
    tapePairXor_joint_cont.measurable tapePairXor_comm ν μ hν (fun a=>(fairPair_xor a).map_eq)⟩

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.physicalMaskedSwap_preserves

namespace InvariantsUniversality.MarkedFreeze.IdealChoice

open Set Function MeasureTheory
open JPCube (Cantor fairHaar)
open Chapter8.ClassHitTests
open scoped Classical ENNReal BigOperators
noncomputable section

universe u v

theorem infinitePi_twoReads {I : Type u} {A : Type v} [MeasurableSpace A]
    (μ : I→Measure A) [∀ i,IsProbabilityMeasure (μ i)] {i j : I} (hij : i≠j)
    {S T : Set A} (mS : MeasurableSet S) (mT : MeasurableSet T) :
    Measure.infinitePi μ {f | f i∈S ∧ f j∈T} = μ i S * μ j T := by
  let F : Finset I := {i,j}
  let V (k : I) := if k=i then S else T
  have mV (k : I) : MeasurableSet (V k) := by
    by_cases h : k=i <;> simp [V,h,mS,mT]
  have h : {f : I→A | f i∈S ∧ f j∈T} = (F : Set I).pi V := by
    ext f
    constructor
    · rintro ⟨hi,hj⟩ k hk
      have he : k=i ∨ k=j := by simpa [F] using hk
      rcases he with rfl | rfl
      · simpa [V] using hi
      · simpa [V,hij.symm] using hj
    · intro h
      exact ⟨by simpa [V] using h i (by simp [F]),by simpa [V,hij.symm] using h j (by simp [F])⟩
  rw [h,Measure.infinitePi_pi _ (fun k _=>mV k)]
  simp [F,V,hij,hij.symm]

def tapeCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

instance tapeCoin_probability : IsProbabilityMeasure tapeCoin := by
  constructor
  simpa [tapeCoin,Measure.add_apply,Measure.smul_apply] using ENNReal.inv_two_add_inv_two

theorem tapeCoin_bit_mass (b : Bool) : tapeCoin {b} = 1/2 := by
  cases b <;> simp [tapeCoin,Measure.add_apply,Measure.smul_apply,one_div]

theorem tapeCoin_not_preserves : MeasurePreserving Bool.not tapeCoin tapeCoin := by
  refine ⟨measurable_of_countable _,?_⟩
  rw [tapeCoin, Measure.map_add _ _ (measurable_of_countable _),
    Measure.map_smul _ (measurable_of_countable Bool.not).aemeasurable,
    Measure.map_smul _ (measurable_of_countable Bool.not).aemeasurable,
    Measure.map_dirac' (measurable_of_countable Bool.not) true,
    Measure.map_dirac' (measurable_of_countable Bool.not) false]
  exact add_comm _ _

def tapeCoinProduct : Measure Cantor := Measure.infinitePi fun _ : ℕ=>tapeCoin

instance tapeCoinProduct_probability : IsProbabilityMeasure tapeCoinProduct := by
  unfold tapeCoinProduct
  infer_instance

theorem tapeCoinProduct_xor (a : Cantor) : tapeCoinProduct.map (rawXor a)=tapeCoinProduct := by
  let f (i : ℕ) (b : Bool) := if a i then !b else b
  change (Measure.infinitePi (fun _ : ℕ=>tapeCoin)).map (fun x i=>f i (x i)) =
    Measure.infinitePi (fun _ : ℕ=>tapeCoin)
  rw [Measure.infinitePi_map_pi (fun _ : ℕ=>tapeCoin) (f:=f) (fun i=>measurable_of_countable (f i))]
  congr
  funext i
  cases h : a i
  · simp [f,h]
  · simpa [f,h] using tapeCoin_not_preserves.map_eq

theorem fairHaar_is_tapeCoinProduct : fairHaar = tapeCoinProduct :=
  invariant_probability_eq_of_commutative_translation rawXor rawXor_cont.measurable rawXor_comm
    fairHaar tapeCoinProduct JPCube.fairHaar_translate tapeCoinProduct_xor

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.fairHaar_is_tapeCoinProduct

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open scoped Topology ENNReal
noncomputable section

universe u
variable {A : Type u} [MeasurableSpace A]

/-- A fiberwise literal tape switch preserves the actual product law,
even though the chosen mask is an arbitrary measurable function of
the complete independent sampling code. -/
theorem skewsPhysicalMaskedSwap_preserves (ν : Measure A) [IsProbabilityMeasure ν]
    (mask : A→Cantor) (mm : Measurable mask) :
    MeasurePreserving (fun p : A×(Cantor×Cantor)=>(p.1,physicalMaskedSwap (mask p.1) p.2))
      (ν.prod (fairHaar.prod fairHaar)) (ν.prod (fairHaar.prod fairHaar)) := by
  let g (a : A) (p : Cantor×Cantor) := physicalMaskedSwap (mask a) p
  have mg : Measurable (Function.uncurry g) :=
    physicalMaskedSwap_joint_cont.measurable.comp ((mm.comp measurable_fst).prodMk measurable_snd)
  exact (MeasurePreserving.id ν).skew_product (g:=g) mg
    (Eventually.of_forall fun a=>(physicalMaskedSwap_preserves (mask a)).map_eq)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.skewsPhysicalMaskedSwap_preserves

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open Submeasure (RawSubmeasure)
open scoped Classical Topology ENNReal BigOperators
noncomputable section

def DensityInspectionBoard.natRoulette {P : RawSubmeasure} (D : DensityInspectionBoard P)
    (k : ℕ) : Measure ℕ :=
  Measure.sum fun i : (D.block k : Set ℕ)=>ENNReal.ofReal (D.p k i.val) • Measure.dirac i.val

theorem DensityInspectionBoard.natRoulette_apply {P : RawSubmeasure} (D : DensityInspectionBoard P)
    (k : ℕ) (U : Set ℕ) :
    D.natRoulette k U = ENNReal.ofReal (∑ i∈D.block k,if i∈U then D.p k i else 0) := by
  have mU : MeasurableSet U := MeasurableSet.of_discrete
  rw [DensityInspectionBoard.natRoulette,Measure.sum_apply _ mU,tsum_fintype]
  have h (i : (D.block k : Set ℕ)) :
      (ENNReal.ofReal (D.p k i.val) • Measure.dirac i.val) U =
        ENNReal.ofReal (if i.val∈U then D.p k i.val else 0) := by
    rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ mU]
    by_cases hi : i.val∈U <;> simp [hi]
  simp_rw [h]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>by split <;> first | exact D.p_nonneg k i.val | positivity)]
  apply congrArg ENNReal.ofReal
  exact Finset.sum_finset_coe (fun i : ℕ=>if i∈U then D.p k i else 0) (D.block k)

theorem DensityInspectionBoard.natRoulette_prob {P : RawSubmeasure} (D : DensityInspectionBoard P)
    (k : ℕ) : IsProbabilityMeasure (D.natRoulette k) := by
  constructor
  rw [D.natRoulette_apply]
  simp only [mem_univ,ite_true,D.p_sum,ENNReal.ofReal_one]

theorem DensityInspectionBoard.block_nonempty {P : RawSubmeasure} (D : DensityInspectionBoard P)
    (k : ℕ) : (D.block k).Nonempty := by
  by_contra h
  have hE : D.block k=∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have he := D.p_sum k
  rw [hE,Finset.sum_empty] at he
  norm_num at he

def DensityInspectionBoard.clip {P : RawSubmeasure} (D : DensityInspectionBoard P)
    (k i : ℕ) : ℕ := if i∈D.block k then i else (D.block k).min' (D.block_nonempty k)

theorem DensityInspectionBoard.clip_mem {P : RawSubmeasure} (D : DensityInspectionBoard P)
    (k i : ℕ) : D.clip k i∈D.block k := by
  unfold DensityInspectionBoard.clip
  split
  · assumption
  · exact Finset.min'_mem _ _

theorem DensityInspectionBoard.clip_preserves_roulette {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (k : ℕ) :
    MeasurePreserving (D.clip k) (D.natRoulette k) (D.natRoulette k) := by
  refine ⟨measurable_of_countable _,?_⟩
  have hneg : D.natRoulette k (D.block k : Set ℕ)ᶜ=0 := by
    rw [D.natRoulette_apply]
    apply ENNReal.ofReal_eq_zero.mpr
    exact Finset.sum_nonpos (fun i hi=>by simp [hi])
  have ha : ∀ᵐ i ∂D.natRoulette k,i∈D.block k :=
    mem_ae_iff.mpr hneg
  have he : D.clip k =ᵐ[D.natRoulette k] id :=
    ha.mono (fun i hi=>ite_eq_left hi)
  exact (Measure.map_congr he).trans Measure.map_id

/-- The alphabet is physically ℕ; only the first square-width entries
of each row are read. Clipping removes any off-block entries even on
exceptional tapes and leaves the sampled law unchanged. -/
abbrev PhysicalIndexTape := ℕ×ℕ→ℕ

abbrev physicalWidth (k : ℕ) : ℕ := (k+1)^2

def DensityInspectionBoard.physicalIndexLaw {P : RawSubmeasure} (D : DensityInspectionBoard P) :
    Measure PhysicalIndexTape :=
  Measure.infinitePi (fun p : ℕ×ℕ=>D.natRoulette p.1)

theorem DensityInspectionBoard.physicalIndexLaw_prob {P : RawSubmeasure}
    (D : DensityInspectionBoard P) : IsProbabilityMeasure D.physicalIndexLaw := by
  let : ∀ p : ℕ×ℕ, IsProbabilityMeasure (D.natRoulette p.1) :=
    fun p=>D.natRoulette_prob p.1
  unfold DensityInspectionBoard.physicalIndexLaw
  infer_instance

def DensityInspectionBoard.physicalRead {P : RawSubmeasure} (D : DensityInspectionBoard P)
    (k : ℕ) (j : Fin (physicalWidth k)) (s : PhysicalIndexTape) : ℕ :=
  D.clip k (s (k,j.val))

theorem DensityInspectionBoard.physicalRead_measurable {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (k : ℕ) (j : Fin (physicalWidth k)) :
    Measurable (D.physicalRead k j) :=
  (measurable_of_countable (D.clip k)).comp (measurable_pi_apply (k,j.val))

theorem DensityInspectionBoard.physicalRead_mem {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (k : ℕ) (j : Fin (physicalWidth k)) (s : PhysicalIndexTape) :
    D.physicalRead k j s∈D.block k := D.clip_mem k _

theorem DensityInspectionBoard.physicalRead_preserving {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (k : ℕ) (j : Fin (physicalWidth k)) :
    MeasurePreserving (D.physicalRead k j) D.physicalIndexLaw (D.natRoulette k) := by
  let : ∀ p : ℕ×ℕ, IsProbabilityMeasure (D.natRoulette p.1) :=
    fun p=>D.natRoulette_prob p.1
  exact (D.clip_preserves_roulette k).comp
    (measurePreserving_eval_infinitePi (fun p : ℕ×ℕ=>D.natRoulette p.1) (k,j.val))

theorem DensityInspectionBoard.physicalTwoReads {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (k : ℕ) {i j : Fin (physicalWidth k)} (hij : i≠j)
    (S T : Set ℕ) :
    D.physicalIndexLaw ((D.physicalRead k i ⁻¹' S)∩(D.physicalRead k j ⁻¹' T)) =
      D.natRoulette k S * D.natRoulette k T := by
  let : ∀ p : ℕ×ℕ, IsProbabilityMeasure (D.natRoulette p.1) :=
    fun p=>D.natRoulette_prob p.1
  have hne : (k,i.val)≠(k,j.val) := fun h=>hij (Fin.ext (congrArg Prod.snd h))
  have mS : MeasurableSet S := MeasurableSet.of_discrete
  have mT : MeasurableSet T := MeasurableSet.of_discrete
  have mC : Measurable (D.clip k) := measurable_of_countable _
  have h := infinitePi_twoReads (fun p : ℕ×ℕ=>D.natRoulette p.1) hne
    (mS.preimage mC) (mT.preimage mC)
  exact h.trans (congrArg₂ (·*·)
    ((D.clip_preserves_roulette k).measure_preimage mS.nullMeasurableSet)
    ((D.clip_preserves_roulette k).measure_preimage mT.nullMeasurableSet))

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.DensityInspectionBoard.physicalRead_preserving
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.DensityInspectionBoard.physicalTwoReads

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open Chapter8.ClassHitTests
open scoped Classical Topology ENNReal BigOperators
noncomputable section

def DensityInspectionBoard.physicalScope {P : RawSubmeasure} (D : DensityInspectionBoard P)
    (s : PhysicalIndexTape) (k : ℕ) : Set ℕ :=
  range (fun j : Fin (physicalWidth k)=> D.physicalRead k j s)

def DensityInspectionBoard.physicalMask {P : RawSubmeasure} (D : DensityInspectionBoard P)
    (s : PhysicalIndexTape) : Cantor := fun i=>decide (i∈⋃ k,D.physicalScope s k)

theorem DensityInspectionBoard.physicalMask_support {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (s : PhysicalIndexTape) :
    support (D.physicalMask s)=⋃ k,D.physicalScope s k := by
  ext i
  simp [DensityInspectionBoard.physicalMask,support]

theorem DensityInspectionBoard.physicalMask_exh {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (s : PhysicalIndexTape) : P.Exh (support (D.physicalMask s)) := by
  rw [D.physicalMask_support]
  apply rawExh_iUnion_of_dyadic_cost
  · intro k
    exact (Submeasure.regularize_preserves_exh P _).mp
      ((Submeasure.regularize P).exh_finite (Set.finite_range _))
  · intro k
    have he : D.physicalScope s k = ⋃ j : Fin (physicalWidth k),{D.physicalRead k j s} := by
      ext i
      simp [DensityInspectionBoard.physicalScope]
    rw [he]
    calc
      _ ≤ ∑ j : Fin (physicalWidth k),P.mass {D.physicalRead k j s} := by
        simpa using rawMass_biUnion_finset P (Finset.univ : Finset (Fin (physicalWidth k)))
          (fun j=>{D.physicalRead k j s})
      _ ≤ ∑ _j : Fin (physicalWidth k),ENNReal.ofReal (densityPinBudget k) :=
        Finset.sum_le_sum fun j _=>D.smallMass k _ (D.physicalRead_mem k j s)
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        exact densityBudget_sampled_mass k

theorem DensityInspectionBoard.physicalMask_measurable {P : RawSubmeasure}
    (D : DensityInspectionBoard P) : Measurable D.physicalMask := by
  refine measurable_pi_iff.mpr fun i=>measurable_to_bool ?_
  have e : (fun s=>D.physicalMask s i) ⁻¹' {true} =
      ⋃ k : ℕ, ⋃ j : Fin (physicalWidth k), D.physicalRead k j ⁻¹' {i} := by
    ext s
    simp [DensityInspectionBoard.physicalMask,DensityInspectionBoard.physicalScope]
  rw [e]
  exact MeasurableSet.iUnion fun k=>MeasurableSet.iUnion fun j=>
    (measurableSet_singleton _).preimage (D.physicalRead_measurable k j)

def DensityInspectionBoard.physicalMean {P : RawSubmeasure} (D : DensityInspectionBoard P)
    (k : ℕ) (s : PhysicalIndexTape) (x : Cantor) : ℝ :=
  (∑ j : Fin (physicalWidth k),if x (D.physicalRead k j s) then (1:ℝ) else 0) / (physicalWidth k : ℝ)

theorem DensityInspectionBoard.physicalMean_measurable {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (k : ℕ) :
    Measurable (fun p : PhysicalIndexTape×Cantor=>D.physicalMean k p.1 p.2) := by
  have hf (j : Fin (physicalWidth k)) :
      Measurable (fun p : PhysicalIndexTape×Cantor=>p.2 (D.physicalRead k j p.1)) := by
    apply measurable_to_bool
    have e : (fun p : PhysicalIndexTape×Cantor=>p.2 (D.physicalRead k j p.1)) ⁻¹' {true} =
        ⋃ i : ℕ,(D.physicalRead k j ⁻¹' {i}) ×ˢ
          ((fun x : Cantor=>x i) ⁻¹' {true}) := by
      ext p
      simp only [mem_preimage,mem_singleton_iff,mem_iUnion,mem_prod]
      exact ⟨fun h=>⟨D.physicalRead k j p.1,rfl,h⟩,fun ⟨i,e,h⟩=>e.symm ▸ h⟩
    rw [e]
    exact MeasurableSet.iUnion fun i=>
      ((measurableSet_singleton _).preimage (D.physicalRead_measurable k j)).prod
        ((measurableSet_singleton _).preimage (measurable_pi_apply i))
  let f (b : Bool) : ℝ := if b then 1 else 0
  exact (Finset.measurable_sum _ (fun j _=>(measurable_of_countable f).comp (hf j))).div_const _

theorem DensityInspectionBoard.physicalSwap_read_mean {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (s : PhysicalIndexTape) (x w y : Cantor) (k : ℕ) :
    D.physicalMean k s (rawXor (physicalMaskedSwap (D.physicalMask s) (x,w)).2 y) =
      D.physicalMean k s (rawXor x y) := by
  unfold DensityInspectionBoard.physicalMean
  congr 1
  refine Finset.sum_congr rfl fun j _=>?_
  have hm : D.physicalMask s (D.physicalRead k j s)=true :=
    decide_eq_true (mem_iUnion.mpr ⟨k,mem_range_self j⟩)
  simp [rawXor,physicalMaskedSwap,hm]

theorem DensityInspectionBoard.physicalSwap_related {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (s : PhysicalIndexTape) (x w : Cantor) :
    idealE P x (physicalMaskedSwap (D.physicalMask s) (x,w)).1 := by
  apply rawExh_of_subset_mask P _ (D.physicalMask_exh s)
  intro i hi
  change x i≠(physicalMaskedSwap (D.physicalMask s) (x,w)).1 i at hi
  by_contra h
  have hf : D.physicalMask s i=false := Bool.eq_false_of_not_eq_true h
  exact hi (by simp [physicalMaskedSwap,hf])

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.DensityInspectionBoard.physicalMask_exh
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.DensityInspectionBoard.physicalSwap_read_mean

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open Submeasure (RawSubmeasure)
open scoped Classical Topology ENNReal BigOperators
noncomputable section

theorem DensityInspectionBoard.natRoulette_atom {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (k i : ℕ) (hi : i∈D.block k) :
    D.natRoulette k {i} = ENNReal.ofReal (D.p k i) := by
  rw [D.natRoulette_apply]
  apply congrArg ENNReal.ofReal
  exact (Finset.sum_eq_single_of_mem i hi (fun j _ h=>ite_eq_right (by simpa using h))).trans
      (ite_eq_left (mem_singleton i))

theorem DensityInspectionBoard.natRoulette_row_mass {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (k : ℕ) :
    (∑ i∈D.block k,D.natRoulette k {i})=1 := by
  have he : (∑ i∈D.block k,D.natRoulette k {i}) =
      ENNReal.ofReal (∑ i∈D.block k,D.p k i) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>D.p_nonneg k i)]
    exact Finset.sum_congr rfl fun i hi=>D.natRoulette_atom k i hi
  rw [he,D.p_sum,ENNReal.ofReal_one]

theorem DensityInspectionBoard.physicalPairCollision_bound {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (k : ℕ) {i j : Fin (physicalWidth k)} (hij : i≠j) :
    D.physicalIndexLaw {s | D.physicalRead k i s=D.physicalRead k j s} ≤
      ENNReal.ofReal (densityPinBudget k) := by
  let T (a : ℕ) := (D.physicalRead k i ⁻¹' ({a} : Set ℕ))∩(D.physicalRead k j ⁻¹' ({a} : Set ℕ))
  have e : {s | D.physicalRead k i s=D.physicalRead k j s} = ⋃ a∈D.block k,T a := by
    ext s
    simp only [Set.mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff,T]
    constructor
    · intro h
      exact ⟨D.physicalRead k i s,D.physicalRead_mem k i s,rfl,h.symm⟩
    · rintro ⟨a,_,hi,hj⟩
      exact hi.trans hj.symm
  rw [e]
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ = ∑ a∈D.block k,D.natRoulette k {a}*D.natRoulette k {a} :=
      Finset.sum_congr rfl fun a _=>D.physicalTwoReads k hij {a} {a}
    _ ≤ ∑ a∈D.block k,ENNReal.ofReal (densityPinBudget k)*D.natRoulette k {a} :=
      Finset.sum_le_sum fun a ha=>mul_le_mul' (by
        rw [D.natRoulette_atom k a ha]
        exact ENNReal.ofReal_le_ofReal (D.smallAtom k a ha)) le_rfl
    _ = _ := by rw [←Finset.mul_sum,D.natRoulette_row_mass,mul_one]

theorem DensityInspectionBoard.physicalTape_eventually_injective {P : RawSubmeasure}
    (D : DensityInspectionBoard P) :
    ∀ᵐ s ∂D.physicalIndexLaw,∀ᶠ k in atTop,
      Injective (fun j : Fin (physicalWidth k)=>D.physicalRead k j s) := by
  let A (k : ℕ) : Set PhysicalIndexTape :=
    {s | ¬Injective (fun j : Fin (physicalWidth k)=>D.physicalRead k j s)}
  have hA (k : ℕ) : D.physicalIndexLaw (A k)≤ENNReal.ofReal (Solecki.dyadic (k+1)) := by
    let C (i j : Fin (physicalWidth k)) : Set PhysicalIndexTape :=
      if i=j then ∅ else {s | D.physicalRead k i s=D.physicalRead k j s}
    let μ := D.physicalIndexLaw
    have hC (i j : Fin (physicalWidth k)) :
        μ (C i j) ≤ ENNReal.ofReal (densityPinBudget k) := by
      by_cases h : i=j
      · simp [C,h]
      · simpa only [C,ite_eq_right h] using D.physicalPairCollision_bound k h
    have hSub : A k⊆⋃ i : Fin (physicalWidth k),⋃ j : Fin (physicalWidth k),C i j := by
      intro x hx
      change ¬Injective (fun j : Fin (physicalWidth k)=>D.physicalRead k j x) at hx
      simp only [Function.Injective,not_forall] at hx
      obtain ⟨i,j,hEq,hNe⟩ := hx
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,by simp [C,hEq,hNe]⟩⟩
    have hB : (↑((physicalWidth k)^2) : ℝ≥0∞)*ENNReal.ofReal (densityPinBudget k) ≤
        ENNReal.ofReal (Solecki.dyadic (k+1)) := by
      have h1 : (1:ℝ)≤(k+1:ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg k)
      have h4 : (k+1:ℝ)^4 ≤ (k+1:ℝ)^6 := pow_le_pow_right₀ h1 (by norm_num)
      have hR : (k+1:ℝ)^4*densityPinBudget k ≤ Solecki.dyadic (k+1) := by
        unfold densityPinBudget
        refine (mul_le_mul_of_nonneg_right h4 (div_nonneg (Solecki.dyadic_pos _).le (by positivity))).trans_eq ?_
        field_simp [(show (k+1:ℝ)≠0 by positivity)]
      have hh := ENNReal.ofReal_le_ofReal hR
      rw [ENNReal.ofReal_mul (by positivity : (0:ℝ)≤(k+1:ℝ)^4)] at hh
      simpa only [physicalWidth,←pow_mul,ENNReal.ofReal_pow (by positivity : 0≤(k+1:ℝ)),
        ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,ENNReal.ofReal_natCast,
        ENNReal.ofReal_one,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using hh
    refine (measure_mono hSub).trans ((measure_iUnion_fintype_le μ _).trans ?_)
    calc
      _ ≤ ∑ i : Fin (physicalWidth k),∑ j : Fin (physicalWidth k),ENNReal.ofReal (densityPinBudget k) :=
        Finset.sum_le_sum fun i _=>(measure_iUnion_fintype_le μ _).trans (Finset.sum_le_sum fun j _=>hC i j)
      _ = (↑((physicalWidth k)^2) : ℝ≥0∞)*ENNReal.ofReal (densityPinBudget k) := by
        simp [Finset.sum_const,nsmul_eq_mul,pow_two,mul_assoc]
      _ ≤ _ := hB
  have hμ : (∑' k,D.physicalIndexLaw (A k))≠⊤ :=
    ne_top_of_le_ne_top (by rw [Solecki.dyadic_tsum_offset 0]; exact ENNReal.ofReal_ne_top)
      (ENNReal.tsum_le_tsum hA)
  filter_upwards [ae_eventually_notMem hμ] with s hs
  exact hs.mono fun k hk=>Classical.not_not.mp hk

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.DensityInspectionBoard.physicalTape_eventually_injective

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Filter Function MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

universe u

/-- Square Markov with a literal real error threshold; this avoids an
independence API in the subsequent finite coordinate computation. -/
theorem tail_bound_of_square_integral {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω→ℝ} (mf : Measurable f) (hf : Integrable (fun x=>(f x)^2) μ)
    {ε C : ℝ} (hε : 0<ε) (hC : (∫ x,(f x)^2 ∂μ) ≤ C) :
    μ {x | ε≤|f x|} ≤ ENNReal.ofReal (C/ε^2) := by
  let q := (ENNReal.ofReal ε)^2
  have hq : q≠0 := by
    dsimp [q]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hε).ne'
  have hq' : q≠⊤ := by dsimp [q]; finiteness
  have hqEq : q=ENNReal.ofReal (ε^2) := (ENNReal.ofReal_pow hε.le 2).symm
  have hSub : {x | ε≤|f x|} ⊆ {x | q≤ENNReal.ofReal ((f x)^2)} := by
    intro x hx
    have hx' : ε^2≤(f x)^2 := by
      change ε≤|f x| at hx
      exact (pow_le_pow_left₀ hε.le hx 2).trans_eq (sq_abs (f x))
    change q≤ENNReal.ofReal ((f x)^2)
    rw [hqEq]
    exact ENNReal.ofReal_le_ofReal hx'
  have hMark := mul_meas_ge_le_lintegral
    (μ:=μ) (f:=fun x=>ENNReal.ofReal ((f x)^2)) (by fun_prop) q
  have hh : q * μ {x | ε≤|f x|} ≤ ENNReal.ofReal C := by
    have hm : q * μ {x | ε ≤ |f x|} ≤ q * μ {x | q≤ENNReal.ofReal ((f x)^2)} := by
      gcongr
    refine hm.trans (hMark.trans ?_)
    rw [←ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hC
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε),←hqEq]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hq) (Or.inl hq')).mpr
    (by simpa only [mul_comm] using hh)

/-- Integration of the square of a sum uses only the pairwise mixed
moments. The two independent-product readings supply those moments
later on their own physical fibers. -/
theorem integral_square_finset_diagonal {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {I : Type*} (F : Finset I) (f : I→Ω→ℝ)
    (mf : ∀ i, Measurable (f i)) (hB : ∀ i x,|f i x| ≤ 1)
    (hCross : ∀ i∈F,∀ j∈F,i≠j→ (∫ x,f i x*f j x ∂μ)=0) :
    (∫ x,(∑ i∈F,f i x)^2 ∂μ) = ∑ i∈F,∫ x,(f i x)^2 ∂μ := by
  classical
  have hi (i j : I) : Integrable (fun x=>f i x*f j x) μ := by
    apply Integrable.of_bound (μ:=μ) (C:=1) (by fun_prop)
    filter_upwards with x
    simp only [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_right (hB i x) (abs_nonneg _)).trans (by simpa using hB j x)
  have hiSum (i : I) : Integrable (fun x=>∑ j∈F,f i x*f j x) μ :=
    integrable_finsetSum F (fun j _=>hi i j)
  simp only [pow_two,Finset.sum_mul_sum,integral_finsetSum _ (fun i _=>hiSum i),
    integral_finsetSum _ (fun j _=>hi _ j)]
  apply Finset.sum_congr rfl
  intro i hI
  exact Finset.sum_eq_single_of_mem i hI (fun j hJ hj=>hCross i hI j hJ hj.symm)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

namespace InvariantsUniversality.MarkedFreeze.IdealChoice

open Set Function Filter MeasureTheory
open scoped Classical
noncomputable section

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def probIndicator (S : Set Ω) : Ω→ℝ := S.indicator fun _=>1

omit [MeasurableSpace Ω] in
theorem probIndicator_nonneg (S : Set Ω) (x : Ω) : 0≤probIndicator S x := by
  by_cases h : x∈S <;> simp [probIndicator,h]

omit [MeasurableSpace Ω] in
theorem probIndicator_le_one (S : Set Ω) (x : Ω) : probIndicator S x≤1 := by
  by_cases h : x∈S <;> simp [probIndicator,h]

theorem probIndicator_integrable {S : Set Ω} (mS : MeasurableSet S) :
    Integrable (probIndicator S) μ := (integrable_const (1:ℝ)).indicator mS

omit [IsProbabilityMeasure μ] in
theorem probIndicator_integral {S : Set Ω} (mS : MeasurableSet S) :
    (∫ x,probIndicator S x ∂μ)=μ.real S := by
  rw [probIndicator,integral_indicator mS,setIntegral_const,smul_eq_mul,mul_one]

omit [MeasurableSpace Ω] in
theorem probIndicator_inter_mul (S T : Set Ω) (x : Ω) :
    probIndicator S x * probIndicator T x = probIndicator (S∩T) x := by
  by_cases hS : x∈S <;> by_cases hT : x∈T <;> simp [probIndicator,hS,hT]

theorem centered_probIndicator_bound (S : Set Ω) (x : Ω) :
    |probIndicator S x-μ.real S|≤1 := by
  have hS₀ : 0≤μ.real S := measureReal_nonneg
  have hS₁ : μ.real S≤1 := measureReal_le_one
  rw [abs_le]
  constructor
  · linarith [probIndicator_nonneg S x]
  · linarith [probIndicator_le_one S x]

/-- Exact pairwise covariance calculation from the probabilities of
two actual events and their physical intersection. -/
theorem centered_probIndicator_pair_integral_eq_zero {S T : Set Ω}
    (mS : MeasurableSet S) (mT : MeasurableSet T)
    (hP : μ.real (S∩T)=μ.real S*μ.real T) :
    (∫ x,(probIndicator S x-μ.real S)*(probIndicator T x-μ.real T) ∂μ)=0 := by
  let c := μ.real S
  let d := μ.real T
  have hp (x : Ω) :
      (probIndicator S x-c)*(probIndicator T x-d) =
        probIndicator (S∩T) x - d*probIndicator S x - c*probIndicator T x + c*d := by
    rw [←probIndicator_inter_mul]
    ring
  change (∫ x,(probIndicator S x-c)*(probIndicator T x-d) ∂μ)=0
  simp_rw [hp]
  have hA : Integrable (probIndicator (S∩T)) μ := probIndicator_integrable (mS.inter mT)
  have hB : Integrable (fun x=>d*probIndicator S x) μ := (probIndicator_integrable mS).const_mul _
  have hC : Integrable (fun x=>c*probIndicator T x) μ := (probIndicator_integrable mT).const_mul _
  rw [integral_add (f:=fun x=>probIndicator (S∩T) x-d*probIndicator S x-c*probIndicator T x)
      (g:=fun _=>c*d) ((hA.sub hB).sub hC) (integrable_const _),
    integral_sub (f:=fun x=>probIndicator (S∩T) x-d*probIndicator S x)
      (g:=fun x=>c*probIndicator T x) (hA.sub hB) hC,
    integral_sub hA hB,integral_const_mul,integral_const_mul,
    probIndicator_integral (mS.inter mT),probIndicator_integral mS,probIndicator_integral mT]
  simp only [integral_const,probReal_univ,one_smul]
  change μ.real (S∩T) - d*c-c*d+c*d=0
  rw [hP]
  change c*d - d*c-c*d+c*d=0
  ring

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.centered_probIndicator_pair_integral_eq_zero

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Filter Function MeasureTheory
open scoped Classical ENNReal BigOperators
noncomputable section

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Pairwise mixed-moment cancellation suffices for the inverse-size
second moment. No independence is needed between different rows. -/
theorem average_square_bound {n : ℕ} (hn : 0<n)
    (g : Fin n→Ω→ℝ) (mg : ∀ i,Measurable (g i))
    (hg : ∀ i x,|g i x|≤1)
    (hCross : ∀ i j,i≠j→ (∫ x,g i x*g j x ∂μ)=0) :
    (∫ x,((∑ i,g i x)/(n : ℝ))^2 ∂μ) ≤ 1/(n : ℝ) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hQ (i : Fin n) (x : Ω) : 0 ≤ (g i x)^2 ∧ (g i x)^2 ≤ 1 := by
    refine ⟨sq_nonneg _,?_⟩
    rw [←sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hg i x) 2
  have hi (i : Fin n) : Integrable (fun x=>(g i x)^2) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x=>?_ )
    rw [Real.norm_eq_abs,abs_of_nonneg (hQ i x).1]
    exact (hQ i x).2
  have hInt (i : Fin n) : (∫ x,(g i x)^2 ∂μ) ≤ 1 := by
    have hh : (∫ x,(g i x)^2 ∂μ) ≤ ∫ _x : Ω,(1:ℝ) ∂μ :=
      integral_mono (hi i) (integrable_const _) fun x=>(hQ i x).2
    simpa using hh
  have hU := integral_square_finset_diagonal (μ:=μ) Finset.univ g mg hg
    (fun i _ j _ h=> hCross i j h)
  have hSum : (∫ x,(∑ i,g i x)^2 ∂μ) ≤ (n:ℝ) := by
    rw [hU]
    exact (Finset.sum_le_sum (fun i _=>hInt i)).trans_eq (by simp)
  simp_rw [div_pow]
  rw [integral_div]
  exact (div_le_div_of_nonneg_right hSum (sq_nonneg _)).trans_eq
    (by field_simp [hn'.ne'])

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal Topology
noncomputable section

universe u

/-- The only countable probability step in the two inspections: a
summable second-moment bound. No independence between different
blocks is required or inferred. -/
theorem ae_tendsto_zero_of_summable_square_bound {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : ℕ→Ω→ℝ} (mg : ∀ k,Measurable (g k))
    (ig : ∀ k,Integrable (fun x=>(g k x)^2) μ)
    {B : ℕ→ℝ} (hB : ∀ k,0≤B k) (hSum : Summable B)
    (hb : ∀ k,(∫ x,(g k x)^2 ∂μ)≤B k) :
    ∀ᵐ x ∂μ,Tendsto (fun k=>g k x) atTop (𝓝 0) := by
  let R (m : ℕ) := (1:ℝ)/((m:ℝ)+1)
  have hRp (m : ℕ) : 0<R m := by unfold R; positivity
  have he (m : ℕ) :
      ∀ᵐ x ∂μ,∀ᶠ k in atTop,x∉{x | R m≤|g k x|} := by
    have hSS : (∑' k : ℕ,μ {x | R m≤|g k x|}) ≠ ⊤ := by
      have hh : (∑' k : ℕ,μ {x | R m≤|g k x|}) ≤
          ∑' k : ℕ, ENNReal.ofReal (B k/(R m)^2) :=
        ENNReal.tsum_le_tsum fun k=>tail_bound_of_square_integral (mg k) (ig k) (hRp m) (hb k)
      have hS : Summable (fun k=>B k/(R m)^2) := hSum.div_const _
      exact ne_top_of_le_ne_top
        (by rw [←ENNReal.ofReal_tsum_of_nonneg (fun k=>div_nonneg (hB k) (sq_nonneg _)) hS];
            exact ENNReal.ofReal_ne_top) hh
    exact ae_eventually_notMem hSS
  filter_upwards [ae_all_iff.mpr he] with x hx
  refine Metric.tendsto_atTop.mpr fun ε hε=>?_
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx m)
  refine ⟨N,fun k hk=>?_⟩
  rw [Real.dist_eq,sub_zero]
  exact (lt_of_not_ge (hN k hk)).trans (show R m < ε from hm)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical ENNReal BigOperators
noncomputable section

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def squareWidth (k : ℕ) : ℕ := (k+1)^2

/-- The p=2 estimate is obtained directly by a finite telescoping
bound, so no p-series module or heavy analysis imports are needed. -/
theorem summable_squareWidth_inv : Summable (fun k : ℕ=>1/(squareWidth k:ℝ)) := by
  have ht (k : ℕ) : (1:ℝ)/((k:ℝ)+1)^2 ≤ 2/((k:ℝ)+1)-2/((k:ℝ)+2) := by
    let a : ℝ := (k:ℝ)+1
    have ha : 0<a := by dsimp [a]; positivity
    have ha1 : 1≤a := le_add_of_nonneg_left (Nat.cast_nonneg k)
    rw [show (k:ℝ)+2 = a+1 from by dsimp [a]; ring]
    change 1/a^2 ≤ 2/a-2/(a+1)
    rw [show 2/a-2/(a+1)=2/(a*(a+1)) from by field_simp [ha.ne',(show a+1≠0 by positivity)]; ring]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)])
  apply summable_of_sum_range_le (c:=2) (fun k=>by unfold squareWidth; positivity)
  have hR (N : ℕ) : ∑ k∈Finset.range N,(1:ℝ)/((k:ℝ)+1)^2 ≤ 2-2/((N:ℝ)+1) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      rw [show ((N+1:ℕ):ℝ)+1=(N:ℝ)+2 by push_cast; ring]
      linarith [ht N]
  intro N
  simp only [squareWidth,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  exact (hR N).trans (sub_le_self _ (by positivity))

theorem independent_indicator_averages_ae {S : (k : ℕ) → Fin (squareWidth k) → Set Ω}
    (hS : ∀ k j,MeasurableSet (S k j)) {p : ℕ→ℝ}
    (hGood : ∀ᶠ k in atTop, (∀ j, μ.real (S k j)=p k) ∧
      ∀ i j,i≠j→μ.real (S k i∩S k j)=p k*p k) :
    ∀ᵐ x ∂μ,Tendsto (fun k=>
      (∑ j,probIndicator (S k j) x)/(squareWidth k:ℝ)-p k) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hGood
  let a (k : ℕ) (x : Ω) := (∑ j,probIndicator (S k j) x)/(squareWidth k:ℝ)-p k
  let g (k : ℕ) (x : Ω) := if N≤k then a k x else 0
  have mn (k : ℕ) : 0<squareWidth k := by unfold squareWidth; positivity
  have mn' (k : ℕ) : 0<(squareWidth k : ℝ) := by exact_mod_cast mn k
  have ma (k : ℕ) : Measurable (a k) := by
    unfold a probIndicator
    exact ((Finset.measurable_sum _ (fun j _=>measurable_const.indicator (hS k j))).div_const _).sub_const _
  have mg (k : ℕ) : Measurable (g k) := by
    by_cases h : N≤k
    · simp only [g,ite_eq_left h]
      exact ma k
    · simp [g,h]
  have ha (k : ℕ) (hk : N≤k) (x : Ω) :
      a k x =
        (∑ j, (probIndicator (S k j) x - μ.real (S k j)))/(squareWidth k:ℝ) := by
    unfold a
    simp_rw [(hN k hk).1]
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    field_simp [(mn' k).ne']
  have hAB (k : ℕ) (hk : N≤k) (x : Ω) : |a k x|≤1 := by
    rw [ha k hk,abs_div,abs_of_pos (mn' k)]
    apply (div_le_iff₀ (mn' k)).mpr
    rw [one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (fun j _=> centered_probIndicator_bound (μ:=μ) (S k j) x)).trans_eq
      (by simp)
  have hGB (k : ℕ) (x : Ω) : |g k x| ≤ 1 := by
    by_cases h : N≤k
    · simpa [g,h] using hAB k h x
    · simp [g,h]
  have ig (k : ℕ) : Integrable (fun x=>(g k x)^2) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x=>?_ )
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hGB k x) 2
  let B (k : ℕ) : ℝ := 1/(squareWidth k:ℝ)
  have hB (k : ℕ) : 0≤B k := (div_pos zero_lt_one (mn' k)).le
  have hSum : Summable B := summable_squareWidth_inv
  have hInt (k : ℕ) : (∫ x,(g k x)^2 ∂μ)≤B k := by
    by_cases hk : N≤k
    · simp_rw [g,ite_eq_left hk,ha k hk]
      apply average_square_bound (mn k) _
      · exact fun j=>(measurable_const.indicator (hS k j)).sub_const _
      · exact fun j x=>centered_probIndicator_bound (μ:=μ) (S k j) x
      · intro i j hij
        apply centered_probIndicator_pair_integral_eq_zero (hS k i) (hS k j)
        rw [(hN k hk).1 i,(hN k hk).1 j]
        exact (hN k hk).2 i j hij
    · simpa [g,hk] using hB k
  filter_upwards [ae_tendsto_zero_of_summable_square_bound mg ig hB hSum hInt] with x hx
  exact hx.congr' ((eventually_ge_atTop N).mono fun k hk=>ite_eq_left hk)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.independent_indicator_averages_ae

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open Chapter8.ClassHitTests
open scoped Classical Topology ENNReal BigOperators
noncomputable section

theorem DensityInspectionBoard.natRoulette_trueBit {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (k : ℕ) (x : Cantor) :
    (D.natRoulette k).real {i : ℕ | x i=true} = D.score k x := by
  rw [measureReal_def,D.natRoulette_apply]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _=>by
    split
    · exact D.p_nonneg k i
    · exact le_rfl)]
  unfold DensityChoiceBoard.score
  exact Finset.sum_congr rfl fun i _=>by cases hi : x i <;> simp [hi]

theorem DensityInspectionBoard.physicalBefore_fixedTape_ae {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (x : Cantor) :
    ∀ᵐ s ∂D.physicalIndexLaw, Tendsto
      (fun k=>D.score k x-D.physicalMean k s x) atTop (𝓝 0) := by
  let : IsProbabilityMeasure D.physicalIndexLaw := D.physicalIndexLaw_prob
  let S : Set ℕ := {i | x i=true}
  have mS : MeasurableSet S := MeasurableSet.of_discrete
  let T (k : ℕ) (j : Fin (physicalWidth k)) := D.physicalRead k j ⁻¹' S
  have mT (k : ℕ) (j : Fin (physicalWidth k)) : MeasurableSet (T k j) :=
    mS.preimage (D.physicalRead_measurable k j)
  have hOne (k : ℕ) (j : Fin (physicalWidth k)) :
      D.physicalIndexLaw (T k j)=D.natRoulette k S :=
    (D.physicalRead_preserving k j).measure_preimage mS.nullMeasurableSet
  have hG : ∀ᶠ k in atTop,
      (∀ j,D.physicalIndexLaw.real (T k j)=D.score k x) ∧
      ∀ i j,i≠j→D.physicalIndexLaw.real (T k i∩T k j)=D.score k x*D.score k x := by
    apply Eventually.of_forall
    intro k
    refine ⟨fun j=>?_,fun i j hij=>?_⟩
    · rw [measureReal_def,hOne]
      exact D.natRoulette_trueBit k x
    · rw [measureReal_def,show D.physicalIndexLaw (T k i∩T k j) =
          D.natRoulette k S*D.natRoulette k S from D.physicalTwoReads k hij S S,
        ENNReal.toReal_mul]
      rw [←measureReal_def,D.natRoulette_trueBit]
  filter_upwards [independent_indicator_averages_ae (μ:=D.physicalIndexLaw) mT hG] with s hs
  have hm (k : ℕ) (j : Fin (physicalWidth k)) :
      probIndicator (T k j) s=(if x (D.physicalRead k j s) then (1:ℝ) else 0) := by
    by_cases h : x (D.physicalRead k j s)
    · simp [probIndicator,T,S,h]
    · simp [probIndicator,T,S,h]
  have hMean (k : ℕ) :
      (∑ j : Fin (squareWidth k),probIndicator (T k j) s)/(squareWidth k:ℝ) =
        D.physicalMean k s x := by
    change (∑ j : Fin (physicalWidth k),probIndicator (T k j) s)/(physicalWidth k:ℝ) = _
    unfold DensityInspectionBoard.physicalMean
    exact congrArg (fun a : ℝ=>a/(physicalWidth k:ℝ)) (Finset.sum_congr rfl (fun j _=>hm k j))
  have ht := hs.neg
  simpa only [hMean,neg_sub,neg_zero] using ht

theorem DensityInspectionBoard.physicalAfter_fixedInspection_ae {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (s : PhysicalIndexTape) (y : Cantor)
    (hs : ∀ᶠ k in atTop, Injective (fun j : Fin (physicalWidth k)=>D.physicalRead k j s)) :
    ∀ᵐ w ∂fairHaar, Tendsto
      (fun k=>D.physicalMean k s (rawXor w y)) atTop (𝓝 (1/2:ℝ)) := by
  let c (k : ℕ) (j : Fin (physicalWidth k)) := D.physicalRead k j s
  let A (i : ℕ) : Set Bool := {!y i}
  let V (k : ℕ) (j : Fin (physicalWidth k)) : Set Cantor := (fun w=>w (c k j)) ⁻¹' A (c k j)
  have mA (i : ℕ) : MeasurableSet (A i) := measurableSet_singleton _
  have mV (k : ℕ) (j : Fin (physicalWidth k)) : MeasurableSet (V k j) :=
    (mA _).preimage (measurable_pi_apply _)
  have hOne (k : ℕ) (j : Fin (physicalWidth k)) : fairHaar.real (V k j)=1/2 := by
    have h := (measurePreserving_eval_infinitePi (fun _ : ℕ=>tapeCoin) (c k j)).measure_preimage
      (mA (c k j)).nullMeasurableSet
    rw [measureReal_def,fairHaar_is_tapeCoinProduct]
    change (tapeCoinProduct ((fun w : Cantor=>w (c k j)) ⁻¹' A (c k j))).toReal = _
    rw [tapeCoinProduct,h]
    change (tapeCoin {!y (c k j)}).toReal=_
    rw [tapeCoin_bit_mass]
    norm_num [ENNReal.toReal_div]
  have hG : ∀ᶠ k in atTop, (∀ j,fairHaar.real (V k j)=(1/2:ℝ)) ∧
      ∀ i j,i≠j→fairHaar.real (V k i∩V k j)=(1/2:ℝ)*(1/2:ℝ) := by
    filter_upwards [hs] with k hk
    refine ⟨hOne k,fun i j hij=>?_⟩
    have hne : c k i≠c k j := fun h=>hij (hk h)
    have h := infinitePi_twoReads (fun _ : ℕ=>tapeCoin) hne (mA (c k i)) (mA (c k j))
    rw [measureReal_def,fairHaar_is_tapeCoinProduct]
    change (tapeCoinProduct {f | f (c k i)∈A (c k i) ∧ f (c k j)∈A (c k j)}).toReal=_
    rw [tapeCoinProduct,h,ENNReal.toReal_mul]
    change (tapeCoin {!y (c k i)}).toReal*(tapeCoin {!y (c k j)}).toReal=_
    rw [tapeCoin_bit_mass,tapeCoin_bit_mass]
    norm_num [ENNReal.toReal_div]
  filter_upwards [independent_indicator_averages_ae (μ:=fairHaar) mV hG] with w hw
  have hRead (k : ℕ) (j : Fin (physicalWidth k)) :
      probIndicator (V k j) w = if rawXor w y (c k j) then (1:ℝ) else 0 := by
    cases h₁ : w (c k j) <;> cases h₂ : y (c k j) <;> simp [probIndicator,V,A,rawXor,h₁,h₂]
  have hMean (k : ℕ) :
      (∑ j : Fin (squareWidth k),probIndicator (V k j) w)/(squareWidth k:ℝ) =
        D.physicalMean k s (rawXor w y) := by
    change (∑ j : Fin (physicalWidth k),probIndicator (V k j) w)/(physicalWidth k:ℝ) = _
    unfold DensityInspectionBoard.physicalMean
    exact congrArg (fun a : ℝ=>a/(physicalWidth k:ℝ))
      (Finset.sum_congr rfl (fun j _=>hRead k j))
  have h0 := hw.add (tendsto_const_nhds :
    Tendsto (fun _ : ℕ=>(1/2:ℝ)) atTop (𝓝 (1/2:ℝ)))
  simpa only [hMean,sub_add_cancel,zero_add] using h0

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.DensityInspectionBoard.physicalBefore_fixedTape_ae
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.DensityInspectionBoard.physicalAfter_fixedInspection_ae
namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open Chapter8.ClassHitTests
open scoped Classical Topology ENNReal BigOperators
noncomputable section

theorem Dscore_tendsto_half_excludes_bad {P : RawSubmeasure} (D : DensityChoiceBoard P) (x : Cantor)
    (h : Tendsto (fun k=>D.score k x) atTop (𝓝 (1/2:ℝ))) :
    x∉D.badTape := by
  intro hx
  have ht : ∀ᶠ k in atTop, |D.score k x-1/2| < (1/8:ℝ) := by
    have hh := (tendsto_order.1 ((h.sub tendsto_const_nhds).abs)).2 (1/8:ℝ)
      (by norm_num : |(1/2:ℝ)-1/2|<1/8)
    exact hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  obtain ⟨k,hk,hk'⟩ := hx 8 N
  have hQ : (1/8:ℝ) ≤ densityThreshold 8 := by norm_num [densityThreshold]
  exact not_lt_of_ge (hQ.trans hk') (hN k hk)

/-- Exact contradiction after the two probability estimates. No
choice of a new list, its ordering, or an index across samples is
assumed: equality of ranges suffices pointwise. -/
theorem DensityInspectionBoard.no_choice_after_swap {P : RawSubmeasure}
    (D : DensityInspectionBoard P) (ν : Measure (PhysicalIndexTape))
    [IsProbabilityMeasure ν] {f : Cantor→ℕ→Cantor}
    (hInv : ∀ x x',idealE P x x' → range (f x)=range (f x'))
    (hChoice : ∀ x j, rawXor x (f x j) ∈ D.toDensityChoiceBoard.badTape)
    (before :
      ∀ᵐ p ∂ν.prod (fairHaar.prod fairHaar),∀ j, Tendsto
        (fun k=>D.score k (rawXor p.2.1 (f p.2.1 j)) -
          D.physicalMean k p.1 (rawXor p.2.1 (f p.2.1 j))) atTop (𝓝 0))
    (after :
      ∀ᵐ p ∂ν.prod (fairHaar.prod fairHaar),∀ j, Tendsto
        (fun k=>D.physicalMean k p.1
          (rawXor (physicalMaskedSwap (D.physicalMask p.1) p.2).2
            (f (physicalMaskedSwap (D.physicalMask p.1) p.2).1 j))) atTop (𝓝 (1/2:ℝ))) :
    False := by
  obtain ⟨p,hb,ha⟩ := (before.and after).exists
  let s := p.1
  let x := p.2.1
  let w := p.2.2
  let x' := (physicalMaskedSwap (D.physicalMask s) (x,w)).1
  have hh : f x 0 ∈ range (f x') :=
    hInv x x' (D.physicalSwap_related s x w) ▸ mem_range_self 0
  obtain ⟨j,hj⟩ := hh
  have hA := ha j
  change Tendsto (fun k=>D.physicalMean k s
    (rawXor (physicalMaskedSwap (D.physicalMask s) (x,w)).2 (f x' j))) atTop (𝓝 (1/2:ℝ)) at hA
  rw [hj] at hA
  simp_rw [D.physicalSwap_read_mean] at hA
  have hB := hb 0
  change Tendsto (fun k=>D.score k (rawXor x (f x 0)) -
    D.physicalMean k s (rawXor x (f x 0))) atTop (𝓝 0) at hB
  have ht := hB.add hA
  have hS : Tendsto (fun k=>D.score k (rawXor x (f x 0))) atTop (𝓝 (1/2:ℝ)) := by
    simpa only [sub_add_cancel,zero_add] using ht
  exact (Dscore_tendsto_half_excludes_bad D.toDensityChoiceBoard _ hS) (hChoice x 0)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.DensityInspectionBoard.no_choice_after_swap
namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open Chapter8.ClassHitTests
open scoped Classical Topology ENNReal BigOperators
noncomputable section

universe u v w

theorem measurableSet_real_convergence_list {Ω : Type u} [MeasurableSpace Ω]
    (g : ℕ→ℕ→Ω→ℝ) (mg : ∀ j k,Measurable (g j k)) (r : ℝ) :
    MeasurableSet {z : Ω | ∀ j,Tendsto (fun k=>g j k z) atTop (𝓝 r)} := by
  have he : {z : Ω | ∀ j,Tendsto (fun k=>g j k z) atTop (𝓝 r)} =
      ⋂ j : ℕ,{z : Ω | Tendsto (fun k=>g j k z) atTop (𝓝 r)} := by
    ext z
    change (∀ j,Tendsto (fun k=>g j k z) atTop (𝓝 r)) ↔ _
    exact ⟨fun h=>Set.mem_iInter.mpr (fun j=>h j),fun h j=>Set.mem_iInter.mp h j⟩
  rw [he]
  exact MeasurableSet.iInter (fun j=>measurableSet_tendsto_fun (mg j) measurable_const)

theorem ae_firstTwo_of_fixed_second {A : Type u} {B : Type v} {C : Type w}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure A} {ν : Measure B} {ξ : Measure C}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (F : A→B→Prop) (mF : MeasurableSet {z : A×B | F z.1 z.2})
    (h : ∀ b,∀ᵐ a ∂μ,F a b) :
    ∀ᵐ z ∂μ.prod (ν.prod ξ),F z.1 z.2.1 := by
  have hs : ∀ᵐ a ∂μ,∀ᵐ b ∂ν,F a b :=
    (Measure.ae_ae_comm mF).mpr (Eventually.of_forall h)
  have mG : MeasurableSet {z : A×(B×C) | F z.1 z.2.1} :=
    mF.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  apply (Measure.ae_prod_iff_ae_ae mG).mpr
  filter_upwards [hs] with a ha
  exact (measurePreserving_fst (μ:=ν) (ν:=ξ)).quasiMeasurePreserving.ae ha

theorem ae_three_of_fixed_middle {A : Type u} {B : Type v} {C : Type w}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure A} {ν : Measure B} {ξ : Measure C}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (F : A→B→C→Prop) (mF : MeasurableSet {z : A×(B×C) | F z.1 z.2.1 z.2.2})
    {G : A→Prop} (hs : ∀ᵐ a ∂μ,G a)
    (h : ∀ a,G a → ∀ b,∀ᵐ c ∂ξ,F a b c) :
    ∀ᵐ z ∂μ.prod (ν.prod ξ),F z.1 z.2.1 z.2.2 := by
  apply (Measure.ae_prod_iff_ae_ae mF).mpr
  filter_upwards [hs] with a ha
  have mG : MeasurableSet {z : B×C | F a z.1 z.2} :=
    mF.preimage measurable_prodMk_left
  exact (Measure.ae_prod_iff_ae_ae mG).mpr (Eventually.of_forall (h a ha))

set_option maxHeartbeats 550000 in
theorem DensityInspectionBoard.ae_before_list {P : RawSubmeasure} (D : DensityInspectionBoard P)
    {f : Cantor→ℕ→Cantor} (mf : Measurable f) :
    ∀ᵐ z ∂D.physicalIndexLaw.prod (fairHaar.prod fairHaar),∀ j, Tendsto
      (fun k=>D.score k (rawXor z.2.1 (f z.2.1 j)) -
        D.physicalMean k z.1 (rawXor z.2.1 (f z.2.1 j))) atTop (𝓝 0) := by
  let : IsProbabilityMeasure D.physicalIndexLaw := D.physicalIndexLaw_prob
  let F (s : PhysicalIndexTape) (x : Cantor) : Prop := ∀ j, Tendsto
      (fun k=>D.score k (rawXor x (f x j)) -
        D.physicalMean k s (rawXor x (f x j))) atTop (𝓝 0)
  have mF : MeasurableSet {p : PhysicalIndexTape×Cantor | F p.1 p.2} := by
    let g (j k : ℕ) (p : PhysicalIndexTape×Cantor) :=
      D.score k (rawXor p.2 (f p.2 j))-D.physicalMean k p.1 (rawXor p.2 (f p.2 j))
    have mg (j k : ℕ) : Measurable (g j k) := by
      have mX : Measurable (fun p : PhysicalIndexTape×Cantor=>rawXor p.2 (f p.2 j)) :=
        rawXor_cont.measurable.comp (measurable_snd.prodMk
          (((measurable_pi_apply j).comp mf).comp measurable_snd))
      exact ((D.score_continuous k).measurable.comp mX).sub
        ((D.physicalMean_measurable k).comp (measurable_fst.prodMk mX))
    exact measurableSet_real_convergence_list g mg 0
  apply ae_firstTwo_of_fixed_second (μ:=D.physicalIndexLaw) (ν:=fairHaar) (ξ:=fairHaar) F mF
  intro x
  exact ae_all_iff.mpr (fun j=>D.physicalBefore_fixedTape_ae (rawXor x (f x j)))

set_option maxHeartbeats 550000 in
theorem DensityInspectionBoard.ae_afterSwapped_list {P : RawSubmeasure} (D : DensityInspectionBoard P)
    {f : Cantor→ℕ→Cantor} (mf : Measurable f) :
    ∀ᵐ z ∂D.physicalIndexLaw.prod (fairHaar.prod fairHaar),∀ j, Tendsto
      (fun k=>D.physicalMean k z.1
        (rawXor (physicalMaskedSwap (D.physicalMask z.1) z.2).2
          (f (physicalMaskedSwap (D.physicalMask z.1) z.2).1 j))) atTop (𝓝 (1/2:ℝ)) := by
  let : IsProbabilityMeasure D.physicalIndexLaw := D.physicalIndexLaw_prob
  let F (s : PhysicalIndexTape) (x w : Cantor) : Prop := ∀ j,Tendsto
    (fun k=>D.physicalMean k s (rawXor w (f x j))) atTop (𝓝 (1/2:ℝ))
  have mF : MeasurableSet {z : PhysicalIndexTape×(Cantor×Cantor) | F z.1 z.2.1 z.2.2} := by
    let g (j k : ℕ) (z : PhysicalIndexTape×(Cantor×Cantor)) :=
      D.physicalMean k z.1 (rawXor z.2.2 (f z.2.1 j))
    have mg (j k : ℕ) : Measurable (g j k) := by
      have mX : Measurable (fun p : PhysicalIndexTape×(Cantor×Cantor)=>rawXor p.2.2 (f p.2.1 j)) :=
        rawXor_cont.measurable.comp ((measurable_snd.comp measurable_snd).prodMk
          (((measurable_pi_apply j).comp mf).comp (measurable_fst.comp measurable_snd)))
      exact (D.physicalMean_measurable k).comp (measurable_fst.prodMk mX)
    exact measurableSet_real_convergence_list g mg (1/2)
  have hF : ∀ᵐ z ∂D.physicalIndexLaw.prod (fairHaar.prod fairHaar),F z.1 z.2.1 z.2.2 :=
    ae_three_of_fixed_middle (μ:=D.physicalIndexLaw) (ν:=fairHaar) (ξ:=fairHaar) F mF
      D.physicalTape_eventually_injective
      (fun s hs x=>ae_all_iff.mpr (fun j=>D.physicalAfter_fixedInspection_ae s (f x j) hs))
  exact (skewsPhysicalMaskedSwap_preserves D.physicalIndexLaw D.physicalMask
    D.physicalMask_measurable).quasiMeasurePreserving.ae hF

theorem DensityInspectionBoard.no_invariant_choice_actual {P : RawSubmeasure}
    (D : DensityInspectionBoard P) :
    ¬HasCountableChoice (idealE P) (hitField D.toDensityChoiceBoard.badTape) := by
  rintro ⟨f,mf,hChoice,hInv⟩
  let : IsProbabilityMeasure D.physicalIndexLaw := D.physicalIndexLaw_prob
  exact D.no_choice_after_swap D.physicalIndexLaw hInv hChoice
    (D.ae_before_list mf) (D.ae_afterSwapped_list mf)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.DensityInspectionBoard.no_invariant_choice_actual
namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open Chapter8.ClassHitTests
open scoped Classical Topology ENNReal BigOperators
noncomputable section

/-- The marker is genuinely Haar-null. Reuses both inspections for the one
constant label; invariance of a chosen field is not used here. -/
theorem DensityInspectionBoard.badTape_haar_null {P : RawSubmeasure}
    (D : DensityInspectionBoard P) :
    fairHaar D.toDensityChoiceBoard.badTape = 0 := by
  let : IsProbabilityMeasure D.physicalIndexLaw := D.physicalIndexLaw_prob
  let z : Cantor := fun _=>false
  let f : Cantor→ℕ→Cantor := fun _ _=>z
  have mf : Measurable f := measurable_const
  have e0 (x : Cantor) : rawXor x z = x := by
    funext i
    cases h : x i <;> simp [rawXor,z,h]
  have h := (D.ae_before_list mf).and (D.ae_afterSwapped_list mf)
  let ν := D.physicalIndexLaw.prod (fairHaar.prod fairHaar)
  let pr : PhysicalIndexTape×(Cantor×Cantor) → Cantor := fun p=>p.2.1
  have hpr : MeasurePreserving pr ν fairHaar :=
    (measurePreserving_fst (μ:=fairHaar) (ν:=fairHaar)).comp
      (measurePreserving_snd (μ:=D.physicalIndexLaw) (ν:=fairHaar.prod fairHaar))
  have hn : ∀ᵐ p ∂ν,pr p∉D.toDensityChoiceBoard.badTape := by
    filter_upwards [h] with p hp
    have hb := hp.1 0
    have ha := hp.2 0
    change Tendsto (fun k=>D.score k (rawXor p.2.1 z) -
      D.physicalMean k p.1 (rawXor p.2.1 z)) atTop (𝓝 0) at hb
    change Tendsto (fun k=>D.physicalMean k p.1
      (rawXor (physicalMaskedSwap (D.physicalMask p.1) p.2).2 z)) atTop (𝓝 (1/2:ℝ)) at ha
    have he (k : ℕ) := D.physicalSwap_read_mean p.1 p.2.1 p.2.2 z k
    simp_rw [e0] at he hb
    simp_rw [e0, he] at ha
    have hS : Tendsto (fun k=>D.score k (pr p)) atTop (𝓝 (1/2:ℝ)) := by
      simpa only [pr,sub_add_cancel,zero_add] using hb.add ha
    exact Dscore_tendsto_half_excludes_bad D.toDensityChoiceBoard (pr p) hS
  have hback := (ae_map_iff hpr.measurable.aemeasurable
    D.toDensityChoiceBoard.badTape_borel.compl).mpr hn
  rw [hpr.map_eq] at hback
  simpa only [not_not,Set.ofPred_mem_eq] using (ae_iff.mp hback)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice
namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure ExhaustionMass)
open scoped Classical Topology ENNReal
noncomputable section

/-- The actual first branch of the category obstruction, including
everywhere invariance and category largeness. The certificate is
constructed from a dominated finite-weight board. -/
theorem positiveTailWeights_category_obstruction {M : ExhaustionMass}
    (W : PositiveTailWeights M) (hTall : TallOn M.Exh univ) :
    ∃ H : Set Cantor, MeasurableSet H ∧ H∈residual Cantor ∧ fairHaar H=0 ∧
      (∀ x y,idealE (realMass_asRaw M) x y→(x∈H↔y∈H)) ∧
      ¬HasCountableChoice (idealE (realMass_asRaw M)) (hitField H) := by
  obtain ⟨D⟩ := W.inspectionBoard_exists hTall
  let B := D.toDensityChoiceBoard
  exact ⟨B.badTape,B.badTape_borel,B.badTape_comeager,D.badTape_haar_null,
    fun _ _ h=>B.badTape_invariant h,D.no_invariant_choice_actual⟩

theorem positiveTailWeights_no_choiceC {M : ExhaustionMass}
    (W : PositiveTailWeights M) (hTall : TallOn M.Exh univ) :
    ¬ChoiceC.{0,0} (idealE (realMass_asRaw M)) := by
  let : PolishSpace Cantor := PolishSpace.mk
  obtain ⟨H,hB,hR,_,hInv,hN⟩ := positiveTailWeights_category_obstruction W hTall
  intro C
  exact hN (C Cantor (hitField H) (hitField_borel hB)
    (fun x y h=>hitField_invariant _ hInv h) (fun x=>
      not_isMeagre_of_mem_residual (hitField_sections_comeager hR x)))

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.positiveTailWeights_category_obstruction


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology ENNReal BigOperators
noncomputable section

/-- On a finite carrier, greedily absorb probability weight into a
cheap set; the exact remaining weighted mass is dominated by the
original submeasure. This is a finite statement, not a countable
measurability/dichotomy hypothesis. -/
theorem finite_low_cost_residual_domination {I : Type*} [Fintype I] [DecidableEq I]
    (c : Finset I→ℝ) (hEmpty : c ∅=0) (hMono : Monotone c)
    (hSubadd : ∀ A B,c (A∪B) ≤ c A+c B)
    (p : I→ℝ) {δ : ℝ} (_hδ : 0 < δ) :
    ∃ B : Finset I, c B ≤ δ * (∑ i∈B,p i) ∧
      ∀ A : Finset I, (∑ i∈A,(if i∈B then 0 else δ*p i)) ≤ c A := by
  let Good := (Finset.univ : Finset (Finset I)).filter (fun B=>c B≤δ*(∑ i∈B,p i))
  have hGood : Good.Nonempty := ⟨∅,by simp [Good,hEmpty]⟩
  obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image Good Finset.card hGood
  have hb : c B≤δ*(∑ i∈B,p i) := (Finset.mem_filter.mp hB).2
  refine ⟨B,hb,fun A=>?_⟩
  have hpart : δ * (∑ i∈A\B,p i) ≤ c (A\B) := by
    by_contra! h
    have hAB : Disjoint B (A\B) := Finset.disjoint_left.mpr (by
      intro i hiB hiAB
      exact (Finset.mem_sdiff.mp hiAB).2 hiB)
    have hGood' : B∪(A\B)∈Good := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [Finset.sum_union hAB,mul_add]
      exact (hSubadd _ _).trans (add_le_add hb h.le)
    have hCard := hmax _ hGood'
    rw [Finset.card_union_of_disjoint hAB] at hCard
    have hEmpty' : A\B=∅ := Finset.card_eq_zero.mp (by omega)
    rw [hEmpty',hEmpty,Finset.sum_empty,mul_zero] at h
    exact (lt_irrefl _ h)
  have hesum : (∑ i∈A,(if i∈B then 0 else δ*p i))=δ*(∑ i∈A\B,p i) := by
    rw [Finset.mul_sum]
    have hEq : A\B = A.filter (fun i=>i∉B) := by ext i; simp
    rw [hEq,Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _=>?_
    by_cases h : i∈B <;> simp [h]
  rw [hesum]
  exact hpart.trans (hMono Finset.sdiff_subset)

theorem finite_low_cost_covers_weight {I : Type*} [Fintype I] [DecidableEq I]
    (c : Finset I→ℝ) (hEmpty : c ∅=0) (hMono : Monotone c)
    (hSubadd : ∀ A B,c (A∪B) ≤ c A+c B)
    (δ : ℝ) (hδ : 0<δ)
    (hSmall : ∀ w : I→ℝ, (∀ i,0≤w i) → (∀ A : Finset I,(∑ i∈A,w i)≤c A) →
      (∑ i,w i)≤δ/8)
    (p : I→ℝ) (hp : ∀ i,0≤p i) (hTotal : (∑ i,p i)=1) :
    ∃ B : Finset I,c B≤δ ∧ 7/8 ≤ ∑ i∈B,p i := by
  obtain ⟨B,hB,hRem⟩ := finite_low_cost_residual_domination c hEmpty hMono hSubadd p hδ
  have hWeight (i : I) : 0≤(if i∈B then 0 else δ*p i) := by
    split
    · exact le_rfl
    · exact mul_nonneg hδ.le (hp i)
  have hBound := hSmall _ hWeight hRem
  have heq : (∑ i, (if i∈B then 0 else δ*p i)) = δ * (∑ i∈Finset.univ\B,p i) := by
    rw [Finset.mul_sum]
    have hEq : Finset.univ\B = Finset.univ.filter (fun i=>i∉B) := by ext i; simp
    rw [hEq,Finset.sum_filter]
    exact Finset.sum_congr rfl (fun i _=>by by_cases h : i∈B <;> simp [h])
  rw [heq] at hBound
  have hpRem : (∑ i∈Finset.univ\B,p i)≤1/8 := by
    by_contra! hv
    have hm := mul_lt_mul_of_pos_left hv hδ
    have he : δ * (1/8:ℝ)=δ/8 := by ring
    rw [he] at hm
    exact not_lt_of_ge hBound hm
  have hdecomp : (∑ i∈Finset.univ\B,p i)+(∑ i∈B,p i)=1 := by
    rw [Finset.sum_sdiff (Finset.subset_univ B),hTotal]
  exact ⟨B,hB.trans (by
    have hb : (∑ i∈B,p i)≤1 := by
      linarith [Finset.sum_nonneg (s:=Finset.univ\B) (f:=p) (fun i _=>hp i)]
    exact (mul_le_mul_of_nonneg_left hb hδ.le).trans_eq (mul_one _)),by linarith⟩

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.finite_low_cost_residual_domination
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.finite_low_cost_covers_weight

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace
open scoped Classical Topology BigOperators
noncomputable section

def finsetBits {I : Type*} [DecidableEq I] (A : Finset I) (i : I) : ℝ := if i∈A then 1 else 0

theorem linear_pi_weighted_sum {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I→ℝ) →L[ℝ] ℝ) (x : I→ℝ) :
    f x = ∑ i,x i * f (Pi.single i 1) := by
  have h : (∑ i, x i • Pi.single i (1:ℝ))=x := by
    funext j
    simp [Pi.single_apply]
  calc
    f x = f (∑ i, x i • Pi.single i (1:ℝ)) := congrArg f h.symm
    _ = _ := by simp [map_sum,map_smul,smul_eq_mul]

theorem weighted_separation_extract_cover {I : Type*} [Fintype I] [DecidableEq I]
    (c : Finset I→ℝ) (hEmpty : c ∅=0) (hMono : Monotone c)
    (hSubadd : ∀ A B,c (A∪B) ≤ c A+c B)
    (δ : ℝ) (hδ : 0<δ)
    (hSmall : ∀ w : I→ℝ, (∀ i,0≤w i) → (∀ A : Finset I,(∑ i∈A,w i)≤c A) →
      (∑ i,w i)≤δ/8) :
    ∃ v ∈ convexHull ℝ (finsetBits '' {A : Finset I | c A≤δ}),
      ∀ i, (3/4:ℝ)≤v i := by
  let S : Set (I→ℝ) := finsetBits '' {A : Finset I | c A≤δ}
  let T : Set (I→ℝ) := {x | ∀ i, (3/4:ℝ)≤x i}
  let b : I→ℝ := fun _=>3/4
  have hb : b∈T := fun _=>le_rfl
  have hF : S.Finite := (Set.toFinite _).image _
  have hC : Convex ℝ T := by
    intro x hx y hy a d ha hd had i
    change (3/4:ℝ) ≤ a*x i+d*y i
    have h₁ := mul_le_mul_of_nonneg_left (hx i) ha
    have h₂ := mul_le_mul_of_nonneg_left (hy i) hd
    linarith
  have hT : T = ⋂ i : I,{x : I→ℝ | (3/4:ℝ) ≤ x i} := by
    ext x
    simp [T]
  have hClosed : IsClosed T := by
    rw [hT]
    exact isClosed_iInter fun i=>isClosed_le continuous_const (continuous_apply i)
  by_contra! hn
  have hSep : Disjoint (convexHull ℝ S) T := Set.disjoint_left.mpr (by
    intro x hx ht
    obtain ⟨i,hi⟩ := hn x hx
    exact (not_lt_of_ge (ht i)) hi)
  obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ S)
    (hF.isCompact_convexHull ℝ) hC hClosed hSep
  let w (i : I) : ℝ := f (Pi.single i 1)
  have hW (i : I) : 0≤ w i := by
    by_contra! hi
    let a := (f b-v+1)/(-w i)
    have ha : 0≤a := by
      apply div_nonneg _ (neg_pos.mpr hi).le
      linarith [hv b hb]
    let e : I→ℝ := Pi.single i 1
    have hb' : b + a • e ∈ T := by
      intro j
      change (3/4:ℝ) ≤ 3/4+a*e j
      apply le_add_of_nonneg_right
      exact mul_nonneg ha (by by_cases hj : j=i <;> simp [e,hj])
    have ht := hv _ hb'
    rw [map_add,map_smul,smul_eq_mul] at ht
    change v < f b + a*w i at ht
    have hh : a*w i=-(f b-v+1) := by
      dsimp [a]
      field_simp [hi.ne]
    rw [hh] at ht
    linarith
  have hzero : (0 : I→ℝ)∈convexHull ℝ S := by
    apply subset_convexHull ℝ S
    exact ⟨∅,by simp [hEmpty,hδ.le],funext fun _=>by simp [finsetBits]⟩
  have hu0 : 0<u := by simpa using hu _ hzero
  have hfB : f b = (3/4:ℝ)*(∑ i,w i) := by
    rw [linear_pi_weighted_sum,Finset.mul_sum]
  have hwSum : 0<(∑ i,w i) := by
    have h := hv b hb
    rw [hfB] at h
    linarith
  let p (i : I) := w i / (∑ j,w j)
  have hp (i : I) : 0≤p i := div_nonneg (hW i) hwSum.le
  have hpSum : (∑ i,p i)=1 := by
    simp only [p,←Finset.sum_div,div_self hwSum.ne']
  obtain ⟨A,hAc,hAp⟩ := finite_low_cost_covers_weight c hEmpty hMono hSubadd δ hδ hSmall p hp hpSum
  have hA : finsetBits A∈convexHull ℝ S := subset_convexHull ℝ S ⟨A,hAc,rfl⟩
  have hA' : f (finsetBits A) = ∑ i∈A,w i := by
    rw [linear_pi_weighted_sum]
    change (∑ i,(if i∈A then (1:ℝ) else 0)*w i)=(∑ i∈A,w i)
    simp only [ite_mul,one_mul,zero_mul,←Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
  have hAp' : (7/8:ℝ)*(∑ i,w i)≤∑ i∈A,w i := by
    simp only [p,←Finset.sum_div] at hAp
    exact (le_div_iff₀ hwSum).mp hAp
  have h := hu _ hA
  rw [hA'] at h
  have hbb := hv b hb
  rw [hfB] at hbb
  linarith

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.weighted_separation_extract_cover

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function MeasureTheory
open Submeasure (RawSubmeasure ExhaustionMass)
open JPCube (Cantor)
open scoped Classical ENNReal BigOperators
noncomputable section

def blockMass (M : ExhaustionMass) (F : Finset ℕ) (B : Finset F) : ℝ :=
  M.mass (Subtype.val '' (B : Set F))

theorem blockMass_empty (M : ExhaustionMass) (F : Finset ℕ) : blockMass M F ∅=0 := by
  simp [blockMass,M.empty]

theorem blockMass_mono (M : ExhaustionMass) (F : Finset ℕ) : Monotone (blockMass M F) := by
  intro B C h
  exact M.mono (Set.image_mono (by exact_mod_cast h))

theorem blockMass_subadd (M : ExhaustionMass) (F : Finset ℕ) (B C : Finset F) :
    blockMass M F (B∪C) ≤ blockMass M F B+blockMass M F C := by
  simp only [blockMass,Finset.coe_union,Set.image_union]
  exact M.subadd _ _

def extendBlockWeight (F : Finset ℕ) (w : F→ℝ) (i : ℕ) : ℝ :=
  if hi : i ∈ F then w ⟨i,hi⟩ else 0

theorem blockWeight_sum_eq (F : Finset ℕ) (w : F→ℝ) (B : Finset ℕ) :
    (∑ i∈B,extendBlockWeight F w i) = ∑ i∈B.subtype (·∈F),w i := by
  have e : (∑ i∈B.subtype (·∈F),extendBlockWeight F w i.val) =
      ∑ i∈B with i∈F,extendBlockWeight F w i :=
    Finset.sum_subtype_eq_sum_filter (s:=B) (p:=fun i=>i∈F) (extendBlockWeight F w)
  -- Work from the filter equality using the fact that off F the weight is exactly zero.
  have hF : (∑ i∈B,extendBlockWeight F w i) =
      ∑ i∈B with i∈F,extendBlockWeight F w i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i∈F <;> simp [extendBlockWeight,hi]
  calc
    _ = _ := hF
    _ = _ := e.symm
    _ = _ := Finset.sum_congr rfl (fun i _=>by simp [extendBlockWeight,i.property])

theorem extendBlockWeight_dom (M : ExhaustionMass) (F : Finset ℕ) (w : F→ℝ)
    (hw : ∀ i,0≤w i)
    (hdom : ∀ A : Finset F,(∑ i∈A,w i)≤blockMass M F A) :
    DomWeight M (extendBlockWeight F w) := by
  refine ⟨fun i=>?_,fun B=>?_⟩
  · by_cases hi : i∈F
    · simpa only [extendBlockWeight,dite_eq_left hi] using hw ⟨i,hi⟩
    · simp only [extendBlockWeight,dite_eq_right hi,le_rfl]
  · rw [blockWeight_sum_eq]
    exact (hdom _).trans (M.mono (fun _ h=>by
      obtain ⟨j,hj,rfl⟩ := h
      exact Finset.mem_subtype.mp hj))

theorem LowDomBlockBank.lowOnSubtype {M : ExhaustionMass} (B : LowDomBlockBank M)
    (k : ℕ) (w : B.F k→ℝ) (hw : ∀ i,0≤w i)
    (hdom : ∀ A : Finset (B.F k),(∑ i∈A,w i)≤blockMass M (B.F k) A) :
    (∑ i,w i)≤cheapBudget k/8 := by
  have h := B.hLow k _ (extendBlockWeight_dom M (B.F k) w hw hdom)
  rw [blockWeight_sum_eq] at h
  have he : (B.F k).subtype (·∈B.F k) = Finset.univ := by
    ext i
    exact iff_of_true (Finset.mem_subtype.mpr i.property) (Finset.mem_univ _)
  rwa [he] at h

end
end InvariantsUniversality.MarkedFreeze.IdealChoice


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function MeasureTheory
open Submeasure (RawSubmeasure ExhaustionMass)
open JPCube (Cantor)
open scoped Classical ENNReal BigOperators
noncomputable section

/-- The finite probability ledger extracted from the actual convex hull,
before any product or masking is formed. -/
structure FiniteCheapLottery (M : ExhaustionMass) (F : Finset ℕ) (δ : ℝ) where
  tickets : Type
  finite : Fintype tickets
  w : tickets→ℝ
  nonneg : ∀ t,0≤w t
  total : (∑ t ∈ @Finset.univ tickets finite, w t)=1
  chosen : tickets→Finset F
  cheap : ∀ t,blockMass M F (chosen t) ≤ δ
  high : ∀ i : F,(3/4:ℝ)≤ ∑ t ∈ @Finset.univ tickets finite,w t*finsetBits (chosen t) i

theorem LowDomBlockBank.finite_lottery {M : ExhaustionMass} (B : LowDomBlockBank M) (k : ℕ) :
    Nonempty (FiniteCheapLottery M (B.F k) (cheapBudget k)) := by
  obtain ⟨v,hV,hi⟩ := weighted_separation_extract_cover (blockMass M (B.F k))
    (blockMass_empty M (B.F k)) (blockMass_mono M (B.F k))
    (blockMass_subadd M (B.F k)) (cheapBudget k) (cheapBudget_pos k)
    (B.lowOnSubtype k)
  obtain ⟨T,fT,w,z,hw,hw1,hz,hEq⟩ := mem_convexHull_iff_exists_fintype.mp hV
  let := fT
  choose A hAc hA using hz
  refine ⟨⟨T,fT,w,hw,hw1,A,hAc,fun i=>?_⟩⟩
  have hh : (∑ t,w t*finsetBits (A t) i)=v i := by
    rw [←hEq,Finset.sum_apply]
    exact Finset.sum_congr rfl fun t _=>congrArg (fun u : B.F k→ℝ=>w t*u i) (hA t)
  exact hh.symm ▸ hi i

abbrev FiniteCheapLottery.space {M : ExhaustionMass} {F : Finset ℕ} {δ : ℝ}
    (L : FiniteCheapLottery M F δ) : MeasurableSpace L.tickets := ⊤

def FiniteCheapLottery.law {M : ExhaustionMass} {F : Finset ℕ} {δ : ℝ}
    (L : FiniteCheapLottery M F δ) : @Measure L.tickets L.space :=
  let : MeasurableSpace L.tickets := L.space
  Measure.sum fun t : L.tickets=> ENNReal.ofReal (L.w t) • Measure.dirac t

theorem FiniteCheapLottery.law_apply {M : ExhaustionMass} {F : Finset ℕ} {δ : ℝ}
    (L : FiniteCheapLottery M F δ) (S : Set L.tickets) :
    L.law S = ENNReal.ofReal
      (∑ t ∈ @Finset.univ L.tickets L.finite,if t∈S then L.w t else 0) := by
  let := L.finite
  let : MeasurableSpace L.tickets := L.space
  have mS : MeasurableSet S := trivial
  rw [FiniteCheapLottery.law,Measure.sum_apply _ mS,tsum_fintype,ENNReal.ofReal_sum_of_nonneg]
  · exact Finset.sum_congr rfl fun t _=>by
      rw [Measure.smul_apply,Measure.dirac_apply' _ mS]
      by_cases h : t∈S <;> simp [h]
  · intro t _
    split
    · exact L.nonneg t
    · exact le_rfl

theorem FiniteCheapLottery.law_probability {M : ExhaustionMass} {F : Finset ℕ} {δ : ℝ}
    (L : FiniteCheapLottery M F δ) : IsProbabilityMeasure L.law := by
  let := L.finite
  constructor
  rw [L.law_apply]
  simp only [mem_univ,ite_true,L.total,ENNReal.ofReal_one]

/-- The decoded support is the same physical subset on which the
submeasure cost was certified. -/
def FiniteCheapLottery.readMask {M : ExhaustionMass} {F : Finset ℕ} {δ : ℝ}
    (L : FiniteCheapLottery M F δ) (t : L.tickets) : Cantor :=
  fun i=>decide (i∈Subtype.val '' (L.chosen t : Set F))

theorem FiniteCheapLottery.mask_support {M : ExhaustionMass} {F : Finset ℕ} {δ : ℝ}
    (L : FiniteCheapLottery M F δ) (t : L.tickets) :
    support (L.readMask t)=Subtype.val '' (L.chosen t : Set F) := by
  ext i
  simp [FiniteCheapLottery.readMask,support]

theorem FiniteCheapLottery.miss_le {M : ExhaustionMass} {F : Finset ℕ} {δ : ℝ}
    (L : FiniteCheapLottery M F δ) (i : F) :
    L.law {t | L.readMask t i.val=false} ≤ (4⁻¹ : ℝ≥0∞) := by
  let := L.finite
  have he (t : L.tickets) :
      L.readMask t i.val=false ↔ i ∉ L.chosen t := by
    change (decide (i.val ∈ Subtype.val '' (L.chosen t : Set F))=false) ↔ _
    rw [decide_eq_false_iff_not]
    exact not_congr ⟨fun ⟨j,hj,hj'⟩ => (Subtype.ext hj') ▸ hj,
      fun hj=>⟨i,hj,rfl⟩⟩
  rw [L.law_apply]
  have e :
      (∑ t,if t∈{t | L.readMask t i.val=false} then L.w t else 0)+
        (∑ t, L.w t*finsetBits (L.chosen t) i)=1 := by
    rw [←Finset.sum_add_distrib,←L.total]
    apply Finset.sum_congr rfl
    intro t _
    change (if L.readMask t i.val=false then L.w t else 0)+
      L.w t*finsetBits (L.chosen t) i=L.w t
    by_cases h : i∈L.chosen t
    · rw [ite_eq_right (fun hm=> (he t).mp hm h)]
      simp [finsetBits,h]
    · rw [ite_eq_left ((he t).mpr h)]
      simp [finsetBits,h]
  have hh :
      (∑ t,if t∈{t | L.readMask t i.val=false} then L.w t else 0)≤(1/4:ℝ) :=
    by linarith [L.high i]
  refine (ENNReal.ofReal_le_ofReal (show _≤(1/4:ℝ) from ?_)).trans_eq ?_
  · refine (le_of_eq (Finset.sum_congr rfl ?_)).trans hh
    intro t _
    by_cases ht : t∈{t | L.readMask t i.val=false} <;> simp [ht]
  · rw [one_div,ENNReal.ofReal_inv_of_pos (by positivity : (0:ℝ)<4)]
    norm_num

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Classical ENNReal Topology
open JPCube (Cantor)
open Submeasure (RawSubmeasure ExhaustionMass)
noncomputable section

universe u

/-- Actual one-parameter family of physical block samples. The source
law is only used inside each block's probability bound; different
blocks may use the same parameter with arbitrary dependence. -/
structure CheapBlockMasks {A : Type u} [MeasurableSpace A]
    (P : RawSubmeasure) (ν : Measure A) where
  block : ℕ→Finset ℕ
  disjoint_block : Pairwise (Disjoint on fun k=>(block k : Set ℕ))
  pick : ℕ→A→Cantor
  mPick : ∀ k,Measurable (pick k)
  pick_sub : ∀ k a i,pick k a i=true → i∈block k
  cheap : ∀ k a,P.mass (support (pick k a)) ≤ ENNReal.ofReal ((1/2:ℝ)^(k+1))
  omitMass : ∀ k i,i∈block k → ν {a | pick k a i=false} ≤ (4⁻¹ : ℝ≥0∞)^(k+1)

def CheapBlockMasks.carrier {A : Type u} [MeasurableSpace A]
    {P : RawSubmeasure} {ν : Measure A} (B : CheapBlockMasks P ν) : Set ℕ := ⋃ k,B.block k

def CheapBlockMasks.joined {A : Type u} [MeasurableSpace A]
    {P : RawSubmeasure} {ν : Measure A} (B : CheapBlockMasks P ν) (a : A) : Cantor :=
  fun i=>decide (∃ k : ℕ,B.pick k a i=true)

theorem CheapBlockMasks.joined_support {A : Type u} [MeasurableSpace A]
    {P : RawSubmeasure} {ν : Measure A} (B : CheapBlockMasks P ν) (a : A) :
    support (B.joined a) = ⋃ k,support (B.pick k a) := by
  ext i
  simp [support,CheapBlockMasks.joined]

theorem CheapBlockMasks.joined_at {A : Type u} [MeasurableSpace A]
    {P : RawSubmeasure} {ν : Measure A} (B : CheapBlockMasks P ν) (a : A) {k i : ℕ}
    (hi : i∈B.block k) : B.joined a i = B.pick k a i := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨j,hj⟩ := of_decide_eq_true h
    have hEq : j=k := by
      by_contra hn
      exact Set.disjoint_left.mp (B.disjoint_block hn) (B.pick_sub j a i hj) hi
    rwa [hEq] at hj
  · exact fun h=>decide_eq_true ⟨k,h⟩

theorem CheapBlockMasks.joined_measurable {A : Type u} [MeasurableSpace A]
    {P : RawSubmeasure} {ν : Measure A} (B : CheapBlockMasks P ν) : Measurable B.joined := by
  refine measurable_pi_iff.mpr fun i=>measurable_to_bool ?_
  have he : (fun a=>B.joined a i) ⁻¹' ({true} : Set Bool) =
      ⋃ k : ℕ,(fun a=>B.pick k a i) ⁻¹' ({true} : Set Bool) := by
    ext a
    simp [CheapBlockMasks.joined]
  rw [he]
  exact MeasurableSet.iUnion fun k=>
    (measurableSet_singleton true).preimage ((measurable_pi_apply i).comp (B.mPick k))

theorem CheapBlockMasks.joined_exh {A : Type u} [MeasurableSpace A]
    {P : RawSubmeasure} {ν : Measure A} (B : CheapBlockMasks P ν) (a : A) :
    P.Exh (support (B.joined a)) := by
  rw [B.joined_support]
  apply rawExh_iUnion_of_dyadic_cost
  · intro k
    have hF : (support (B.pick k a)).Finite := (B.block k).finite_toSet.subset (B.pick_sub k a)
    exact (Submeasure.regularize_preserves_exh P _).mp ((Submeasure.regularize P).exh_finite hF)
  · intro k
    exact B.cheap k a

def CheapBlockMasks.relabelled {A : Type u} [MeasurableSpace A] {P : RawSubmeasure}
    {ν : Measure A} (B : CheapBlockMasks P ν) (e : ℕ↪ℕ) : A→Cantor :=
  restrictTape e ∘ B.joined

theorem CheapBlockMasks.relabelled_borel {A : Type u} [MeasurableSpace A] {P : RawSubmeasure}
    {ν : Measure A} (B : CheapBlockMasks P ν) (e : ℕ↪ℕ) : Measurable (B.relabelled e) :=
  (restrictTape_continuous e).measurable.comp B.joined_measurable

theorem CheapBlockMasks.relabelled_exh {A : Type u} [MeasurableSpace A] {P : RawSubmeasure}
    {ν : Measure A} (B : CheapBlockMasks P ν) (e : ℕ↪ℕ) (a : A) :
    (embedMass P e).Exh (support (B.relabelled e a)) := by
  refine (embedMass_exh P e _).mpr (restriction_rawExh_mono P ?_ (B.joined_exh a))
  rintro i ⟨j,hj,rfl⟩
  exact hj

theorem CheapBlockMasks.relabelled_small_omission {A : Type u} [MeasurableSpace A] {P : RawSubmeasure}
    {ν : Measure A} (B : CheapBlockMasks P ν) (e : ℕ↪ℕ) (he : range e=B.carrier) :
    ∀ ε : ℝ≥0∞,0 < ε → ∃ n,∀ i≥n,ν {a | B.relabelled e a i=false} < ε := by
  intro ε hε
  have hq : (4⁻¹ : ℝ≥0∞) < 1 := by norm_num
  obtain ⟨k,hk₀⟩ := eventually_atTop.mp
    ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq).eventually_lt_const hε)
  have hk := hk₀ k le_rfl
  let D : Set ℕ := ⋃ j∈Iio k,(B.block j : Set ℕ)
  have hD : D.Finite := (finite_Iio k).biUnion fun j _=>(B.block j).finite_toSet
  obtain ⟨N,hN⟩ := (hD.preimage e.injective.injOn).bddAbove
  refine ⟨N+1,fun i hi=>?_⟩
  have hPhysical : e i∈B.carrier := he ▸ mem_range_self i
  obtain ⟨j,hj⟩ := mem_iUnion.mp hPhysical
  have hkj : k≤j := by
    by_contra hn
    have he' : e i∈D := mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Nat.lt_of_not_ge hn,hj⟩⟩
    exact Nat.not_succ_le_self N (hi.trans (hN he'))
  have heq : {a | B.relabelled e a i=false} = {a | B.pick j a (e i)=false} := by
    ext a
    change B.joined a (e i)=false ↔ _
    rw [B.joined_at a hj]
    rfl
  rw [heq]
  exact (B.omitMass j (e i) hj).trans_lt ((pow_le_pow_of_le_one bot_le hq.le
    (hkj.trans (Nat.le_succ j))).trans_lt hk)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.CheapBlockMasks.relabelled_exh
#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.CheapBlockMasks.relabelled_small_omission

namespace InvariantsUniversality.MarkedFreeze.IdealChoice

open Set Function MeasureTheory
open scoped Classical ENNReal BigOperators
open JPCube (Cantor)
open Submeasure (RawSubmeasure ExhaustionMass)

noncomputable section

universe a

/-- A single law on actual cheap subsets of each finite physical block.
No stationarity, independence across blocks, or theorem about an ideal
is part of this input. -/
structure CheapBlockDraws {A : ℕ→Type a} [∀ k, MeasurableSpace (A k)]
    (P : RawSubmeasure) (μ : ∀ k, Measure (A k)) where
  block : ℕ→Finset ℕ
  separated : Pairwise (Disjoint on fun k=>(block k : Set ℕ))
  mask : ∀ k, A k→Cantor
  measurableMask : ∀ k, Measurable (mask k)
  support_mask : ∀ k x, support (mask k x) ⊆ (block k : Set ℕ)
  cost : ∀ (k : ℕ) (x : A k), (k+1 : ℝ≥0∞) * P.mass (support (mask k x)) ≤
    ENNReal.ofReal ((1/2:ℝ)^(k+1))
  miss : ∀ k i,i∈block k → μ k {x | mask k x i=false} ≤ (4⁻¹ : ℝ≥0∞)

/-- The k-th row contains k+1 independent trials. Only this within-row
independence is used to amplify one-quarter omissions. -/
abbrev CheapSampleBank (A : ℕ→Type a) := ∀ k : ℕ, Fin (k+1)→A k

def cheapSampleLaw {A : ℕ→Type a} [∀ k, MeasurableSpace (A k)]
    (μ : ∀ k, Measure (A k)) [∀ k, IsProbabilityMeasure (μ k)] : Measure (CheapSampleBank A) :=
  Measure.infinitePi fun k=> Measure.pi (fun _ : Fin (k+1)=>μ k)

instance cheapSampleLaw_probability {A : ℕ→Type a} [∀ k, MeasurableSpace (A k)]
    (μ : ∀ k, Measure (A k)) [∀ k, IsProbabilityMeasure (μ k)] :
    IsProbabilityMeasure (cheapSampleLaw μ) := by unfold cheapSampleLaw; infer_instance

def CheapBlockDraws.amplified {A : ℕ→Type a} [∀ k, MeasurableSpace (A k)]
    {P : RawSubmeasure} {μ : ∀ k, Measure (A k)} (D : CheapBlockDraws P μ)
    (k : ℕ) (x : CheapSampleBank A) : Cantor := fun i=>decide (∃ j : Fin (k+1),D.mask k (x k j) i=true)

theorem CheapBlockDraws.support_amplified {A : ℕ→Type a} [∀ k, MeasurableSpace (A k)]
    {P : RawSubmeasure} {μ : ∀ k, Measure (A k)} (D : CheapBlockDraws P μ)
    (k : ℕ) (x : CheapSampleBank A) :
    support (D.amplified k x) = ⋃ j : Fin (k+1),support (D.mask k (x k j)) := by
  ext i
  simp [CheapBlockDraws.amplified,support]

theorem CheapBlockDraws.measurable_amplified {A : ℕ→Type a} [∀ k, MeasurableSpace (A k)]
    {P : RawSubmeasure} {μ : ∀ k, Measure (A k)} (D : CheapBlockDraws P μ) (k : ℕ) :
    Measurable (D.amplified k) := by
  refine measurable_pi_iff.mpr fun i=>?_
  apply measurable_to_bool
  have hh (j : Fin (k+1)) : MeasurableSet {x : CheapSampleBank A | D.mask k (x k j) i=true} :=
    (measurable_pi_apply i).comp ((D.measurableMask k).comp
      ((measurable_pi_apply j).comp (measurable_pi_apply k))) (measurableSet_singleton true)
  convert MeasurableSet.iUnion hh using 1
  ext x
  simp [CheapBlockDraws.amplified]

theorem CheapBlockDraws.amplified_mass {A : ℕ→Type a} [∀ k, MeasurableSpace (A k)]
    {P : RawSubmeasure} {μ : ∀ k, Measure (A k)} (D : CheapBlockDraws P μ)
    (k : ℕ) (x : CheapSampleBank A) :
    P.mass (support (D.amplified k x)) ≤ ENNReal.ofReal ((1/2:ℝ)^(k+1)) := by
  rw [D.support_amplified]
  let B := ENNReal.ofReal ((1/2:ℝ)^(k+1))
  have hc : (k+1 : ℝ≥0∞) ≠ 0 := by positivity
  have hfin : (k+1 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hs (j : Fin (k+1)) : P.mass (support (D.mask k (x k j))) ≤ B / (k+1) := by
    exact (ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl hfin)).mpr
      (by simpa only [mul_comm] using D.cost k (x k j))
  calc
    _ ≤ ∑ j : Fin (k+1),P.mass (support (D.mask k (x k j))) := by
      have h := rawMass_biUnion_finset P (Finset.univ : Finset (Fin (k+1)))
        (fun j=>support (D.mask k (x k j)))
      simpa using h
    _ ≤ ∑ _j : Fin (k+1), B / (k+1) := Finset.sum_le_sum fun j _=>hs j
    _ = B := by
      simp only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      rw [mul_comm,ENNReal.div_mul_cancel hc hfin]

theorem CheapBlockDraws.amplified_miss {A : ℕ→Type a} [∀ k, MeasurableSpace (A k)]
    {P : RawSubmeasure} {μ : ∀ k, Measure (A k)} [∀ k, IsProbabilityMeasure (μ k)]
    (D : CheapBlockDraws P μ) (k i : ℕ) (hi : i∈D.block k) :
    cheapSampleLaw μ {x | D.amplified k x i=false} ≤ (4⁻¹ : ℝ≥0∞)^(k+1) := by
  let V : Set (A k) := {x | D.mask k x i=false}
  have mV : MeasurableSet V :=
    (measurable_pi_apply i).comp (D.measurableMask k) (measurableSet_singleton false)
  let W : Set (Fin (k+1) → A k) := univ.pi (fun _=>V)
  have mW : MeasurableSet W := MeasurableSet.univ_pi (fun _=>mV)
  have e : {x : CheapSampleBank A | D.amplified k x i=false} = (fun x=>x k) ⁻¹' W := by
    ext x
    change (decide (∃ j : Fin (k+1),D.mask k (x k j) i=true)=false) ↔
      x k ∈ W
    rw [decide_eq_false_iff_not]
    constructor
    · intro h j _
      exact Bool.eq_false_of_not_eq_true (fun h' => h ⟨j,h'⟩)
    · intro h h'
      obtain ⟨j,hj⟩ := h'
      have hh : D.mask k (x k j) i=false := h j (mem_univ j)
      simp [hh] at hj
  rw [e,cheapSampleLaw,←Measure.map_apply (measurable_pi_apply k) mW,
    Measure.infinitePi_map_eval,Measure.pi_pi]
  calc
    (∏ _j : Fin (k+1), μ k V) ≤ ∏ _j : Fin (k+1),(4⁻¹ : ℝ≥0∞) :=
      Finset.prod_le_prod (fun _ _=>D.miss k i hi)
    _ = _ := by simp only [Finset.prod_const,Fintype.card_fin,Finset.card_univ]

def CheapBlockDraws.toMasks {A : ℕ→Type a} [∀ k, MeasurableSpace (A k)]
    {P : RawSubmeasure} {μ : ∀ k, Measure (A k)} [∀ k, IsProbabilityMeasure (μ k)]
    (D : CheapBlockDraws P μ) : CheapBlockMasks P (cheapSampleLaw μ) where
  block := D.block
  disjoint_block := D.separated
  pick := D.amplified
  mPick := D.measurable_amplified
  pick_sub := by
    intro k a i hi
    obtain ⟨j,hj⟩ := of_decide_eq_true hi
    exact D.support_mask k (a k j) hj
  cheap := D.amplified_mass
  omitMass := D.amplified_miss

end

end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.CheapBlockDraws.toMasks

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Submeasure (ExhaustionMass)
noncomputable section
def LowDomBlockBank.lottery {M : ExhaustionMass} (B : LowDomBlockBank M) (k : ℕ) :
    FiniteCheapLottery M (B.F k) (cheapBudget k) := Classical.choice (B.finite_lottery k)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter MeasureTheory
open JPCube (Cantor)
open Submeasure (RawSubmeasure ExhaustionMass)
open scoped Classical ENNReal Topology BigOperators
noncomputable section

def FiniteCheapLottery.flatTickets {M : ExhaustionMass} {F : Finset ℕ} {δ : ℝ}
    (L : FiniteCheapLottery M F δ) (t : L.tickets) : Finset ℕ :=
  (L.chosen t).map ⟨Subtype.val,Subtype.val_injective⟩

theorem FiniteCheapLottery.flatTickets_coe {M : ExhaustionMass} {F : Finset ℕ} {δ : ℝ}
    (L : FiniteCheapLottery M F δ) (t : L.tickets) :
    (L.flatTickets t : Set ℕ) = Subtype.val '' (L.chosen t : Set F) := by
  ext i
  exact Finset.mem_map

def LowDomBlockBank.flatLaw {M : ExhaustionMass} (B : LowDomBlockBank M) (k : ℕ) :
    Measure (Finset ℕ) :=
  let L := B.lottery k
  let : MeasurableSpace L.tickets := L.space
  L.law.map L.flatTickets

theorem LowDomBlockBank.flatLaw_probability {M : ExhaustionMass} (B : LowDomBlockBank M) (k : ℕ) :
    IsProbabilityMeasure (B.flatLaw k) := by
  let L := B.lottery k
  let : MeasurableSpace L.tickets := L.space
  let : MeasurableSingletonClass L.tickets := ⟨fun _=>trivial⟩
  let : Fintype L.tickets := L.finite
  let : IsProbabilityMeasure L.law := L.law_probability
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable L.flatTickets).aemeasurable).mpr
    inferInstance

def LowDomBlockBank.flatClip {M : ExhaustionMass} (B : LowDomBlockBank M) (k : ℕ) (A : Finset ℕ) :
    Finset ℕ := if (A : Set ℕ) ⊆ B.F k ∧ M.mass (A : Set ℕ) ≤ cheapBudget k then A else ∅

theorem LowDomBlockBank.flatClip_spec {M : ExhaustionMass} (B : LowDomBlockBank M) (k : ℕ) (A : Finset ℕ) :
    ((B.flatClip k A : Finset ℕ) : Set ℕ) ⊆ B.F k ∧
      M.mass (B.flatClip k A : Set ℕ) ≤ cheapBudget k := by
  unfold LowDomBlockBank.flatClip
  split
  · assumption
  · exact ⟨by simp,by simpa only [Finset.coe_empty,M.empty] using (cheapBudget_pos k).le⟩

theorem LowDomBlockBank.flatClip_flatTickets {M : ExhaustionMass} (B : LowDomBlockBank M)
    (k : ℕ) (t : (B.lottery k).tickets) :
    B.flatClip k ((B.lottery k).flatTickets t) = (B.lottery k).flatTickets t := by
  let L := B.lottery k
  unfold LowDomBlockBank.flatClip
  apply ite_eq_left
  change (L.flatTickets t : Set ℕ) ⊆ B.F k ∧ M.mass (L.flatTickets t : Set ℕ) ≤ cheapBudget k
  rw [L.flatTickets_coe]
  exact ⟨fun _ ⟨j,_,he⟩=>he ▸ j.property,L.cheap t⟩

def LowDomBlockBank.flatMask {M : ExhaustionMass} (B : LowDomBlockBank M)
    (k : ℕ) (A : Finset ℕ) : Cantor := fun i=>decide (i∈B.flatClip k A)

theorem LowDomBlockBank.flatMask_support {M : ExhaustionMass} (B : LowDomBlockBank M)
    (k : ℕ) (A : Finset ℕ) :
    support (B.flatMask k A) = (B.flatClip k A : Set ℕ) := by
  ext i
  simp [support,LowDomBlockBank.flatMask]

theorem LowDomBlockBank.flatMask_tickets {M : ExhaustionMass} (B : LowDomBlockBank M) (k : ℕ)
    (t : (B.lottery k).tickets) :
    B.flatMask k ((B.lottery k).flatTickets t) = (B.lottery k).readMask t := by
  funext i
  have h := congrArg (fun X : Set ℕ=>i∈X) ((B.lottery k).flatTickets_coe t)
  simp only [LowDomBlockBank.flatMask,B.flatClip_flatTickets,FiniteCheapLottery.readMask]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change (i∈((B.lottery k).flatTickets t : Set ℕ)) ↔ _
  exact Iff.of_eq h

theorem LowDomBlockBank.flatMask_miss {M : ExhaustionMass} (B : LowDomBlockBank M)
    (k i : ℕ) (hi : i∈B.F k) :
    B.flatLaw k {A | B.flatMask k A i=false} ≤ (4⁻¹:ℝ≥0∞) := by
  let L := B.lottery k
  let : MeasurableSpace L.tickets := L.space
  let : MeasurableSingletonClass L.tickets := ⟨fun _=>trivial⟩
  let : Fintype L.tickets := L.finite
  change (L.law.map L.flatTickets) {A | B.flatMask k A i=false} ≤ _
  have mE : MeasurableSet {A : Finset ℕ | B.flatMask k A i=false} :=
    measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_of_countable (B.flatMask k))) measurable_const
  rw [Measure.map_apply (measurable_of_countable L.flatTickets) mE]
  have hE : L.flatTickets ⁻¹' {A | B.flatMask k A i=false} = {t | L.readMask t i=false} := by
    ext t
    change B.flatMask k (L.flatTickets t) i=false ↔ L.readMask t i=false
    rw [B.flatMask_tickets]
  rw [hE]
  exact L.miss_le ⟨i,hi⟩

theorem LowDomBlockBank.actual_flat_amplified_masks {M : ExhaustionMass} (B : LowDomBlockBank M) :
    ∃ (A : Type) (m : MeasurableSpace A) (ν : @Measure A m)
      (D : @CheapBlockMasks A m (realMass_asRaw M) ν),
      IsProbabilityMeasure ν ∧ D.carrier = ⋃ k,(B.F k : Set ℕ) := by
  let μ := B.flatLaw
  let : ∀ k,IsProbabilityMeasure (μ k) := B.flatLaw_probability
  let R : CheapBlockDraws (A:=fun _=>Finset ℕ) (realMass_asRaw M) μ :=
    { block := B.F
      separated := fun i j h=>Finset.disjoint_coe.mpr (B.separated h)
      mask := B.flatMask
      measurableMask := fun _=>measurable_of_countable _
      support_mask := by
        intro k A
        rw [B.flatMask_support]
        exact (B.flatClip_spec k A).1
      cost := by
        intro k A
        rw [B.flatMask_support]
        have h := (B.flatClip_spec k A).2
        have hk : 0 < (k+1 : ℝ) := by positivity
        have hp : (k+1 : ℝ)*M.mass (B.flatClip k A : Set ℕ) ≤ Solecki.dyadic (k+1) := by
          simpa only [cheapBudget,mul_comm] using (le_div_iff₀ hk).mp h
        have hpr := ENNReal.ofReal_le_ofReal hp
        rw [ENNReal.ofReal_mul hk.le,ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one,
          ENNReal.ofReal_natCast,ENNReal.ofReal_one] at hpr
        change (k+1 : ℝ≥0∞)*ENNReal.ofReal (M.mass (B.flatClip k A : Set ℕ)) ≤ _
        simpa only [Solecki.dyadic] using hpr
      miss := B.flatMask_miss }
  exact ⟨CheapSampleBank (fun _=>Finset ℕ),inferInstance,cheapSampleLaw μ,R.toMasks,inferInstance,rfl⟩

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.LowDomBlockBank.actual_flat_amplified_masks



namespace InvariantsUniversality.StructuralCollision
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Compact maps send a norm-bounded weakly null sequence to a norm-null
sequence.  The adjoint turns the subsequence limit into zero exactly. -/
theorem compact_norm_null_of_inner_null (P : E →L[ℝ] F) (hP : IsCompactOperator P)
    (u : ℕ → E) (hu : ∀ n, ‖u n‖ ≤ 1)
    (hWeak : ∀ v : E,Tendsto (fun n => ⟪v,u n⟫_ℝ) atTop (𝓝 0)) :
    Tendsto (fun n => P (u n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! hf
  choose w hw hdist using hf
  have hwTop : Tendsto w atTop atTop := tendsto_atTop_mono hw tendsto_id
  have hK := hP.isCompact_closure_image_closedBall 1
  have hMem (n : ℕ) : P (u (w n)) ∈ closure (P '' Metric.closedBall 0 1) :=
    subset_closure (mem_image_of_mem P (by simpa only [Metric.mem_closedBall,dist_zero_right] using hu (w n)))
  obtain ⟨v,_,j,hj,hv⟩ := hK.tendsto_subseq hMem
  have hjTop : Tendsto j atTop atTop := hj.tendsto_atTop
  have hCont : Continuous (fun z : F => ⟪v,z⟫_ℝ) := continuous_const.inner continuous_id
  have hL : Tendsto (fun n => ⟪v,P (u (w (j n)))⟫_ℝ) atTop (𝓝 ⟪v,v⟫_ℝ) :=
    hCont.continuousAt.tendsto.comp hv
  have h0 : Tendsto (fun n => ⟪v,P (u (w (j n)))⟫_ℝ) atTop (𝓝 0) := by
    simp_rw [← P.adjoint_inner_left]
    exact (hWeak (P.adjoint v)).comp (hwTop.comp hjTop)
  have he : ⟪v,v⟫_ℝ = 0 := tendsto_nhds_unique hL h0
  have hv0 : v=0 := inner_self_eq_zero.mp he
  rw [hv0] at hv
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hv ε hε
  exact (hdist (j N)).not_gt (hN N le_rfl)

end InvariantsUniversality.StructuralCollision


namespace InvariantsUniversality.StructuralCollision
open Set Filter MeasureTheory Topology
open scoped ENNReal ProbabilityTheory InnerProductSpace
noncomputable section

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]

def normalizedIndicator (s : Set Y) (hs : MeasurableSet s) : Lp ℝ 2 ν :=
  indicatorConstLp 2 hs (measure_ne_top ν s) ((Real.sqrt (ν.real s))⁻¹)

theorem norm_normalizedIndicator_le (s : Set Y) (hs : MeasurableSet s) :
    ‖normalizedIndicator ν s hs‖ ≤ 1 := by
  unfold normalizedIndicator
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
    Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have h : (2:ℝ≥0∞).toReal = 2 := by norm_num
  rw [h,← Real.sqrt_eq_rpow]
  by_cases hz : Real.sqrt (ν.real s)=0
  · simp [hz]
  · rw [inv_mul_cancel₀ hz]

def cutLp (g : Lp ℝ 2 ν) (s : Set Y) (hs : MeasurableSet s) : Lp ℝ 2 ν :=
  (Lp.memLp g).indicator hs.nullMeasurableSet |>.toLp (s.indicator fun y=>g y)

omit [IsFiniteMeasure ν] in
theorem cutLp_ae_restricted (g : Lp ℝ 2 ν) (s : Set Y) (hs : MeasurableSet s) :
    (fun y=>cutLp ν g s hs y) =ᵐ[ν.restrict s] (fun y=>g y) := by
  have he : (fun y=>cutLp ν g s hs y) =ᵐ[ν] s.indicator (fun y=>g y) :=
    MemLp.coeFn_toLp _
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (μ:=ν) hs] with y hy hy'
  simpa only [Set.indicator_of_mem hy'] using hy

theorem inner_normalized_cut (g : Lp ℝ 2 ν) (s : Set Y) (hs : MeasurableSet s) :
    ⟪g,normalizedIndicator ν s hs⟫_ℝ = ⟪cutLp ν g s hs,normalizedIndicator ν s hs⟫_ℝ := by
  rw [← real_inner_comm g (normalizedIndicator ν s hs),
    ← real_inner_comm (cutLp ν g s hs) (normalizedIndicator ν s hs)]
  unfold normalizedIndicator
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner,
    L2.inner_indicatorConstLp_eq_setIntegral_inner]
  exact (integral_congr_ae ((cutLp_ae_restricted ν g s hs).mono fun x hy=>by
    change cutLp ν g s hs x = g x at hy
    rw [hy])).symm

theorem normalizedIndicators_weak_null (S : ℕ→Set Y) (hS : ∀ n,MeasurableSet (S n))
    (hMass : Tendsto (fun n=>ν (S n)) atTop (𝓝 0)) (g : Lp ℝ 2 ν) :
    Tendsto (fun n=>⟪g,normalizedIndicator ν (S n) (hS n)⟫_ℝ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ,hδ,hSmall⟩ := (Lp.memLp g).eLpNorm_indicator_le
    fact_one_le_two_ennreal.elim ENNReal.ofNat_ne_top
    (show 0 < ENNReal.ofReal (ε/2) from ENNReal.ofReal_pos.mpr (half_pos hε))
  have hE : ∀ᶠ n in atTop,ν (S n)<δ := (tendsto_order.1 hMass).2 δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hE
  refine ⟨N,fun n hn=>?_⟩
  rw [Real.dist_eq,sub_zero,inner_normalized_cut]
  have hNorm : ‖cutLp ν g (S n) (hS n)‖ ≤ ε/2 := by
    unfold cutLp
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hSmall (S n) (hS n).nullMeasurableSet (hN n hn).le)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  calc
    _ ≤ ‖cutLp ν g (S n) (hS n)‖ * ‖normalizedIndicator ν (S n) (hS n)‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖cutLp ν g (S n) (hS n)‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (norm_normalizedIndicator_le ν _ _)
    _ ≤ ε/2 := hNorm
    _ < ε := half_lt_self hε

end
end InvariantsUniversality.StructuralCollision


namespace InvariantsUniversality.StructuralCollision
open Set Filter Function Topology MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory InnerProductSpace
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def fstPull (π : Measure (X×Y)) :
    Lp ℝ 2 π.fst →L[ℝ] Lp ℝ 2 π :=
  (Lp.compMeasurePreservingₗᵢ ℝ (E:=ℝ) (p:=2)
    Prod.fst (show MeasurePreserving Prod.fst π π.fst from ⟨measurable_fst,rfl⟩)).toContinuousLinearMap

def sndPull (π : Measure (X×Y)) :
    Lp ℝ 2 π.snd →L[ℝ] Lp ℝ 2 π :=
  (Lp.compMeasurePreservingₗᵢ ℝ (E:=ℝ) (p:=2)
    Prod.snd (show MeasurePreserving Prod.snd π π.snd from ⟨measurable_snd,rfl⟩)).toContinuousLinearMap

/-- The actual coupling operator is the adjoint first-coordinate pull
composed with the second-coordinate pull.  This definition does not
assume a Hilbert-space model or a compactly supported coupling. -/
def markovOp (π : Measure (X×Y)) :
    Lp ℝ 2 π.snd →L[ℝ] Lp ℝ 2 π.fst :=
  (fstPull π).adjoint.comp (sndPull π)

theorem markov_inner_indicator (π : Measure (X×Y)) [IsFiniteMeasure π]
    {s : Set X} (hs : MeasurableSet s) {t : Set Y} (ht : MeasurableSet t) :
    ⟪indicatorConstLp 2 hs (measure_ne_top π.fst s) (1 : ℝ),
      markovOp π (indicatorConstLp 2 ht (measure_ne_top π.snd t) (1 : ℝ))⟫_ℝ =
      π.real (s ×ˢ t) := by
  unfold markovOp
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  change ⟪Lp.compMeasurePreserving Prod.fst _ (indicatorConstLp 2 hs _ (1 : ℝ)),
      Lp.compMeasurePreserving Prod.snd _ (indicatorConstLp 2 ht _ (1 : ℝ))⟫_ℝ = _
  rw [Lp.indicatorConstLp_compMeasurePreserving,Lp.indicatorConstLp_compMeasurePreserving,
    L2.inner_indicatorConstLp_indicatorConstLp]
  have h : Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := rfl
  simp [h]

theorem kernel_real_measurable (π : Measure (X×Y)) [IsFiniteMeasure π]
    [StandardBorelSpace Y] [Nonempty Y] {t : Set Y} (ht : MeasurableSet t) :
    Measurable (fun x => (π.condKernel x t).toReal) :=
  (Kernel.measurable_coe π.condKernel ht).ennreal_toReal

theorem markov_indicator_ae_kernel (π : Measure (X×Y)) [IsFiniteMeasure π]
    [StandardBorelSpace Y] [Nonempty Y] {t : Set Y} (ht : MeasurableSet t) :
    (markovOp π (indicatorConstLp 2 ht (measure_ne_top π.snd t) (1 : ℝ))) =ᵐ[π.fst]
      (fun x => (π.condKernel x t).toReal) := by
  let f := markovOp π (indicatorConstLp 2 ht (measure_ne_top π.snd t) (1 : ℝ))
  let g (x : X) := (π.condKernel x t).toReal
  have hmg : Measurable g := kernel_real_measurable π ht
  have hig : Integrable g π.fst := by
    refine (integrable_const (1 : ℝ)).mono' hmg.aestronglyMeasurable (Eventually.of_forall fun x=>?_ )
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_le_toReal (measure_ne_top (π.condKernel x) _) (by simp)).mpr
      (prob_le_one (μ := π.condKernel x))
  have hif : Integrable (fun x=>f x) π.fst :=
    integrableOn_univ.mp (integrableOn_Lp_of_measure_ne_top f fact_one_le_two_ennreal.elim (measure_ne_top π.fst _))
  refine hif.ae_eq_of_forall_setIntegral_eq _ _ hig fun s hs _=>?_ 
  rw [← L2.inner_indicatorConstLp_one hs (measure_ne_top π.fst s),markov_inner_indicator π hs ht]
  have hRect : π (s×ˢt) = ∫⁻ x in s, π.condKernel x t ∂π.fst := by
    calc
      _ = (π.fst ⊗ₘ π.condKernel) (s×ˢt) :=
        congrArg (fun ρ : Measure (X×Y)=>ρ (s×ˢt)) (π.disintegrate π.condKernel).symm
      _ = _ := Measure.compProd_apply_prod hs ht
  have hReal : (∫ x in s, g x ∂π.fst) = (∫⁻ x in s, π.condKernel x t ∂π.fst).toReal :=
    integral_toReal (π.condKernel.measurable_coe ht).aemeasurable
      (Eventually.of_forall fun x=>measure_lt_top (π.condKernel x) t)
  rw [Measure.real,hRect,hReal]

end
end InvariantsUniversality.StructuralCollision




namespace InvariantsUniversality.StructuralCollision
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace A] [MeasurableEq A]

/-- The right-label atoms are confined before restriction to a matching
event.  This comparison does not disintegrate the analytic event and
does not posit a symmetric atom test. -/
theorem listed_labels_on_restriction {μ : Measure X} [IsFiniteMeasure μ]
    (K : Kernel X Y) [IsMarkovKernel K] (f : Y→A) (hf : Measurable f)
    (g : ℕ→X→A) (hg : ∀ n,Measurable (g n)) {D : Set A} (hD : MeasurableSet D)
    (hK : ∀ᵐ x ∂μ, ∀ a∉D,K x (f ⁻¹' {a}) = 0)
    (R : Set (X×Y))
    (hR : ∀ᵐ p ∂(μ ⊗ₘ K).restrict R, ∃ n,f p.2 = g n p.1) :
    ∀ᵐ p ∂(μ ⊗ₘ K).restrict R,f p.2∈D := by
  let W : Set (X×Y) := {p | (∃ n,f p.2 = g n p.1) ∧ f p.2∉D}
  have hWM : MeasurableSet W := by
    unfold W
    rw [ofPred_and,ofPred_exists,← compl_ofPred]
    exact (MeasurableSet.iUnion fun n=>measurableSet_eq_fun
      (hf.comp measurable_snd) ((hg n).comp measurable_fst)).inter
      (hD.preimage (hf.comp measurable_snd)).compl
  have hSec : ∀ᵐ x ∂μ,K x (Prod.mk x ⁻¹' W)=0 := by
    filter_upwards [hK] with x hx
    have hsub : Prod.mk x ⁻¹' W ⊆ ⋃ n : ℕ,
        {y : Y | f y=g n x ∧ g n x∉D} := by
      rintro y ⟨⟨n,hn⟩,hy⟩
      exact mem_iUnion.mpr ⟨n,hn,by simpa only [← hn] using hy⟩
    apply le_antisymm ((measure_mono hsub).trans _ ) zero_le
    apply le_of_eq
    apply measure_iUnion_null
    intro n
    by_cases hd : g n x∈D
    · simp [hd]
    · have he : {y : Y | f y=g n x ∧ g n x∉D}=f ⁻¹' {g n x} := by
        ext y
        simp [hd]
      rw [he]
      exact hx (g n x) hd
  have hW : (μ ⊗ₘ K) W = 0 := by
    rw [Measure.compProd_apply hWM]
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hWM)).mpr hSec
  have hRW : ((μ ⊗ₘ K).restrict R) W = 0 :=
    le_antisymm (((μ ⊗ₘ K).restrict_le_self) W |>.trans_eq hW) zero_le
  filter_upwards [hR,measure_eq_zero_iff_ae_notMem.mp hRW] with p hp hn
  by_contra hd
  exact hn ⟨hp,hd⟩

end InvariantsUniversality.StructuralCollision



namespace InvariantsUniversality.StructuralCollision
open Set Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace
noncomputable section

variable {Y F : Type*} [MeasurableSpace Y] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (ν : Measure Y) [IsFiniteMeasure ν]

theorem compact_normalized_uniform (P : Lp ℝ 2 ν →L[ℝ] F) (hP : IsCompactOperator P)
    (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ≥0∞,0<δ∧ ∀ (s : Set Y) (hs : MeasurableSet s),ν s≤δ →
      ‖P (normalizedIndicator ν s hs)‖≤ε := by
  by_contra! h
  let rate (n : ℕ) := ENNReal.ofReal (1/((n:ℝ)+1))
  have hRate (n : ℕ) : 0<rate n := ENNReal.ofReal_pos.mpr (by positivity)
  choose S hm hν hLarge using fun n=>h (rate n) (hRate n)
  have hT : Tendsto rate atTop (𝓝 0) := by
    simpa only [rate,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hMass : Tendsto (fun n=>ν (S n)) atTop (𝓝 0) :=
    tendsto_order.2 ⟨fun b hb=>Eventually.of_forall fun _ => hb.trans_le zero_le,
      fun b hb=>((tendsto_order.1 hT).2 b hb).mono fun n hn => (hν n).trans_lt hn⟩
  have hNorm := compact_norm_null_of_inner_null P hP
      (fun n=>normalizedIndicator ν (S n) (hm n))
      (fun n=>norm_normalizedIndicator_le ν (S n) (hm n))
      (normalizedIndicators_weak_null ν S hm hMass)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hNorm ε hε
  have hh := hN N le_rfl
  rw [dist_zero_right] at hh
  exact (hLarge N).not_gt hh

theorem rawInd_smul_normalized (s : Set Y) (hs : MeasurableSet s) :
    indicatorConstLp 2 hs (measure_ne_top ν s) (1:ℝ) =
      Real.sqrt (ν.real s) • normalizedIndicator ν s hs := by
  let b := Real.sqrt (ν.real s)
  change indicatorConstLp 2 hs (measure_ne_top ν s) (1:ℝ) = b • normalizedIndicator ν s hs
  by_cases h : b=0
  · rw [h,zero_smul]
    apply norm_eq_zero.mp
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,norm_one,one_mul]
    have ht : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [ht,← Real.sqrt_eq_rpow]
    exact h
  · apply Lp.ext
    unfold normalizedIndicator
    filter_upwards [indicatorConstLp_coeFn (p:=2) (hs:=hs) (hμs:=measure_ne_top ν s) (c:=(1:ℝ)),
      Lp.coeFn_smul b (indicatorConstLp 2 hs (measure_ne_top ν s) ((Real.sqrt (ν.real s))⁻¹)),
      indicatorConstLp_coeFn (p:=2) (hs:=hs) (hμs:=measure_ne_top ν s) (c:=(b⁻¹:ℝ))]
      with x h₁ h₂ h₃
    change _ = (b • indicatorConstLp 2 hs (measure_ne_top ν s) (b⁻¹:ℝ)) x
    rw [h₁,h₂,Pi.smul_apply,h₃,smul_eq_mul]
    by_cases hx : x∈s <;> simp [hx,h]

theorem compact_indicator_uniform (P : Lp ℝ 2 ν →L[ℝ] F) (hP : IsCompactOperator P)
    (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ≥0∞,0<δ∧ ∀ (s : Set Y) (hs : MeasurableSet s),ν s≤δ →
      ‖P (indicatorConstLp 2 hs (measure_ne_top ν s) (1:ℝ))‖^2 ≤ ε^2 * ν.real s := by
  obtain ⟨δ,hδ,hU⟩ := compact_normalized_uniform ν P hP ε hε
  refine ⟨δ,hδ,fun s hs hmass=>?_⟩
  rw [rawInd_smul_normalized ν s hs,map_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt MeasureTheory.measureReal_nonneg,
    mul_comm (ν.real s)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hU s hs hmass) 2) MeasureTheory.measureReal_nonneg

end
end InvariantsUniversality.StructuralCollision

namespace InvariantsUniversality.StructuralCollision
open Set Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def realAtoms {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X→ℝ) : Set ℝ :=
  {v | 0<μ (f ⁻¹' {v})}

theorem realAtoms_countable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] {f:X→ℝ} (h : Measurable f) : (realAtoms μ f).Countable :=
  Measure.countable_meas_level_set_pos h

def ScalarCollisionSafe (π : Measure (X×Y)) : Prop :=
  ∀ (f:X→ℝ) (g:Y→ℝ),Measurable f → Measurable g →
    π {p | f p.1=g p.2 ∧ f p.1∉realAtoms π.fst f ∩ realAtoms π.snd g}=0

def ConditionalAtomsSafe (π : Measure (X×Y)) [IsFiniteMeasure π]
    [StandardBorelSpace Y] [Nonempty Y] : Prop :=
  ∀ g:Y→ℝ,Measurable g →
    ∀ᵐ x ∂π.fst, ∀ z,0<π.condKernel x (g⁻¹' {z}) → z∈realAtoms π.snd g


end
end InvariantsUniversality.StructuralCollision

namespace InvariantsUniversality.StructuralCollision
open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Y] [Nonempty Y]

theorem conditional_atoms_imply_scalar_safe (π : Measure (X×Y)) [IsFiniteMeasure π]
    (h : ConditionalAtomsSafe π) : ScalarCollisionSafe π := by
  classical
  intro f g hf hg
  let D := realAtoms π.snd g
  let W : Set (X×Y) := {p | f p.1=g p.2}
  have hWB : MeasurableSet W :=
    measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd)
  have hDm : MeasurableSet D := (realAtoms_countable π.snd hg).measurableSet
  have hK : ∀ᵐ x ∂π.fst, ∀ a∉D,π.condKernel x (g ⁻¹' {a}) = 0 := by
    filter_upwards [h g hg] with x hx a ha
    exact le_antisymm (le_of_not_gt (fun hp=>ha (hx a hp))) zero_le
  have hR : ∀ᵐ p ∂(π.fst ⊗ₘ π.condKernel).restrict W,∃ _n : ℕ,g p.2=f p.1 := by
    filter_upwards [ae_restrict_mem (μ:=π.fst ⊗ₘ π.condKernel) hWB] with p hp
    exact ⟨0,hp.symm⟩
  have hL := listed_labels_on_restriction π.condKernel g hg (fun _ : ℕ=>f)
    (fun _=>hf) hDm hK W hR
  rw [π.disintegrate π.condKernel] at hL
  have hL' : π {p | f p.1=g p.2 ∧ g p.2∉D}=0 := by
    have hNull : (π.restrict W) {p : X×Y | g p.2∉D}=0 :=
      measure_eq_zero_iff_ae_notMem.mpr (hL.mono fun _ hp hnot=>hnot hp)
    have hBad : MeasurableSet {p : X×Y | g p.2∉D} :=
      (hDm.preimage (show Measurable (fun p : X×Y=>g p.2) from hg.comp measurable_snd)).compl
    rw [Measure.restrict_apply hBad] at hNull
    have hEq : {p : X×Y | g p.2∉D} ∩ W = {p | f p.1=g p.2 ∧ g p.2∉D} := by
      ext p
      exact and_comm
    rwa [hEq] at hNull
  let C := {z : ℝ | z∈D ∧ z∉realAtoms π.fst f}
  let : Countable C := ((realAtoms_countable π.snd hg).mono (fun _ h=>h.1)).to_subtype
  have hLeft (z : C) : π (Prod.fst ⁻¹' (f⁻¹' {z.val}))=0 := by
    have hz : π.fst (f⁻¹' {z.val})=0 :=
      le_antisymm (le_of_not_gt z.property.2) zero_le
    have hh : MeasurePreserving (Prod.fst : X×Y→X) π π.fst := ⟨measurable_fst,rfl⟩
    rwa [← hh.measure_preimage ((measurableSet_singleton z.val).preimage hf).nullMeasurableSet] at hz
  have hCL : π (⋃ z : C,Prod.fst ⁻¹' (f⁻¹' {z.val}))=0 := measure_iUnion_null hLeft
  refine measure_mono_null ?_ (measure_union_null hL' hCL)
  rintro p ⟨hp,hpA⟩
  by_cases hd : g p.2∈D
  · have hD' : f p.1∈D := hp.symm ▸ hd
    have hNot : f p.1∉realAtoms π.fst f := fun h=>hpA ⟨h,hD'⟩
    exact Or.inr (mem_iUnion.mpr ⟨⟨f p.1,hD',hNot⟩,rfl⟩)
  · exact Or.inl ⟨hp,hd⟩

end
end InvariantsUniversality.StructuralCollision


namespace InvariantsUniversality.StructuralCollision
open Set Filter Function Topology MeasureTheory
open scoped ENNReal Classical
noncomputable section

abbrev Cantor := ℕ→Bool

def prefixCell {n : ℕ} (w : Fin n → Bool) : Set Cantor :=
  {z | ∀ i : Fin n,z i.val=w i}

abbrev prefixOf (n : ℕ) (z : Cantor) : Fin n → Bool := fun i=>z i.val

theorem prefixCell_isClosed {n : ℕ} (w : Fin n→Bool) : IsClosed (prefixCell w) := by
  rw [prefixCell,ofPred_forall]
  exact isClosed_iInter fun i=>isClosed_eq (continuous_apply i.val) continuous_const

theorem prefixCell_isOpen {n : ℕ} (w : Fin n→Bool) : IsOpen (prefixCell w) := by
  rw [prefixCell,ofPred_forall]
  refine isOpen_iInter_of_finite fun i=>?_ 
  change IsOpen ((fun z : Cantor=>z i.val) ⁻¹' ({w i}:Set Bool))
  exact (isOpen_discrete _).preimage (continuous_apply i.val)

theorem prefixCell_borel {n : ℕ} (w : Fin n→Bool) : MeasurableSet (prefixCell w) :=
  (prefixCell_isClosed w).measurableSet

theorem prefixCell_nested (z : Cantor) : Antitone (fun n=>prefixCell (prefixOf n z)) := by
  intro n m h y hy i
  exact hy (i.castLE h)

theorem prefixCell_singleton (z : Cantor) : (⋂ n,prefixCell (prefixOf n z)) = {z} := by
  ext y
  constructor
  · intro hy
    apply mem_singleton_iff.mpr
    funext n
    exact (mem_iInter.mp hy (n+1)) ⟨n,Nat.lt_succ_self _⟩
  · rintro rfl
    exact mem_iInter.mpr fun _ _=>rfl

def heavyCell (η : Measure Cantor) (d : ℝ≥0∞) (n : ℕ) : Set Cantor :=
  {z | d≤η (prefixCell (prefixOf n z))}

theorem heavyCell_isClosed (η : Measure Cantor) (d : ℝ≥0∞) (n : ℕ) :
    IsClosed (heavyCell η d n) := by
  have hEq : heavyCell η d n = ⋃ w : {w : Fin n→Bool | d≤η (prefixCell w)},prefixCell w.val := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨⟨prefixOf n z,hz⟩,fun _=>rfl⟩
    · intro hz
      obtain ⟨w,hw⟩ := mem_iUnion.mp hz
      have he : prefixOf n z = w.val := funext hw
      simpa only [heavyCell,mem_ofPred_eq,he] using w.property
  rw [hEq]
  exact isClosed_iUnion_of_finite fun w=>prefixCell_isClosed w.val

theorem heavyCell_antitone (η : Measure Cantor) (d : ℝ≥0∞) :
    Antitone (heavyCell η d) :=
  fun _ _ h z hz=>hz.trans (measure_mono (prefixCell_nested z h))

/-- Diffuse measure gives uniformly small mass on a single finite level
of actual binary cylinders.  The compact trees are literal cylinders,
not conditional density bounds on a guessed support. -/
theorem diffuse_prefix_mass_small (η : Measure Cantor) [IsFiniteMeasure η]
    (hη : ∀ z,η {z}=0) (d : ℝ≥0∞) (hd : 0<d) :
    ∃ n : ℕ,∀ w : Fin n→Bool,η (prefixCell w)<d := by
  by_contra! h
  have hN (n : ℕ) : (heavyCell η d n).Nonempty := by
    obtain ⟨w,hw⟩ := h n
    let z : Cantor := fun j=>if hj : j<n then w ⟨j,hj⟩ else false
    have he : prefixOf n z=w := by
      funext i
      change (if hi : i.val<n then w ⟨i.val,hi⟩ else false) = w i
      rw [dite_eq_left i.isLt]
    exact ⟨z,by simpa only [heavyCell,mem_ofPred_eq,he] using hw⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (heavyCell η d) (fun n=>heavyCell_antitone η d (Nat.le_succ n)) hN
    (heavyCell_isClosed η d 0).isCompact (heavyCell_isClosed η d)
  have hzero : η (⋂ n,prefixCell (prefixOf n z))=0 := by rw [prefixCell_singleton,hη z]
  have he := (prefixCell_nested z).measure_iInter
    (fun n=>(prefixCell_borel (prefixOf n z)).nullMeasurableSet) ⟨0,measure_ne_top η _⟩
  rw [he] at hzero
  have hi : d≤⨅ n,η (prefixCell (prefixOf n z)) := le_iInf fun n=>mem_iInter.mp hz n
  exact hd.not_ge (hzero ▸ hi)

end
end InvariantsUniversality.StructuralCollision


namespace InvariantsUniversality.StructuralCollision
open Set Filter Function Topology MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) [IsFiniteMeasure μ] (K : Kernel X Y) [IsMarkovKernel K]

def squareEnergy (d : ℕ→ℕ) (U : (n : ℕ) → Fin (d n) → Set Y) (n : ℕ) (x : X) : ℝ :=
  ∑ i : Fin (d n), ((K x).real (U n i))^2

omit [IsMarkovKernel K] in
theorem squareEnergy_nonneg (d : ℕ→ℕ) (U : (n : ℕ)→Fin (d n)→Set Y) (n : ℕ) (x : X) :
    0≤ squareEnergy K d U n x := Finset.sum_nonneg fun _ _=>sq_nonneg _

omit [IsMarkovKernel K] in
theorem squareEnergy_measurable (d : ℕ→ℕ) (U : (n : ℕ)→Fin (d n)→Set Y)
    (hU : ∀ n i,MeasurableSet (U n i)) (n : ℕ) : Measurable (squareEnergy K d U n) :=
  Finset.measurable_sum _ fun i _=>(K.measurable_coe (hU n i)).ennreal_toReal.pow_const 2

theorem squareEnergy_integrable (d : ℕ→ℕ) (U : (n : ℕ)→Fin (d n)→Set Y)
    (hU : ∀ n i,MeasurableSet (U n i)) (n : ℕ) : Integrable (squareEnergy K d U n) μ := by
  refine (integrable_const (d n : ℝ)).mono'
    (squareEnergy_measurable K d U hU n).aestronglyMeasurable (Eventually.of_forall fun x=>?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (squareEnergy_nonneg K d U n x)]
  unfold squareEnergy
  have hh (i : Fin (d n)) : ((K x).real (U n i))^2 ≤ (1 : ℝ) := by
    have h := measureReal_le_one (μ:=K x) (s:=U n i)
    exact (pow_le_pow_left₀ measureReal_nonneg h 2).trans (by simp)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hh i)

/-- The exceptional rows are covered by explicit measurable countably
many thresholds, even though the row-atom test quantifies over all
actual labels. -/
theorem no_row_atom_of_decaying_squareEnergy
    {A : Type*} (f : Y→A) (D : Set A)
    (d : ℕ→ℕ) (U : (n : ℕ)→Fin (d n)→Set Y)
    (hU : ∀ n i,MeasurableSet (U n i))
    (hCover : ∀ n a,a∉D → ∃ i,f ⁻¹' {a} ⊆ U n i)
    (hDecay : Tendsto (fun n=>∫ x,squareEnergy K d U n x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ a∉D, K x (f ⁻¹' {a})=0 := by
  let Bad (q : ℚ) : Set X := {x | 0<(q:ℝ) ∧ ∀ n,(q:ℝ)≤squareEnergy K d U n x}
  have hBorel (q : ℚ) : MeasurableSet (Bad q) := by
    unfold Bad
    simp only [ofPred_and,ofPred_forall]
    exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun n=>
      measurableSet_le measurable_const (squareEnergy_measurable K d U hU n))
  have hNull (q : ℚ) : μ (Bad q)=0 := by
    by_cases hq : 0<(q:ℝ)
    · by_contra hn
      have hpos : 0<μ.real (Bad q) := ENNReal.toReal_pos hn (measure_ne_top μ _)
      have hlt : ∀ᶠ n in atTop, (∫ x,squareEnergy K d U n x ∂μ) <
          (q:ℝ) * μ.real (Bad q) := (tendsto_order.1 hDecay).2 _ (mul_pos hq hpos)
      obtain ⟨n,hn'⟩ := hlt.exists
      let b : X→ℝ := (Bad q).indicator fun _=>q
      have hInt : Integrable b μ := (integrable_const (q:ℝ)).indicator (hBorel q)
      have hMono : ∀ x,b x≤squareEnergy K d U n x := by
        intro x
        by_cases hx : x∈Bad q
        · simpa only [b,Set.indicator_of_mem hx] using hx.2 n
        · simpa only [b,Set.indicator_of_notMem hx] using squareEnergy_nonneg K d U n x
      have hw := integral_mono hInt (squareEnergy_integrable μ K d U hU n) hMono
      rw [show b=(Bad q).indicator (fun _=>(q:ℝ)) from rfl,integral_indicator (hBorel q),
        setIntegral_const,smul_eq_mul,mul_comm] at hw
      exact hn'.not_ge hw
    · have hEmp : Bad q=∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hx=>hq hx.1
      simp [hEmp]
  filter_upwards [ae_all_iff.mpr fun q=>measure_eq_zero_iff_ae_notMem.mp (hNull q)]
    with x hx
  intro a ha
  by_contra hn
  have hA : 0<(K x).real (f⁻¹' {a}) := ENNReal.toReal_pos hn (measure_ne_top _ _)
  obtain ⟨q,hq,hql⟩ := exists_rat_btwn (sq_pos_of_pos hA)
  apply hx q
  refine ⟨hq,fun n=>?_⟩
  obtain ⟨i,hi⟩ := hCover n a ha
  have hm : (K x).real (f⁻¹' {a})≤(K x).real (U n i) := measureReal_mono hi
  have h₂ := pow_le_pow_left₀ (le_of_lt hA) hm 2
  have hOne : ((K x).real (U n i))^2 ≤ squareEnergy K d U n x := by
    unfold squareEnergy
    exact Finset.single_le_sum (f:=fun j : Fin (d n)=>((K x).real (U n j))^2)
      (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  exact hql.le.trans (h₂.trans hOne)

end
end InvariantsUniversality.StructuralCollision

namespace InvariantsUniversality.StructuralCollision
open Set Filter Function Topology MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace BigOperators
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Y] [Nonempty Y]

theorem markov_indicator_square_integral (π : Measure (X×Y)) [IsFiniteMeasure π]
    (t : Set Y) (ht : MeasurableSet t) :
    (∫ x,(π.condKernel x).real t ^ 2 ∂π.fst) =
      ‖markovOp π (indicatorConstLp 2 ht (measure_ne_top π.snd t) (1:ℝ))‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine (integral_congr_ae ((markov_indicator_ae_kernel π ht).mono fun x hx=>?_)).symm
  change markovOp π (indicatorConstLp 2 ht (measure_ne_top π.snd t) (1:ℝ)) x =
      (π.condKernel x).real t at hx
  simp only [hx,Real.inner_apply,pow_two]

theorem compact_squareEnergy_decay_of_small_cells (π : Measure (X×Y)) [IsFiniteMeasure π]
    (hP : IsCompactOperator (markovOp π))
    (d : ℕ→ℕ) (U : (n : ℕ)→Fin (d n)→Set Y)
    (hU : ∀ n i,MeasurableSet (U n i))
    (hSmall : ∀ δ : ℝ≥0∞,0<δ → ∀ᶠ n in atTop,∀ i,π.snd (U n i)≤δ)
    (hBudget : ∀ n,∑ i : Fin (d n),π.snd.real (U n i)≤1) :
    Tendsto (fun n=>∫ x,squareEnergy π.condKernel d U n x ∂π.fst) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun n=>hb.trans_le
      (integral_nonneg (squareEnergy_nonneg π.condKernel d U n))
  · intro b hb
    let ε := Real.sqrt (b/2)
    have hε : 0<ε := Real.sqrt_pos.mpr (half_pos hb)
    obtain ⟨δ,hδ,hEst⟩ := compact_indicator_uniform π.snd (markovOp π) hP ε hε
    filter_upwards [hSmall δ hδ] with n hn
    have hInt (i : Fin (d n)) : Integrable (fun x=>(π.condKernel x).real (U n i)^2) π.fst := by
      refine (integrable_const (1:ℝ)).mono'
        ((π.condKernel.measurable_coe (hU n i)).ennreal_toReal.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x=>?_ )
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      simpa using pow_le_pow_left₀ measureReal_nonneg (measureReal_le_one (μ:=π.condKernel x) (s:=U n i)) 2
    calc
      _ = ∑ i : Fin (d n), ∫ x,(π.condKernel x).real (U n i)^2 ∂π.fst := by
        unfold squareEnergy
        exact integral_finsetSum _ (fun i _=>hInt i)
      _ = ∑ i : Fin (d n),‖markovOp π (indicatorConstLp 2 (hU n i)
          (measure_ne_top π.snd (U n i)) (1:ℝ))‖^2 :=
        Finset.sum_congr rfl fun i _=>markov_indicator_square_integral π (U n i) (hU n i)
      _ ≤ ∑ i : Fin (d n),ε^2*π.snd.real (U n i) :=
        Finset.sum_le_sum fun i _=>hEst (U n i) (hU n i) (hn i)
      _ ≤ ε^2 := by
        rw [← Finset.mul_sum]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hBudget n) (sq_nonneg ε)
      _ = b/2 := Real.sq_sqrt (le_of_lt (half_pos hb))
      _ < b := half_lt_self hb

end
end InvariantsUniversality.StructuralCollision

namespace InvariantsUniversality.StructuralCollision
open Set Filter Function Topology MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace Y] [Nonempty Y]

theorem compact_markov_implies_conditionalAtoms (π : Measure (X×Y)) [IsProbabilityMeasure π]
    (hP : IsCompactOperator (markovOp π)) : ConditionalAtomsSafe π := by
  classical
  intro g hg
  let D := realAtoms π.snd g
  have hDB : MeasurableSet D := (realAtoms_countable π.snd hg).measurableSet
  let S := g⁻¹' Dᶜ
  have hS : MeasurableSet S := hDB.compl.preimage hg
  obtain ⟨b,hb,hInj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated ℝ
  let c : Y→Cantor := b ∘ g
  have hc : Measurable c := hb.comp hg
  let η : Measure Cantor := (π.snd.restrict S).map c
  have hη (z : Cantor) : η {z}=0 := by
    change (π.snd.restrict S).map c {z}=0
    rw [Measure.map_apply hc (measurableSet_singleton z),
      Measure.restrict_apply ((measurableSet_singleton z).preimage hc)]
    by_cases hz : z∈Set.range b
    · obtain ⟨t,rfl⟩:=hz
      have he : c⁻¹' {b t} = g⁻¹' {t} := by
        ext y
        change b (g y)=b t ↔ g y=t
        exact hInj.eq_iff
      rw [he]
      by_cases ht : t∈D
      · have hz : g⁻¹' {t} ∩ S = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.mpr fun y h=>?_
          have hg : g y=t := h.1
          exact h.2 (hg.symm ▸ ht)
        rw [hz,measure_empty]
      · exact measure_mono_null inter_subset_left (le_antisymm (le_of_not_gt ht) zero_le)
    · have hz' : c⁻¹' {z}=∅ := by
        ext y
        exact ⟨fun h=>(hz ⟨g y,h⟩).elim,False.elim⟩
      rw [hz',empty_inter,measure_empty]
  let d (n : ℕ) := Fintype.card (Fin n→Bool)
  let e (n : ℕ) : (Fin n→Bool) ≃ Fin (d n) := Fintype.equivFin _
  let U (n : ℕ) (i : Fin (d n)) : Set Y := c⁻¹' prefixCell ((e n).symm i) ∩ S
  have hU (n : ℕ) (i : Fin (d n)) : MeasurableSet (U n i) :=
    ((prefixCell_borel _).preimage hc).inter hS
  have hMass (n : ℕ) (i : Fin (d n)) :
      π.snd (U n i)=η (prefixCell ((e n).symm i)) := by
    change π.snd (U n i) = (π.snd.restrict S).map c (prefixCell ((e n).symm i))
    rw [Measure.map_apply hc (prefixCell_borel _),
      Measure.restrict_apply ((prefixCell_borel _).preimage hc)]
  have hSmall (δ : ℝ≥0∞) (hd : 0<δ) :
      ∀ᶠ n in atTop,∀ i,π.snd (U n i)≤δ := by
    obtain ⟨N,hN⟩ := diffuse_prefix_mass_small η hη δ hd
    refine eventually_atTop.mpr ⟨N,fun n hn i=>?_⟩
    let w : Fin N→Bool := fun j=>(e n).symm i (j.castLE hn)
    have hSub : prefixCell ((e n).symm i)⊆prefixCell w :=
      fun _ hy j=>hy (j.castLE hn)
    exact (hMass n i).trans_le ((measure_mono hSub).trans (hN w).le)
  have hBudget (n : ℕ) : ∑ i : Fin (d n),π.snd.real (U n i)≤1 := by
    have hDisj : Pairwise (Disjoint on U n) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun y hi hj=>?_ 
      apply hij
      apply (e n).symm.injective
      funext k
      exact ((hi.1 : c y∈prefixCell ((e n).symm i)) k).symm.trans
        ((hj.1 : c y∈prefixCell ((e n).symm j)) k)
    have he : ∑ i : Fin (d n),π.snd.real (U n i) =
        π.snd.real (⋃ i,U n i) := by
      change (∑ i : Fin (d n),(π.snd (U n i)).toReal) =
        (π.snd (⋃ i,U n i)).toReal
      rw [measure_iUnion hDisj (hU n),tsum_fintype,ENNReal.toReal_sum]
      intro i _
      exact measure_ne_top π.snd (U n i)
    exact he.trans_le measureReal_le_one
  have hCover (n : ℕ) (t : ℝ) (ht : t∉D) : ∃ i,g⁻¹' {t}⊆U n i := by
    refine ⟨e n (prefixOf n (b t)),fun y hy=>?_⟩
    change g y=t at hy
    refine ⟨?_,by simpa only [S,mem_preimage,mem_compl_iff,hy] using ht⟩
    change c y∈prefixCell ((e n).symm (e n (prefixOf n (b t))))
    rw [(e n).symm_apply_apply]
    intro i
    simp only [c,Function.comp_apply,hy,prefixOf]
  have hEnergy := compact_squareEnergy_decay_of_small_cells π hP d U hU hSmall hBudget
  have h := no_row_atom_of_decaying_squareEnergy π.fst π.condKernel g D d U hU hCover hEnergy
  filter_upwards [h] with x hx
  intro t ht
  exact Classical.byContradiction fun hD=> (ne_of_gt ht) (hx t hD)

end
end InvariantsUniversality.StructuralCollision

#print axioms InvariantsUniversality.StructuralCollision.compact_indicator_uniform
#print axioms InvariantsUniversality.StructuralCollision.conditional_atoms_imply_scalar_safe
#print axioms InvariantsUniversality.StructuralCollision.diffuse_prefix_mass_small
#print axioms InvariantsUniversality.StructuralCollision.no_row_atom_of_decaying_squareEnergy
#print axioms InvariantsUniversality.StructuralCollision.markov_indicator_square_integral
#print axioms InvariantsUniversality.StructuralCollision.compact_squareEnergy_decay_of_small_cells
#print axioms InvariantsUniversality.StructuralCollision.compact_markov_implies_conditionalAtoms


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open JPCube (Cantor fairHaar)
open InvariantsUniversality.StructuralCollision (realAtoms ScalarCollisionSafe)
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation (finite_flip_zero_one)
open scoped Classical Topology ENNReal
noncomputable section

/-- Every invariant countable list has one literal common entry almost
everywhere in a class-preserving Haar coupling that passes the scalar
collision test. Compactness will supply that test, not a simultaneous
Borel enumeration or a disintegration of the list. -/
theorem invariant_list_ae_common_of_scalar {E : Cantor→Cantor→Prop}
    (efin : ∀ x y : Cantor, {i | x i ≠ y i}.Finite → E x y)
    (π : Measure (Cantor×Cantor)) [IsProbabilityMeasure π]
    (hS : π.snd=fairHaar)
    (hE : ∀ᵐ p ∂π, E p.1 p.2) (hSafe : ScalarCollisionSafe π)
    (f : Cantor→ℕ→Cantor) (hf : ∀ n : ℕ,Measurable (fun x=>f x n))
    (hinv : ∀ x y, E x y → range (f x)=range (f y)) :
    ∃ z : Cantor,∀ᵐ x ∂fairHaar,z∈range (f x) := by
  let e := embeddingReal Cantor
  have he := measurableEmbedding_embeddingReal Cantor
  let g (n : ℕ) (x : Cantor) := e (f x n)
  have hg (n : ℕ) : Measurable (g n) := he.measurable.comp (hf n)
  let A₀ := realAtoms π.snd (g 0)
  have hAtom (n : ℕ) : ∀ᵐ p ∂π, g n p.1=g 0 p.2 → g 0 p.2∈A₀ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hSafe (g n) (g 0) (hg n) (hg 0))]
      with p hp h
    by_contra hn
    apply hp
    refine ⟨h,?_⟩
    exact fun hm=>hn (h ▸ hm.2)
  have hGood : ∀ᵐ p ∂π,g 0 p.2∈A₀ := by
    filter_upwards [ae_all_iff.mpr hAtom,hE] with p hp hrel
    have hh : f p.2 0∈range (f p.1) := by
      rw [hinv _ _ hrel]
      exact mem_range_self 0
    obtain ⟨n,hn⟩ := hh
    exact hp n (congrArg e hn)
  obtain ⟨p,hp⟩ := hGood.exists
  let z := f p.2 0
  let D : Set Cantor := {x | z∈range (f x)}
  have hDB : MeasurableSet D := by
    have hD : D=⋃ n : ℕ,{x | f x n=z} := by
      ext x
      simp only [D,mem_ofPred_eq,mem_range,mem_iUnion]
    rw [hD]
    exact MeasurableSet.iUnion fun n=>measurableSet_eq_fun (hf n) measurable_const
  have hp' : 0<fairHaar ((g 0)⁻¹' {g 0 p.2}) := by
    change 0<π.snd ((g 0)⁻¹' {g 0 p.2}) at hp
    rwa [hS] at hp
  have hPos : 0<fairHaar D := hp'.trans_le (measure_mono (by
    intro x hx
    have hx' : e (f x 0) = e (f p.2 0) := hx
    exact ⟨0,he.injective hx'⟩))
  have hDinv (a : Cantor) (ha : ∃ n : ℕ, ∀ i≥n,a i=false) : rawXor a ⁻¹' D=D := by
    obtain ⟨n,hn⟩ := ha
    ext x
    have hF : {i | (rawXor a x) i ≠ x i}.Finite := (finite_Iio n).subset (by
      intro i hi
      by_contra! hin
      have hni : n ≤ i := Nat.le_of_not_gt (show ¬ i < n from hin)
      exact hi (by simp [rawXor,hn i hni]))
    have hE' := efin (rawXor a x) x hF
    change (z∈range (f (rawXor a x))) ↔ z∈range (f x)
    rw [hinv _ _ hE']
  have hOne := (finite_flip_zero_one D hDB.nullMeasurableSet hDinv).resolve_left hPos.ne'
  refine ⟨z,?_⟩
  apply mem_ae_iff.mpr
  exact (prob_compl_eq_zero_iff hDB).mpr hOne

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.invariant_list_ae_common_of_scalar

namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open JPCube (Cantor fairHaar)
open InvariantsUniversality.StructuralCollision (markovOp conditional_atoms_imply_scalar_safe
  compact_markov_implies_conditionalAtoms)

theorem invariant_list_ae_common_of_compact {E : Cantor→Cantor→Prop}
    (efin : ∀ x y : Cantor, {i | x i ≠ y i}.Finite → E x y)
    (π : Measure (Cantor×Cantor)) [IsProbabilityMeasure π]
    (hS : π.snd=fairHaar) (hE : ∀ᵐ p ∂π, E p.1 p.2)
    (hK : IsCompactOperator (markovOp π))
    (f : Cantor→ℕ→Cantor) (hf : ∀ n : ℕ,Measurable (fun x=>f x n))
    (hinv : ∀ x y, E x y → range (f x)=range (f y)) :
    ∃ z : Cantor,∀ᵐ x ∂fairHaar,z∈range (f x) :=
  invariant_list_ae_common_of_scalar efin π hS hE
    (conditional_atoms_imply_scalar_safe π (compact_markov_implies_conditionalAtoms π hK))
    f hf hinv

end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.invariant_list_ae_common_of_compact


namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open scoped Classical Topology ENNReal BigOperators
noncomputable section

def sign (x : Bool) : ℝ := if x then -1 else 1

theorem sign_mul_self (b : Bool) : sign b * sign b=1 := by cases b <;> norm_num [sign]

def xor (x y : Cantor) : Cantor := fun i=>if x i then !y i else y i
def bit (i : ℕ) : Cantor := fun j=>decide (j=i)

def χ (F : Finset ℕ) : C(Cantor,ℝ) where
  toFun x := ∏ i∈F,sign (x i)
  continuous_toFun := continuous_finsetProd F fun i _=>
    (continuous_of_discreteTopology (f:=sign)).comp (continuous_apply i)

theorem χ_apply (F : Finset ℕ) (x : Cantor) : χ F x = ∏ i∈F,sign (x i) := rfl

theorem χ_empty : χ ∅ = 1 := by ext x; simp [χ_apply]

theorem χ_mult_xor (F : Finset ℕ) (x y : Cantor) : χ F (xor x y) = χ F x * χ F y := by
  simp only [χ_apply,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _=>?_ )
  change sign (if x i then !y i else y i)=sign (x i)*sign (y i)
  cases hx:x i <;> cases hy:y i <;> norm_num [sign]

theorem χ_mul_self (F : Finset ℕ) (x : Cantor) : χ F x * χ F x=1 := by
  simp [χ_apply,←Finset.prod_mul_distrib,sign_mul_self]

theorem χ_bit (F : Finset ℕ) (i : ℕ) : χ F (bit i) = if i∈F then -1 else 1 := by
  rw [χ_apply]
  by_cases hi : i∈F
  · rw [ite_eq_left hi,← Finset.mul_prod_erase F _ hi]
    have h : (∏ j∈F.erase i, sign (bit i j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp [bit,sign,(Finset.mem_erase.mp hj).1]
    simp [bit,sign]
  · rw [ite_eq_right hi]
    apply Finset.prod_eq_one
    intro j hj
    have hj' : j≠i := fun h=>hi (h ▸ hj)
    simp [bit,sign,hj']

theorem χ_mul (F G : Finset ℕ) : χ F * χ G=χ ((F\G)∪(G\F)) := by
  have hF : (F\G) ∪ (F∩G)=F := by ext i; simp; tauto
  have hG : (G\F) ∪ (F∩G)=G := by ext i; simp; tauto
  have hd₁ : Disjoint (F\G) (F∩G) := Finset.disjoint_left.mpr (by
    intro i hi h₂
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp h₂).2)
  have hd₂ : Disjoint (G\F) (F∩G) := Finset.disjoint_left.mpr (by
    intro i hi h₂
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp h₂).1)
  have hd₃ : Disjoint (F\G) (G\F) := Finset.disjoint_left.mpr (by
    intro i hi h₂
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp h₂).1)
  ext x
  change χ F x * χ G x = χ ((F\G)∪(G\F)) x
  have eF : χ F x = χ (F\G) x * χ (F∩G) x := by
    calc
      χ F x = χ ((F\G)∪(F∩G)) x := congrArg (fun U=>χ U x) hF.symm
      _ = _ := by simp only [χ_apply,Finset.prod_union hd₁]
  have eG : χ G x = χ (G\F) x * χ (F∩G) x := by
    calc
      χ G x = χ ((G\F)∪(F∩G)) x := congrArg (fun U=>χ U x) hG.symm
      _ = _ := by simp only [χ_apply,Finset.prod_union hd₂]
  rw [eF,eG]
  calc
    _ = (χ (F\G) x * χ (G\F) x) * (χ (F∩G) x * χ (F∩G) x) := by ring
    _ = χ ((F\G)∪(G\F)) x := by
      rw [χ_mul_self,mul_one]
      simp only [χ_apply,Finset.prod_union hd₃]

def walshMonoid : Submonoid C(Cantor,ℝ) where
  carrier := range χ
  one_mem' := ⟨∅,χ_empty⟩
  mul_mem' := by
    rintro _ _ ⟨F,rfl⟩ ⟨G,rfl⟩
    exact ⟨_,(χ_mul F G).symm⟩

def walshAlgebra := Algebra.adjoin ℝ (range χ)

theorem walshAlgebra_toSubmodule :
    walshAlgebra.toSubmodule=Submodule.span ℝ (range χ) := by
  rw [walshAlgebra,Algebra.adjoin_eq_span]
  exact congrArg (fun S : Submonoid C(Cantor,ℝ)=>Submodule.span ℝ (S : Set C(Cantor,ℝ)))
    walshMonoid.closure_eq

theorem walshAlgebra_separates : walshAlgebra.SeparatesPoints := by
  intro x y h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨(χ {i} : Cantor→ℝ),⟨χ {i},Algebra.subset_adjoin (mem_range_self _),rfl⟩,?_⟩
  simp only [χ_apply,Finset.prod_singleton]
  cases hx : x i <;> cases hy : y i
  · exact (hi (hx.trans hy.symm)).elim
  · norm_num [sign,hx,hy]
  · norm_num [sign,hx,hy]
  · exact (hi (hx.trans hy.symm)).elim

theorem walshSpan_dense : Dense (Submodule.span ℝ (range χ) : Set C(Cantor,ℝ)) := by
  rw [← walshAlgebra_toSubmodule]
  change Dense (walshAlgebra : Set C(Cantor,ℝ))
  rw [dense_iff_closure_eq]
  change (walshAlgebra.topologicalClosure : Set C(Cantor,ℝ))=univ
  rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ walshAlgebra_separates]
  rfl

abbrev HaarL2 := Lp ℝ 2 fairHaar

def χLp (F : Finset ℕ) : HaarL2 := ContinuousMap.toLp 2 fairHaar ℝ (χ F)

theorem walshLpSpan_dense : Dense (Submodule.span ℝ (range χLp) : Set HaarL2) := by
  let L : C(Cantor,ℝ) →L[ℝ] HaarL2 := ContinuousMap.toLp 2 fairHaar ℝ
  have hL : DenseRange L := ContinuousMap.toLp_denseRange ℝ fairHaar ℝ (by norm_num)
  apply hL.dense_of_mapsTo L.continuous walshSpan_dense
  have hMap : Submodule.map L.toLinearMap (Submodule.span ℝ (range χ)) =
      Submodule.span ℝ (range χLp) := by
    rw [Submodule.map_span, ←range_comp]
    rfl
  intro f hf
  rw [←hMap]
  exact ⟨f,hf,rfl⟩

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.walshLpSpan_dense

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

theorem xor_continuous (a : Cantor) : Continuous (xor a) :=
  continuous_pi fun i=>(continuous_of_discreteTopology (f:=fun b : Bool=>if a i then !b else b)).comp
    (continuous_apply i)

theorem integral_xor (a : Cantor) (f : C(Cantor,ℝ)) :
    (∫ x,f (xor a x) ∂fairHaar) = ∫ x,f x ∂fairHaar := by
  have he : fairHaar.map (xor a)=fairHaar := JPCube.fairHaar_translate a
  have hm : AEStronglyMeasurable (fun x=>f x) (fairHaar.map (xor a)) := by
    rw [he]
    exact f.continuous.aestronglyMeasurable
  have h := integral_map (xor_continuous a).measurable.aemeasurable hm
  rw [he] at h
  exact h.symm

theorem χLp_inner (F G : Finset ℕ) :
    ⟪χLp F,χLp G⟫_ℝ = (∫ x,(χ F x)*(χ G x) ∂fairHaar) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hF : (χLp F : Cantor→ℝ) =ᵐ[fairHaar] χ F := ContinuousMap.coeFn_toLp fairHaar (χ F)
  have hG : (χLp G : Cantor→ℝ) =ᵐ[fairHaar] χ G := ContinuousMap.coeFn_toLp fairHaar (χ G)
  filter_upwards [hF,hG] with x hx hy
  rw [hx,hy,Real.inner_apply]

theorem walsh_inner_eq_zero (F G : Finset ℕ) (hFG : F≠G) :
    (∫ x,(χ F x)*(χ G x) ∂fairHaar)=0 := by
  have hdiff : ∃ i : ℕ, (i∈F ∧ i∉G) ∨ (i∈G ∧ i∉F) := by
    by_contra! h
    apply hFG
    ext i
    specialize h i
    tauto
  obtain ⟨i,hi⟩ := hdiff
  let C : C(Cantor,ℝ) := χ F * χ G
  have hs (x : Cantor) : C (xor (bit i) x) = -(C x) := by
    change χ F (xor (bit i) x) * χ G (xor (bit i) x) = -(χ F x * χ G x)
    rw [χ_mult_xor,χ_mult_xor,χ_bit,χ_bit]
    rcases hi with h | h
    · rw [ite_eq_left h.1,ite_eq_right h.2]
      ring
    · rw [ite_eq_left h.1,ite_eq_right h.2]
      ring
  have he := integral_xor (bit i) C
  simp_rw [hs,integral_neg] at he
  change (∫ x,C x ∂fairHaar)=0
  linarith

theorem walsh_orthonormal : Orthonormal ℝ χLp := by
  rw [orthonormal_iff_ite]
  intro F G
  rw [χLp_inner]
  by_cases h : F=G
  · subst G
    simp [χ_mul_self]
  · rw [ite_eq_right h,walsh_inner_eq_zero F G h]

def masked (s w : Cantor) : Cantor := fun i=>if s i then w i else false

theorem mask_cont (s : Cantor) : Continuous (masked s) :=
  continuous_pi fun i=>(continuous_of_discreteTopology (f:=fun b : Bool=>if s i then b else false)).comp
    (continuous_apply i)

theorem masked_xor_bit (s w : Cantor) {i : ℕ} (hi : s i=true) :
    masked s (xor (bit i) w)=xor (bit i) (masked s w) := by
  funext j
  by_cases hj : j=i
  · subst j
    simp [masked,xor,bit,hi]
  · simp [masked,xor,bit,hj]

theorem integral_masked_walsh (s : Cantor) (F : Finset ℕ) :
    (∫ w,χ F (masked s w) ∂fairHaar) =
      if ∀ i∈F,s i=false then 1 else 0 := by
  by_cases h : ∀ i∈F,s i=false
  · rw [ite_eq_left h]
    have hOne (w : Cantor) : χ F (masked s w)=1 := by
      rw [χ_apply]
      exact Finset.prod_eq_one (fun i hi=>by simp [masked,sign,h i hi])
    simp [hOne]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi,hsi⟩ := h
    have hs : s i=true := by cases hz:s i <;> simp_all
    let C : C(Cantor,ℝ) := (χ F).comp ⟨masked s,mask_cont s⟩
    have hNeg (x : Cantor) : C (xor (bit i) x) = -(C x) := by
      change χ F (masked s (xor (bit i) x)) = -χ F (masked s x)
      rw [masked_xor_bit s x hs,χ_mult_xor,χ_bit,ite_eq_left hi]
      ring
    have he := integral_xor (bit i) C
    simp_rw [hNeg,integral_neg] at he
    change (∫ x,C x ∂fairHaar)=0
    linarith

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.walsh_orthonormal
#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.integral_masked_walsh


namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace
open InnerProductSpace
open scoped Classical Topology BigOperators InnerProductSpace
noncomputable section

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A useful finite-span diagonal estimate, without assuming a named
infinite-dimensional spectral theorem. -/
theorem diagonal_norm_le (e : I→H) (he : Orthonormal ℝ e)
    (hdense : Dense (Submodule.span ℝ (range e) : Set H))
    (T : H→L[ℝ]H) (D : I→ℝ) (hD : ∀ i,T (e i)=D i • e i)
    {δ : ℝ} (hδ : 0≤δ) (hbound : ∀ i,|D i|≤δ) : ‖T‖≤δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hδ
  let A : Set H := {x | ‖T x‖≤δ*‖x‖}
  have hA : IsClosed A := isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)
  have hspan : (Submodule.span ℝ (range e) : Set H) ⊆ A := by
    intro x hx
    obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    change (∑ i∈c.support,c i • e i)=x at hc
    let F := c.support
    have sqNorm (a : I→ℝ) :
        ‖∑ i∈F,a i • e i‖^2 = ∑ i∈F,(a i)^2 := by
      rw [← real_inner_self_eq_norm_sq,he.inner_sum]
      simp [pow_two]
    change ‖T x‖≤δ*‖x‖
    rw [←hc]
    have ht : T (∑ i∈F,c i • e i) = ∑ i∈F,(c i*D i) • e i := by
      simp only [map_sum,map_smul,hD,smul_smul]
    rw [ht]
    have hs : ‖∑ i∈F,(c i*D i) • e i‖^2 ≤ (δ*‖∑ i∈F,c i • e i‖)^2 := by
      rw [mul_pow,sqNorm,sqNorm,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hi : (D i)^2 ≤ δ^2 := sq_le_sq.mpr (by rw [abs_of_nonneg hδ]; exact hbound i)
      rw [mul_pow,mul_comm (δ^2)]
      exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    exact le_of_sq_le_sq hs (mul_nonneg hδ (norm_nonneg _))
  have hSub := closure_minimal hspan hA
  rw [hdense.closure_eq] at hSub
  exact fun x=>hSub (mem_univ x)

def partialDiagonal (e : I→H) (D : I→ℝ) (F : Finset I) : H→L[ℝ]H :=
  ∑ i∈F, D i • rankOne ℝ (e i) (e i)

theorem partialDiagonal_compact (e : I→H) (D : I→ℝ) (F : Finset I) :
    IsCompactOperator (partialDiagonal e D F) := by
  induction F using Finset.induction_on with
  | empty => simpa [partialDiagonal] using (isCompactOperator_zero : IsCompactOperator (0 : H→L[ℝ]H))
  | insert i F hi ih =>
    have hc : IsCompactOperator (rankOne ℝ (e i) (e i)) := by
      rw [rankOne_def']
      exact (isCompactOperator_of_locallyCompactSpace_rng
        (ContinuousLinearMap.toSpanSingleton ℝ (e i))).comp_clm (innerSL ℝ (e i))
    rw [partialDiagonal,Finset.sum_insert hi]
    change IsCompactOperator (fun x=>D i • rankOne ℝ (e i) (e i) x + partialDiagonal e D F x)
    exact (hc.smul (D i)).add ih

theorem partialDiagonal_apply_basis (e : I→H) (he : Orthonormal ℝ e)
    (D : I→ℝ) (F : Finset I) (i : I) :
    partialDiagonal e D F (e i) = if i∈F then D i • e i else 0 := by
  simp only [partialDiagonal,sum_apply,smul_apply,
    rankOne_apply,orthonormal_iff_ite.mp he,ite_smul,one_smul,zero_smul]
  by_cases hi : i∈F
  · rw [ite_eq_left hi,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · exact fun h=>False.elim (h hi)
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun j hj=>by
      have hji : j≠i := fun h=>hi (h ▸ hj)
      simp [hji]

theorem compact_of_diagonal_small [CompleteSpace H] (e : I→H) (he : Orthonormal ℝ e)
    (hdense : Dense (Submodule.span ℝ (range e) : Set H))
    (T : H→L[ℝ]H) (D : I→ℝ) (hD : ∀ i,T (e i)=D i • e i)
    (hSmall : ∀ ε : ℝ,0<ε→∃ F : Finset I,∀ i∉F,|D i|≤ε) :
    IsCompactOperator T := by
  let S : Set (H→L[ℝ]H) := {A | IsCompactOperator A}
  have hC : IsClosed S := isClosed_setOfPred_isCompactOperator
  have hMem : T∈closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hHalf : 0<ε/2 := by positivity
    obtain ⟨F,hF⟩ := hSmall (ε/2) hHalf
    let C := partialDiagonal e D F
    let d (i : I) := if i∈F then 0 else D i
    have hDiag (i : I) : (T-C) (e i)=d i • e i := by
      change T (e i)-C (e i)=d i • e i
      rw [hD,partialDiagonal_apply_basis e he]
      by_cases hi : i∈F <;> simp [d,hi]
    have hB (i : I) : |d i|≤ε/2 := by
      by_cases hi : i∈F
      · simpa [d,hi] using hHalf.le
      · simpa [d,hi] using hF i hi
    refine ⟨C,partialDiagonal_compact e D F,?_⟩
    rw [dist_eq_norm]
    exact (diagonal_norm_le e he hdense (T-C) d hDiag hHalf.le hB).trans_lt (by linarith)
  rwa [hC.closure_eq] at hMem

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.diagonal_norm_le
#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.compact_of_diagonal_small

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open scoped Classical Topology ENNReal BigOperators
noncomputable section

theorem actual_pair_eval_continuous (i : ℕ) :
    Continuous (fun p : Cantor×Cantor => (p.1 i,p.2 i)) :=
  ((continuous_apply i : Continuous (Function.eval i : Cantor→Bool)).comp continuous_fst).prodMk
    ((continuous_apply i : Continuous (Function.eval i : Cantor→Bool)).comp continuous_snd)

theorem xor_joint_continuous : Continuous (fun p : Cantor×Cantor=>xor p.1 p.2) := by
  apply continuous_pi
  intro i
  let op (p : Bool×Bool) := if p.1 then !p.2 else p.2
  have hop : Continuous op := continuous_of_discreteTopology
  exact hop.comp (actual_pair_eval_continuous i)

theorem masked_joint_continuous : Continuous (fun p : Cantor×Cantor=>masked p.1 p.2) := by
  apply continuous_pi
  intro i
  let op (p : Bool×Bool) := if p.1 then p.2 else false
  have hop : Continuous op := continuous_of_discreteTopology
  exact hop.comp (actual_pair_eval_continuous i)

/-- Haar input and an independent physical difference sampled from ρ. -/
def convolutionPair (ρ : Measure Cantor) : Measure (Cantor×Cantor) :=
  (ρ.prod fairHaar).map (fun p=> (p.2,xor p.1 p.2))

theorem convolutionPair_measurable_map :
    Measurable (fun p : Cantor×Cantor=> (p.2,xor p.1 p.2)) :=
  measurable_snd.prodMk xor_joint_continuous.measurable

instance (ρ : Measure Cantor) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (convolutionPair ρ) :=
  by unfold convolutionPair; infer_instance

theorem convolutionPair_fst (ρ : Measure Cantor) [IsProbabilityMeasure ρ] :
    (convolutionPair ρ).fst = fairHaar := by
  unfold convolutionPair Measure.fst
  rw [Measure.map_map measurable_fst convolutionPair_measurable_map]
  change Measure.map Prod.snd (ρ.prod fairHaar) = fairHaar
  simp

theorem convolutionPair_snd (ρ : Measure Cantor) [IsProbabilityMeasure ρ] :
    (convolutionPair ρ).snd = fairHaar := by
  unfold convolutionPair Measure.snd
  rw [Measure.map_map measurable_snd convolutionPair_measurable_map]
  change Measure.map (fun p : Cantor×Cantor=>xor p.1 p.2) (ρ.prod fairHaar) = fairHaar
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply xor_joint_continuous.measurable hA,
      Measure.prod_apply (hA.preimage xor_joint_continuous.measurable)]
  have he (a : Cantor) :
      fairHaar (Prod.mk a ⁻¹' ((fun p : Cantor×Cantor=>xor p.1 p.2) ⁻¹' A)) = fairHaar A := by
    change fairHaar (xor a ⁻¹' A)=fairHaar A
    rw [← Measure.map_apply (xor_continuous a).measurable hA]
    exact congrArg (fun μ : Measure Cantor=>μ A) (JPCube.fairHaar_translate a)
  simp_rw [he,lintegral_const,measure_univ,mul_one]

/-- The independent fair increments on the selected physical coordinates. -/
def maskedDifferenceLaw (ρ : Measure Cantor) : Measure Cantor :=
  (ρ.prod fairHaar).map (fun p=>masked p.1 p.2)

instance (ρ : Measure Cantor) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (maskedDifferenceLaw ρ) :=
  by unfold maskedDifferenceLaw; infer_instance

theorem support_masked_subset (s w : Cantor) : support (masked s w) ⊆ support s := by
  intro i hi
  change masked s w i=true at hi
  change s i=true
  cases h : s i <;> simp_all [masked]

theorem difference_xor_support (x a : Cantor) :
    {i | x i ≠ xor a x i} = support a := by
  ext i
  change (x i ≠ if a i then !x i else x i) ↔ a i=true
  cases ha : a i <;> cases hx : x i <;> simp_all

theorem convolutionPair_diff_ae (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    {Q : Set Cantor} (hQ : MeasurableSet Q) (hq : ∀ᵐ a ∂ρ,a∈Q) :
    ∀ᵐ p ∂convolutionPair ρ, (fun i=>decide (p.1 i≠p.2 i))∈Q := by
  have hc : Continuous (fun p : Cantor×Cantor=> fun i=>decide (p.1 i≠p.2 i)) := by
    apply continuous_pi
    intro i
    let op (z : Bool×Bool) : Bool := decide (z.1 ≠ z.2)
    exact (continuous_of_discreteTopology : Continuous op).comp (actual_pair_eval_continuous i)
  have hA := hQ.preimage hc.measurable
  apply (ae_map_iff convolutionPair_measurable_map.aemeasurable hA).mpr
  have hfst : MeasurePreserving (Prod.fst : Cantor×Cantor→Cantor) (ρ.prod fairHaar) ρ :=
    ⟨measurable_fst,by simp⟩
  filter_upwards [hfst.quasiMeasurePreserving.ae hq] with p hp
  have hRead : (fun i=>decide (p.2 i≠xor p.1 p.2 i))=p.1 := by
    funext i
    cases ha : p.1 i <;> cases hx : p.2 i <;> simp [xor,ha,hx]
  exact hRead.symm ▸ hp

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.convolutionPair_fst
#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.convolutionPair_snd
#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.convolutionPair_diff_ae

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open JPCube (Cantor fairHaar)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

def markovWith (π : Measure (Cantor×Cantor)) (μ ν : Measure Cantor)
    (hf : π.fst=μ) (hs : π.snd=ν) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  ((Lp.compMeasurePreservingₗᵢ ℝ (E:=ℝ) (p:=2) Prod.fst
    (show MeasurePreserving Prod.fst π μ from ⟨measurable_fst,hf⟩)).toContinuousLinearMap).adjoint.comp
  (Lp.compMeasurePreservingₗᵢ ℝ (E:=ℝ) (p:=2) Prod.snd
    (show MeasurePreserving Prod.snd π ν from ⟨measurable_snd,hs⟩)).toContinuousLinearMap

theorem markovWith_compact_iff (π : Measure (Cantor×Cantor)) (μ ν : Measure Cantor)
    (hf : π.fst=μ) (hs : π.snd=ν) :
    IsCompactOperator (markovWith π μ ν hf hs) ↔
      IsCompactOperator (InvariantsUniversality.StructuralCollision.markovOp π) := by
  subst μ
  subst ν
  rfl

def convolutionMarkov (ρ : Measure Cantor) [IsProbabilityMeasure ρ] : HaarL2→L[ℝ]HaarL2 :=
  markovWith (convolutionPair ρ) fairHaar fairHaar (convolutionPair_fst ρ) (convolutionPair_snd ρ)

def l2Lift (f : C(Cantor,ℝ)) : HaarL2 := ContinuousMap.toLp 2 fairHaar ℝ f

theorem markovWith_inner (π : Measure (Cantor×Cantor))
    (hf0 : π.fst=fairHaar) (hs0 : π.snd=fairHaar)
    (f g : C(Cantor,ℝ)) :
    ⟪l2Lift g,markovWith π fairHaar fairHaar hf0 hs0 (l2Lift f)⟫_ℝ =
      ∫ p,g p.1 * f p.2 ∂π := by
  have hf : MeasurePreserving (Prod.fst : Cantor×Cantor→Cantor) π fairHaar :=
    ⟨measurable_fst,hf0⟩
  have hs : MeasurePreserving (Prod.snd : Cantor×Cantor→Cantor) π fairHaar :=
    ⟨measurable_snd,hs0⟩
  unfold markovWith
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  change ⟪Lp.compMeasurePreserving Prod.fst hf (l2Lift g),
    Lp.compMeasurePreserving Prod.snd hs (l2Lift f)⟫_ℝ = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hg₂ : (l2Lift g : Cantor→ℝ) =ᵐ[fairHaar] g :=
    ContinuousMap.coeFn_toLp fairHaar g
  have hf₂ : (l2Lift f : Cantor→ℝ) =ᵐ[fairHaar] f :=
    ContinuousMap.coeFn_toLp fairHaar f
  filter_upwards [Lp.coeFn_compMeasurePreserving (l2Lift g) hf,
      Lp.coeFn_compMeasurePreserving (l2Lift f) hs,hf.quasiMeasurePreserving.ae hg₂,hs.quasiMeasurePreserving.ae hf₂] with p h1 h2 h3 h4
  rw [h1,h2,Real.inner_apply]
  change l2Lift g p.1 * l2Lift f p.2 = _
  rw [h3,h4]

theorem convolutionMarkov_inner (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (f g : C(Cantor,ℝ)) :
    ⟪l2Lift g,convolutionMarkov ρ (l2Lift f)⟫_ℝ =
      ∫ p,g p.1 * f p.2 ∂convolutionPair ρ :=
  markovWith_inner (convolutionPair ρ) (convolutionPair_fst ρ) (convolutionPair_snd ρ) f g

theorem lift_inner (f g : C(Cantor,ℝ)) :
    ⟪l2Lift g,l2Lift f⟫_ℝ = ∫ x,g x*f x ∂fairHaar := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hG : (l2Lift g : Cantor→ℝ) =ᵐ[fairHaar] g := ContinuousMap.coeFn_toLp fairHaar g
  have hF : (l2Lift f : Cantor→ℝ) =ᵐ[fairHaar] f := ContinuousMap.coeFn_toLp fairHaar f
  filter_upwards [hG,hF] with x hg hf
  rw [hg,hf,Real.inner_apply]

theorem convolutionMarkov_walsh (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (F : Finset ℕ) :
    convolutionMarkov ρ (χLp F) = (∫ z,χ F z ∂ρ) • χLp F := by
  let D := convolutionMarkov ρ (χLp F) - (∫ z,χ F z ∂ρ) • χLp F
  have hLift (g : C(Cantor,ℝ)) : ⟪l2Lift g,D⟫_ℝ=0 := by
    have hf : Continuous (fun p : Cantor×Cantor=>g p.1 * χ F p.2) :=
      (g.continuous.comp continuous_fst).mul ((χ F).continuous.comp continuous_snd)
    have hi : Integrable (fun p : Cantor×Cantor=>g p.2 * χ F (xor p.1 p.2)) (ρ.prod fairHaar) :=
      (hf.comp (continuous_snd.prodMk xor_joint_continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change ⟪l2Lift g,convolutionMarkov ρ (l2Lift (χ F)) -
      (∫ z,χ F z ∂ρ) • l2Lift (χ F)⟫_ℝ = 0
    rw [inner_sub_right,inner_smul_right,convolutionMarkov_inner,lift_inner]
    have hm := integral_map (μ:=ρ.prod fairHaar) convolutionPair_measurable_map.aemeasurable
      (hf.aestronglyMeasurable (μ:=convolutionPair ρ))
    change (∫ p,g p.1* χ F p.2 ∂convolutionPair ρ)=
      ∫ p,g p.2* χ F (xor p.1 p.2) ∂ρ.prod fairHaar at hm
    rw [hm,integral_prod _ hi]
    have he (a x : Cantor) :
        g x * χ F (xor a x) = χ F a * (g x * χ F x) := by rw [χ_mult_xor]; ring
    simp only [he,integral_const_mul,integral_mul_const,sub_self]
  let C : Set HaarL2 := {x | ⟪x,D⟫_ℝ = 0}
  have hC : IsClosed C := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hC' : range l2Lift ⊆ C := range_subset_iff.mpr hLift
  have hd : DenseRange l2Lift := ContinuousMap.toLp_denseRange ℝ fairHaar ℝ (by norm_num)
  have hT := closure_minimal hC' hC
  rw [hd.closure_range] at hT
  have hInner : ⟪D,D⟫_ℝ=0 := hT (mem_univ D)
  have hZ : D=0 := inner_self_eq_zero.mp hInner
  exact sub_eq_zero.mp hZ

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.markovWith_compact_iff
#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.convolutionMarkov_walsh

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

structure HaarSelfCoupling where
  law : Measure (Cantor×Cantor)
  fst : law.fst=fairHaar
  snd : law.snd=fairHaar

instance (C : HaarSelfCoupling) : IsProbabilityMeasure C.law :=
  ⟨by rw [←Measure.fst_univ,C.fst,measure_univ]⟩

def HaarSelfCoupling.markov (C : HaarSelfCoupling) : HaarL2→L[ℝ]HaarL2 :=
  markovWith C.law fairHaar fairHaar C.fst C.snd

def differenceTape (p : Cantor×Cantor) : Cantor := fun i=>decide (p.1 i≠p.2 i)

theorem differenceTape_continuous : Continuous differenceTape := by
  apply continuous_pi
  intro i
  let op (z : Bool×Bool) : Bool := decide (z.1≠z.2)
  exact (continuous_of_discreteTopology : Continuous op).comp (actual_pair_eval_continuous i)

def HaarSelfCoupling.differenceLaw (C : HaarSelfCoupling) : Measure Cantor :=
  C.law.map differenceTape

instance (C : HaarSelfCoupling) : IsProbabilityMeasure C.differenceLaw :=
  by unfold HaarSelfCoupling.differenceLaw; infer_instance

def HaarSelfCoupling.carried (C : HaarSelfCoupling) (P : RawSubmeasure) : Prop :=
  ∀ᵐ p ∂C.law,P.Exh (support (differenceTape p))

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure)
open Submeasure (rawExhaustion_cantor_Borel)
open IdealChoice (rawExh_of_subset_mask)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

def avoids (F : Finset ℕ) : Set Cantor := {s | ∀ i∈F,s i=false}

theorem avoids_measurable (F : Finset ℕ) : MeasurableSet (avoids F) := by
  have e : avoids F = ⋂ i : ℕ,⋂ (_ : i∈F),{s : Cantor | s i=false} := by
    ext s
    simp [avoids]
  rw [e]
  exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun _=>
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const

theorem maskedDifference_walsh (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (F : Finset ℕ) : ∫ w,χ F w ∂maskedDifferenceLaw ρ = ρ.real (avoids F) := by
  have hm : AEStronglyMeasurable ((χ F) : Cantor→ℝ) (maskedDifferenceLaw ρ) :=
    (χ F).continuous.aestronglyMeasurable
  have hi : Integrable (fun p : Cantor×Cantor=>χ F (masked p.1 p.2)) (ρ.prod fairHaar) :=
    ((χ F).continuous.comp masked_joint_continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold maskedDifferenceLaw
  rw [integral_map masked_joint_continuous.measurable.aemeasurable hm,integral_prod _ hi]
  simp only [integral_masked_walsh]
  have he (x : Cantor) :
      (if ∀ i∈F,x i=false then (1:ℝ) else 0) = (avoids F).indicator (fun _=>1) x := by
    by_cases hx : x∈avoids F
    · have hh : ∀ i∈F,x i=false := hx
      rw [ite_eq_left hh,Set.indicator_of_mem hx]
    · have hh : ¬∀ i∈F,x i=false := hx
      rw [ite_eq_right hh,Set.indicator_of_notMem hx]
  simp_rw [he]
  rw [integral_indicator (avoids_measurable F)]
  simp [measureReal_def]

theorem maskedDifference_carried {P : RawSubmeasure} (ρ : Measure Cantor)
    [IsProbabilityMeasure ρ] (h : ∀ᵐ s ∂ρ,P.Exh (support s)) :
    ∀ᵐ w ∂maskedDifferenceLaw ρ,P.Exh (support w) := by
  apply (ae_map_iff masked_joint_continuous.measurable.aemeasurable
    (rawExhaustion_cantor_Borel P)).mpr
  have hF : MeasurePreserving (Prod.fst : Cantor×Cantor→Cantor) (ρ.prod fairHaar) ρ :=
    measurePreserving_fst
  filter_upwards [hF.quasiMeasurePreserving.ae h] with p hp
  exact rawExh_of_subset_mask P _ hp (support_masked_subset p.1 p.2)

/-- Exact compactness from actual tail omission, via a finite Fourier cutoff. -/
theorem compact_resampling_of_vanishing_omission (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (h : Tendsto (fun n : ℕ=>ρ.real {s : Cantor | s n=false}) atTop (𝓝 0)) :
    IsCompactOperator (convolutionMarkov (maskedDifferenceLaw ρ)) := by
  apply compact_of_diagonal_small χLp walsh_orthonormal walshLpSpan_dense _
    (fun F=>∫ w,χ F w ∂maskedDifferenceLaw ρ) (convolutionMarkov_walsh _)
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually_lt_const hε)
  refine ⟨(Finset.range N).powerset,fun F hF=>?_⟩
  have he : ∃ i : ℕ, i ∈ F ∧ N ≤ i := by
    by_contra h'
    exact hF (Finset.mem_powerset.mpr
      (fun i hi=>Finset.mem_range.mpr (lt_of_not_ge (fun hn=>h' ⟨i,hi,hn⟩))))
  obtain ⟨i,hi,hiN⟩ := he
  rw [maskedDifference_walsh,abs_of_nonneg
    (show 0≤ρ.real (avoids F) from ENNReal.toReal_nonneg)]
  exact ((measureReal_mono (show avoids F ⊆ {s : Cantor | s i=false} from fun _ hz=>hz i hi)).trans_lt
    (hN i hiN)).le

end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.compact_resampling_of_vanishing_omission

namespace InvariantsUniversality.MarkedFreeze.HaarWalsh
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure rawExhaustion_cantor_Borel)
open scoped Classical Topology ENNReal BigOperators InnerProductSpace
noncomputable section

def resamplingCoupling (ρ : Measure Cantor) [IsProbabilityMeasure ρ] : HaarSelfCoupling :=
  ⟨convolutionPair (maskedDifferenceLaw ρ),convolutionPair_fst _,convolutionPair_snd _⟩

theorem resamplingCoupling_carried {P : RawSubmeasure} (ρ : Measure Cantor)
    [IsProbabilityMeasure ρ] (hρ : ∀ᵐ s ∂ρ,P.Exh (support s)) :
    (resamplingCoupling ρ).carried P := by
  have h := convolutionPair_diff_ae (maskedDifferenceLaw ρ) (rawExhaustion_cantor_Borel P)
    (maskedDifference_carried ρ hρ)
  exact h

theorem resamplingCoupling_compact (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    (h : Tendsto (fun n : ℕ=>ρ.real {s : Cantor | s n=false}) atTop (𝓝 0)) :
    IsCompactOperator (resamplingCoupling ρ).markov :=
  compact_resampling_of_vanishing_omission ρ h


end
end InvariantsUniversality.MarkedFreeze.HaarWalsh

#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.resamplingCoupling_carried
#print axioms InvariantsUniversality.MarkedFreeze.HaarWalsh.resamplingCoupling_compact


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor fairHaar)
open Submeasure (RawSubmeasure ExhaustionMass rawExhaustion_cantor_Borel)
open HaarWalsh
open scoped Classical Topology ENNReal BigOperators
noncomputable section

theorem haarCoupling_carried_idealE (C : HaarSelfCoupling) {P : RawSubmeasure}
    (h : C.carried P) : ∀ᵐ p ∂C.law,idealE P p.1 p.2 := by
  have he (p : Cantor×Cantor) : support (differenceTape p)=rawDisagree p.1 p.2 := by
    ext i
    simp [support,differenceTape,rawDisagree]
  exact h.mono (fun p hp=>show P.Exh (rawDisagree p.1 p.2) from he p ▸ hp)

theorem not_choiceC_of_carried_compact (C : HaarSelfCoupling)
    {P : RawSubmeasure} (hP : ¬P.Exh univ) (hc : C.carried P)
    (hK : IsCompactOperator C.markov) : ¬ChoiceC.{0,0} (idealE P) := by
  let : PolishSpace Cantor := PolishSpace.mk
  obtain ⟨H,mH,rH,nH,iH⟩ := exists_invariant_comeager_null hP
  intro h
  obtain ⟨f,mf,hf,hi⟩ := h Cantor (hitField H) (hitField_borel mH)
    (fun x y hp=>hitField_invariant P iH hp)
    (fun x=>not_isMeagre_of_mem_residual (hitField_sections_comeager rH x))
  have hFin (x y : Cantor) (hF : {i | x i≠y i}.Finite) : idealE P x y :=
    (Submeasure.regularize_preserves_exh _ _).mp ((Submeasure.regularize P).exh_finite hF)
  have h' := (markovWith_compact_iff C.law fairHaar fairHaar C.fst C.snd).mp hK
  obtain ⟨j,hj⟩ := invariant_list_ae_common_of_compact hFin C.law C.snd
    (haarCoupling_carried_idealE C hc) h' f (fun n=>(measurable_pi_apply n).comp mf) hi
  exact hitField_of_null_never_contains_common_ae_entry mH nH hf hj

theorem ChoiceC.restriction {P : RawSubmeasure} (e : ℕ↪ℕ) (h : ChoiceC.{0,0} (idealE P)) :
    ChoiceC.{0,0} (idealE (embedMass P e)) := by
  intro Y _ _ _ _ Q mQ iQ hQ
  by_contra hNo
  obtain ⟨B,mB,iB,hB,sB⟩ := choice_obstruction_of_borel_retract mQ iQ hNo
    (restrictTape_continuous e).measurable (extendTape_continuous e).measurable
    (fun _ _ h=>restrictTape_hom P e h) (fun x y h=>(extendTape_exact P e x y).mp h)
    (restrict_extendTape e)
  exact hB (h Y B mB iB (fun x=>(sB x).symm ▸ hQ (restrictTape e x)))

theorem LowDomBlockBank.no_choiceC {M : ExhaustionMass} (B : LowDomBlockBank M) :
    ¬ChoiceC.{0,0} (idealE (realMass_asRaw M)) := by
  obtain ⟨A,mA,ν,D,hν,hD⟩ := B.actual_flat_amplified_masks
  let : MeasurableSpace A := mA
  let : IsProbabilityMeasure ν := hν
  let P := realMass_asRaw M
  have hPos : ¬P.Exh D.carrier := by
    intro h
    exact B.union_positive ((realMass_asRaw_exh M _).mp (hD ▸ h))
  have hinf : D.carrier.Infinite := by
    intro h
    exact hPos ((Submeasure.regularize_preserves_exh P _).mp ((Submeasure.regularize P).exh_finite h))
  obtain ⟨e,he⟩ := exists_enum_pos hinf
  let ρ := ν.map (D.relabelled e)
  let : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  have hρ : ∀ᵐ s ∂ρ,(embedMass P e).Exh (support s) :=
    (ae_map_iff (D.relabelled_borel e).aemeasurable (rawExhaustion_cantor_Borel _)).mpr
      (Eventually.of_forall (D.relabelled_exh e))
  have hOmit : Tendsto (fun n : ℕ=>ρ.real {s : Cantor | s n=false}) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro s hs
      exact Eventually.of_forall fun _=>hs.trans_le ENNReal.toReal_nonneg
    · intro ε hε
      obtain ⟨N,hN⟩ := D.relabelled_small_omission e he (ENNReal.ofReal ε)
        (ENNReal.ofReal_pos.mpr hε)
      refine eventually_atTop.mpr ⟨N,fun i hi=>?_⟩
      have hh := hN i hi
      have hm : MeasurableSet {s : Cantor | s i=false} :=
        measurableSet_eq_fun (measurable_pi_apply i) measurable_const
      rw [measureReal_def,show ρ {s : Cantor | s i=false} =
          ν {a | D.relabelled e a i=false} from Measure.map_apply (D.relabelled_borel e) hm]
      exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hh |>.trans_eq
        (ENNReal.toReal_ofReal hε.le)
  have hR : ¬(embedMass P e).Exh univ := by
    intro h
    apply hPos
    have h' := (embedMass_exh P e _).mp h
    rwa [image_univ,he] at h'
  intro h
  exact not_choiceC_of_carried_compact (resamplingCoupling ρ) hR
    (resamplingCoupling_carried ρ hρ) (resamplingCoupling_compact ρ hOmit) (h.restriction e)

theorem tall_not_choiceC (P : RawSubmeasure) (hP : ¬P.Exh univ)
    (hTall : TallOn P.Exh univ) : ¬ChoiceC.{0,0} (idealE P) := by
  let M := Submeasure.regularize P
  have he : (realMass_asRaw M).Exh=P.Exh := funext fun A=>propext
    ((realMass_asRaw_exh M A).trans (Submeasure.regularize_preserves_exh P A))
  have hRel : idealE (realMass_asRaw M)=idealE P := by unfold idealE; rw [he]
  have hTall' : TallOn M.Exh univ := by
    unfold M
    rw [show (Submeasure.regularize P).Exh=P.Exh from
      funext fun A=>propext (Submeasure.regularize_preserves_exh P A)]
    exact hTall
  have hP' : ¬M.Exh univ := fun h=>hP ((Submeasure.regularize_preserves_exh P _).mp h)
  rw [←hRel]
  rcases positiveTailWeights_or_noLargeDomTail M with hW|hNo
  · obtain ⟨W⟩ := hW
    exact positiveTailWeights_no_choiceC W hTall'
  · obtain ⟨B⟩ := lowDomBlockBank_exists hP' hNo
    exact B.no_choiceC

theorem choiceC_implies_nowhereTall (P : RawSubmeasure) (hC : ChoiceC.{0,0} (idealE P)) :
    NowhereTall P.Exh := by
  intro A hA hTall
  have hAi : A.Infinite := by
    intro h
    exact hA ((Submeasure.regularize_preserves_exh P A).mp ((Submeasure.regularize P).exh_finite h))
  obtain ⟨e,he⟩ := exists_enum_pos hAi
  have hp' : ¬(embedMass P e).Exh univ := by
    intro hp
    apply hA
    have h := (embedMass_exh P e _).mp hp
    rwa [image_univ,he] at h
  exact tall_not_choiceC (embedMass P e) hp' (embedMass_tall P e (he.symm ▸ hTall)) (hC.restriction e)

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.tall_not_choiceC


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open Submeasure (RawSubmeasure)
open RowFiniteChoice
noncomputable section

theorem nowhereTall_infiniteLayers_not_C (P : RawSubmeasure)
    (hN : NowhereTall P.Exh) (hI : (infiniteLayers P).Infinite) :
    ¬ChoiceC.{0,0} (idealE P) := by
  let : PolishSpace Cantor := PolishSpace.mk
  intro hC
  obtain ⟨B⟩ := exists_infiniteLayerBank P hI
  obtain ⟨_,Q,_,mQ,_,iQ,_,hR,_,hNo⟩ := printed_row_two_field_obstruction_2_1_2
  obtain ⟨A,mA,iA,nA,hSect⟩ := choice_obstruction_of_borel_retract
    mQ iQ hNo B.read_continuous.measurable B.fold_continuous.measurable
    (fun _ _ h=>B.read_hom h) (fun _ _ h=>B.fold_hom hN h) B.read_fold
  exact nA (hC Cantor A mA iA (fun x=>by
    rw [hSect]
    exact not_isMeagre_of_mem_residual (hR (B.read x))))

theorem choiceC_implies_FinMod (P : RawSubmeasure) (hProper : ¬P.Exh univ)
    (hC : ChoiceC.{0,0} (idealE P)) : ∃ B : Set ℕ,B.Infinite ∧ FinMod P B := by
  have hN := choiceC_implies_nowhereTall P hC
  have hF : (infiniteLayers P).Finite := by
    by_contra hInf
    exact nowhereTall_infiniteLayers_not_C P hN hInf hC
  exact ⟨essentialCoordinates P,essentialCoordinates_infinite P hProper hN,
    finite_infiniteLayers_finMod P hN hF⟩

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.choiceC_implies_FinMod


namespace InvariantsUniversality.MarkedFreeze.IdealChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open Submeasure (RawSubmeasure)
open AnalyticSolecki (AnalyticNatIdeal)
noncomputable section
universe v

def analyticIdealE (I : AnalyticNatIdeal) (x y : Cantor) : Prop :=
  I.small {i | x i≠y i}

def analyticFinMod (I : AnalyticNatIdeal) : Prop :=
  ∃ B : Set ℕ,B.Infinite ∧ ∀ A : Set ℕ,I.small A ↔ (A∩B).Finite

/-- Exact §9.10.1: every quantified arm of choice, in the original
analytic P-ideal input (not an assumption that it has a Borel code). -/
theorem printed_choice_modulo_ideal_9_10_1 (I : AnalyticNatIdeal)
    (hI : AnalyticSolecki.PIdeal I) :
    (EssentiallyCountable.{0,0} (analyticIdealE I) ↔ analyticFinMod I) ∧
    (ChoiceM.{0,v} (analyticIdealE I) ↔ analyticFinMod I) ∧
    (ChoiceC.{0,v} (analyticIdealE I) ↔ analyticFinMod I) ∧
    (ChoiceK.{0,v} (analyticIdealE I) ↔ NowhereTall I.small) := by
  obtain ⟨P,_,hP⟩ := AnalyticSolecki.rawExhaustion_of_pIdeal I hI
  have hp : ¬P.Exh univ := fun h=>I.proper ((hP _).mpr h)
  have he : I.small=P.Exh := funext fun A=>propext (hP A)
  have hRel : analyticIdealE I=idealE P := by
    funext x y
    exact propext (hP _)
  have hMod : analyticFinMod I = (∃ B : Set ℕ,B.Infinite ∧ FinMod P B) := by
    unfold analyticFinMod FinMod
    rw [he]
  rw [hRel,hMod,he]
  let p := ∃ B : Set ℕ,B.Infinite ∧ FinMod P B
  have hFrom : p→EssentiallyCountable.{0,0} (idealE P) := by
    rintro ⟨B,hB,h⟩
    exact finMod_Borely_essentiallyCountable P hB h
  have hToM : p→ChoiceM.{0,v} (idealE P) := fun h=>
    essentiallyCountable_implies_choiceM (hFrom h)
  have hToC : p→ChoiceC.{0,v} (idealE P) := fun h=>
    essentiallyCountable_implies_choiceC (hFrom h)
  have hFM : ChoiceM.{0,v} (idealE P)→p := fun h=>
    choiceM_implies_FinMod P hp h.zeroUniverse
  have hFC : ChoiceC.{0,v} (idealE P)→p := fun h=>
    choiceC_implies_FinMod P hp h.zeroUniverse
  exact ⟨⟨fun h=>hFM (essentiallyCountable_implies_choiceM h), hFrom⟩,⟨hFM,hToM⟩,
    ⟨hFC,hToC⟩,choiceK_exact_ideal P⟩

end
end InvariantsUniversality.MarkedFreeze.IdealChoice

#print axioms InvariantsUniversality.MarkedFreeze.IdealChoice.printed_choice_modulo_ideal_9_10_1
