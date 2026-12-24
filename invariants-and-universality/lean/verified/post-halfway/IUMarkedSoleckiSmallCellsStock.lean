import IUMarkedSoleckiFinitePatternStock

namespace InvariantsUniversality.MarkedFreeze.Solecki
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section

def project (S : Set ℕ) (x : Cantor) : S→Bool := fun i=>x i.val

def Small (I : BorelNatIdeal) (A : Set Cantor) : Prop :=
  ∃ S : Set ℕ,I.small S ∧ IsMeagre (project S '' A)

structure SmallWitness (I : BorelNatIdeal) (A : Set Cantor) where
  S : Set ℕ
  ideal : I.small S
  tests : ℕ→Set (S→Bool)
  open_test : ∀ n,IsOpen (tests n)
  dense_test : ∀ n,Dense (tests n)
  decreasing : Antitone tests
  avoid : Disjoint (project S '' A) (⋂ n,tests n)

theorem smallWitness_exists (I : BorelNatIdeal) {A : Set Cantor} (h : Small I A) :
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

variable {I : BorelNatIdeal} {A : ℕ→Set Cantor} (W : ∀ n,SmallWitness I (A n))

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
end InvariantsUniversality.MarkedFreeze.Solecki

#print axioms InvariantsUniversality.MarkedFreeze.Solecki.smallWitness_exists
#print axioms InvariantsUniversality.MarkedFreeze.Solecki.cells_disjoint
