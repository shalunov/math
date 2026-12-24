import IUCompactFibreRankPreservingSplit

open Set Function Filter MeasureTheory Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.CountableNovikov
open PrimeExtension PrimeChain

/-- Left and right children get heap indices 2i+1 and 2i+2. -/
structure FibreHeapState {X : Type*} (f g : BaireTape→X×Cantor)
    (V : ℕ→Set BaireTape) (n : ℕ) where
  banks : List FibreSplitChart
  length : banks.length=2*n+1
  compatibility : ∀ a : CountableRank,∃ x : X,∀ c∈banks,
    c.hits f g (fibreDerivativeStage f (range g) V a.val) x

namespace FibreHeapState

variable {X : Type*} [TopologicalSpace X]
variable {f g : BaireTape→X×Cantor} {V : ℕ→Set BaireTape}

def focus {n : ℕ} (H : FibreHeapState f g V n) : FibreSplitChart :=
  H.banks[n]'(by rw [H.length];omega)

omit [TopologicalSpace X] in
theorem focus_mem {n : ℕ} (H : FibreHeapState f g V n) : H.focus∈H.banks :=
  List.getElem_mem _

theorem next_pair_exists (cf : Continuous f) (dis : Disjoint (range f) (range g))
    (basis : IsTopologicalBasis (range V)) {n : ℕ} (H : FibreHeapState f g V n) :
    ∃ z : FibreSplitChart×FibreSplitChart,H.focus.splits z.1 z.2 (n+1) ∧
      ∀ a : CountableRank,∃ x : X,∀ d∈H.banks++[z.1,z.2],
        d.hits f g (fibreDerivativeStage f (range g) V a.val) x := by
  obtain ⟨l,r,h,all⟩ := fibreSplitChart_split_preserving_all_ranks cf dis basis
    H.banks H.focus H.focus_mem (n+1) H.compatibility
  refine ⟨(l,r),h,fun a=>?_⟩
  obtain ⟨x,hx⟩ := all a
  refine ⟨x,fun d hd=>hx d ?_⟩
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hd ⊢
  tauto

noncomputable def nextPair (cf : Continuous f) (dis : Disjoint (range f) (range g))
    (basis : IsTopologicalBasis (range V)) {n : ℕ} (H : FibreHeapState f g V n) :
    FibreSplitChart×FibreSplitChart := (next_pair_exists cf dis basis H).choose

theorem next_pair_splits (cf : Continuous f) (dis : Disjoint (range f) (range g))
    (basis : IsTopologicalBasis (range V)) {n : ℕ} (H : FibreHeapState f g V n) :
    H.focus.splits (H.nextPair cf dis basis).1 (H.nextPair cf dis basis).2 (n+1) :=
  (next_pair_exists cf dis basis H).choose_spec.1

noncomputable def next (cf : Continuous f) (dis : Disjoint (range f) (range g))
    (basis : IsTopologicalBasis (range V)) {n : ℕ} (H : FibreHeapState f g V n) :
    FibreHeapState f g V (n+1) where
  banks := H.banks++[(H.nextPair cf dis basis).1,(H.nextPair cf dis basis).2]
  length := by rw [List.length_append,H.length];simp;omega
  compatibility := (next_pair_exists cf dis basis H).choose_spec.2

end FibreHeapState

variable {X : Type*}

structure FullFibreHeap {X : Type*} (f g : BaireTape→X×Cantor)
    (V : ℕ→Set BaireTape) where
  nodes : ℕ→FibreSplitChart
  splitting : ∀ i,(nodes i).splits (nodes (2*i+1)) (nodes (2*i+2)) (i+1)
  compatibility : ∀ (a : CountableRank) (N : ℕ),∃ x : X,∀ n≤N,
    (nodes n).hits f g (fibreDerivativeStage f (range g) V a.val) x

theorem full_fibre_heap_of_base [TopologicalSpace X] {f g : BaireTape→X×Cantor}
    (cf : Continuous f) (dis : Disjoint (range f) (range g)) {V : ℕ→Set BaireTape}
    (basis : IsTopologicalBasis (range V)) (H0 : FibreHeapState f g V 0) :
    Nonempty (FullFibreHeap f g V) := by
  let H : (n : ℕ)→FibreHeapState f g V n := Nat.rec H0 (fun _ D=>D.next cf dis basis)
  have Hs (n : ℕ) : H (n+1) = (H n).next cf dis basis := rfl
  have stepPrefix (n : ℕ) : (H n).banks <+: (H (n+1)).banks := by
    rw [Hs]
    exact ⟨_,rfl⟩
  have pre (n m : ℕ) (le : n≤m) : (H n).banks <+: (H m).banks := by
    induction m,le using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ m _ ih => exact ih.trans (stepPrefix m)
  let get (i : ℕ) := (H i).focus
  have getEq (i n : ℕ) (p : i<(H n).banks.length) : get i=(H n).banks[i] := by
    change (H i).focus=(H n).banks[i]
    unfold FibreHeapState.focus
    rcases le_total i n with le|le
    · have hi : i<(H i).banks.length := by rw [(H i).length];omega
      exact (pre i n le).getElem hi
    · exact ((pre n i le).getElem p).symm
  refine ⟨⟨get,?_ ,?_⟩⟩
  · intro i
    have h := (H i).next_pair_splits cf dis basis
    have hL : 2*i+1<(H (i+1)).banks.length := by rw [(H (i+1)).length];omega
    have hR : 2*i+2<(H (i+1)).banks.length := by rw [(H (i+1)).length];omega
    have hl : get (2*i+1)=((H i).nextPair cf dis basis).1 := by
      apply (getEq _ _ hL).trans
      let R := [((H i).nextPair cf dis basis).1,((H i).nextPair cf dis basis).2]
      have le : (H i).banks.length≤2*i+1 := by rw [(H i).length]
      have lt : 2*i+1<((H i).banks++R).length := by
        rw [List.length_append,(H i).length]
        simp [R]
      change ((H i).banks++R)[2*i+1]'lt=_
      simp [(H i).length,R]
    have hr : get (2*i+2)=((H i).nextPair cf dis basis).2 := by
      apply (getEq _ _ hR).trans
      let R := [((H i).nextPair cf dis basis).1,((H i).nextPair cf dis basis).2]
      have le : (H i).banks.length≤2*i+2 := by rw [(H i).length];omega
      have lt : 2*i+2<((H i).banks++R).length := by
        rw [List.length_append,(H i).length]
        simp [R]
      have h := List.getElem_append_right (as:=(H i).banks) (bs:=R) le (h₂:=lt)
      have eq : 2*i+2-(H i).banks.length=1 := by rw [(H i).length];omega
      change ((H i).banks++R)[2*i+2]'lt=_
      simpa [eq,R] using h
    rwa [hl,hr]
  · intro a N
    obtain ⟨x,hx⟩ := (H N).compatibility a
    refine ⟨x,fun n le=>?_⟩
    have p : n<(H N).banks.length := by rw [(H N).length];omega
    rw [getEq _ _ p]
    exact hx _ (List.getElem_mem _)

def primeFibreRoot : FibreSplitChart := ⟨⟨0,Fin.elim0⟩,[],[]⟩

theorem primeFibreRoot_pos_univ (f : BaireTape→X×Cantor) : primeFibreRoot.pos f=Set.univ := by
  ext b
  simp only [FibreSplitChart.pos,primeFibreRoot,mem_inter_iff,mem_preimage,mem_univ,iff_true]
  exact ⟨rfl,Subsingleton.elim _ _⟩

theorem primeFibreRoot_neg_univ (g : BaireTape→X×Cantor) : primeFibreRoot.neg g=Set.univ :=
  primeFibreRoot_pos_univ g

/-- Nonextinction produces the literal nested chart heap, with a common
parameter still registered in every finite stage and at each rank. -/
theorem full_fibre_heap_of_nonextinction [TopologicalSpace X] {f g : BaireTape→X×Cantor}
    (cf : Continuous f) (dis : Disjoint (range f) (range g)) {V : ℕ→Set BaireTape}
    (basis : IsTopologicalBasis (range V))
    (live : ∀ a : CountableRank,(fibreDerivativeStage f (range g) V a.val).Nonempty) :
    Nonempty (FullFibreHeap f g V) := by
  apply full_fibre_heap_of_base cf dis basis
  refine ⟨[primeFibreRoot],rfl,?_⟩
  intro a
  obtain ⟨p,hp⟩ := live (nextCountableRank a)
  change p∈fibreDerivativeStage f (range g) V (Order.succ a.val) at hp
  rw [succ_eq_add_one,fibreDerivativeStage_add_one] at hp
  obtain ⟨_,⟨n,rfl⟩,hn,_⟩ := basis.exists_subset_of_mem_open (mem_univ p) isOpen_univ
  have bad : p∈badFibreOn f (range g) (fibreDerivativeStage f (range g) V a.val) (V n) := by
    rcases mem_iInter.mp hp.2 n with no|yes
    · exact (no hn).elim
    · exact yes
  obtain ⟨⟨x,y⟩,⟨cl,⟨q,eq⟩⟩,e⟩ := bad
  refine ⟨x,fun c hc=>?_⟩
  rw [List.mem_singleton.mp hc]
  refine ⟨q,?_ ,congrArg Prod.fst eq,?_⟩
  · rw [primeFibreRoot_neg_univ]; exact mem_univ _
  · rw [primeFibreRoot_pos_univ,congrArg Prod.snd eq]
    exact closure_mono (preimage_mono (image_mono (inter_subset_inter Subset.rfl (subset_univ _)))) cl

end InvariantsUniversality.CountableNovikov
