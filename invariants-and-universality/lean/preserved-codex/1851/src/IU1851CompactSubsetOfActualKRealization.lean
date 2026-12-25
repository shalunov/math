import IU1851OmegaVectorCluster
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Finite.Lattice

open Set Filter Function TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

theorem accumulationSet_isClosed (A : Set Cantor) : IsClosed (accumulationSet A) := by
  apply isClosed_of_closure_subset
  intro p hp
  apply accPt_iff_nhds.2
  intro V hV
  obtain ⟨W,hWV,oW,hpW⟩ := mem_nhds_iff.1 hV
  obtain ⟨q,hqW,hqA⟩ := mem_closure_iff.1 hp W oW hpW
  by_cases hqp : q=p
  · subst q
    exact accPt_iff_nhds.1 hqA V hV
  · have hqN : W\{p}∈𝓝 q :=
      (oW.sdiff isClosed_singleton).mem_nhds ⟨hqW,fun hi => hqp (mem_singleton_iff.1 hi)⟩
    obtain ⟨y,hy,_⟩ := accPt_iff_nhds.1 hqA _ hqN
    exact ⟨y,⟨hWV hy.1.1,hy.2⟩,fun he => hy.1.2 (mem_singleton_iff.2 he)⟩

theorem accumulationSet_finite_eq_empty {A : Set Cantor} (hA : A.Finite) :
    accumulationSet A = ∅ := by
  apply eq_empty_iff_forall_notMem.2
  intro p hp
  let V : Set Cantor := (A\{p})ᶜ
  have hpV : p∈V := fun h => h.2 (mem_singleton p)
  have hVN : V∈𝓝 p := ((hA.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds hpV
  obtain ⟨q,hq,hne⟩ := accPt_iff_nhds.1 hp _ hVN
  exact hq.1 ⟨hq.2,fun h => hne (mem_singleton_iff.1 h)⟩

def prefixWord (p : Cantor) (n : ℕ) : Fin n → Bool := fun i => p i.val

theorem prefixWord_eq_of_mem_prefixNeighborhood {p q : Cantor} {n : ℕ}
    (h : q∈prefixNeighborhood p n) : prefixWord q n = prefixWord p n :=
  funext fun k => h k.val k.isLt

/-- Every compact subset of the actual accumulation set K is realized
by the original discrete code. The prefix representatives at each
finite depth are one actual finite net for that same compact set. -/
theorem compactSubsetAccumulation_is_accumulation {N : Type*} {e : N → Cantor}
    (he : IsDiscrete (range e)) {F : Set Cantor} (hF : IsCompact F)
    (hFK : F⊆accumulation e univ) : ∃ A : Set N, accumulation e A=F := by
  classical
  let S (n : ℕ) := (fun p => prefixWord p n) '' F
  have chooseIndex (n : ℕ) (w : S n) : ∃ i : N, prefixWord (e i) n=w.val := by
    obtain ⟨p,hp,hw⟩ := w.property
    have hpK := hFK hp
    have pIn : p∈prefixNeighborhood p n := fun _ _ => rfl
    obtain ⟨y,⟨hy,⟨i,_,rfl⟩⟩,_⟩ := accPt_iff_nhds.1 hpK _
      ((isOpen_prefixNeighborhood p n).mem_nhds pIn)
    exact ⟨i,(prefixWord_eq_of_mem_prefixNeighborhood hy).trans hw⟩
  choose f hf using chooseIndex
  let A : Set N := ⋃ n,range (f n)
  refine ⟨A,Set.Subset.antisymm ?_ ?_⟩
  · intro q hq
    by_contra hn
    obtain ⟨U,hqU,hUF⟩ := exists_finiteCylinder_subset_of_mem_nhds
      (hF.isClosed.isOpen_compl.mem_nhds hn)
    let M := U.sup (fun a => a.1+1)
    let G : Set Cantor := ⋃ n∈{k : ℕ | k<M}, range (fun w : S n => e (f n w))
    have hG : G.Finite := (finite_lt_nat M).biUnion fun n _ => finite_range _
    have hg : finiteCylinder U ∩ (e '' A) ⊆ G := by
      rintro _ ⟨heU,⟨i,hi,rfl⟩⟩
      obtain ⟨n,⟨w,rfl⟩⟩ := mem_iUnion.1 hi
      by_cases hlt : n<M
      · exact mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨hlt,mem_range_self w⟩⟩
      have hMn : M≤n := le_of_not_gt hlt
      obtain ⟨p,hp,hpw⟩ := w.property
      have hWord : prefixWord p n = prefixWord (e (f n w)) n := hpw.trans (hf n w).symm
      have hpU : p∈finiteCylinder U := by
        intro a ha
        have hL : a.1<n := (Nat.lt_succ_self _).trans_le
          ((Finset.le_sup (f := fun a : ℕ×Bool => a.1+1) ha).trans hMn)
        have hEq : p a.1=e (f n w) a.1 := congrFun hWord ⟨a.1,hL⟩
        exact hEq.trans (heU a ha)
      exact False.elim ((hUF hpU) hp)
    let W := finiteCylinder U \ (G\{q})
    have hqW : q∈W := ⟨hqU,fun h => h.2 (mem_singleton q)⟩
    have hW : W∈𝓝 q :=
      ((isClopen_finiteCylinder U).isOpen.sdiff (hG.subset sdiff_subset).isClosed).mem_nhds hqW
    obtain ⟨y,hy,hnq⟩ := accPt_iff_nhds.1 hq W hW
    exact hy.1.2 ⟨hg ⟨hy.1.1,hy.2⟩,fun h => hnq (mem_singleton_iff.1 h)⟩
  · intro p hp
    have hpNo := accumulation_univ_avoids_discrete_range he (hFK hp)
    apply accPt_iff_nhds.2
    intro V hV
    obtain ⟨U,hpU,hUV⟩ := exists_finiteCylinder_subset_of_mem_nhds hV
    let n := U.sup (fun a => a.1+1)
    let w : S n := ⟨prefixWord p n,mem_image_of_mem _ hp⟩
    let i := f n w
    have hWord : prefixWord (e i) n = prefixWord p n := hf n w
    have hiU : e i∈finiteCylinder U := by
      intro a ha
      have hL : a.1<n := (Nat.lt_succ_self _).trans_le
        (Finset.le_sup (f := fun a : ℕ×Bool => a.1+1) ha)
      have hEq : e i a.1=p a.1 := congrFun hWord ⟨a.1,hL⟩
      exact hEq.trans (hpU a ha)
    have hiA : i∈A := mem_iUnion.2 ⟨n,mem_range_self w⟩
    exact ⟨e i,⟨hUV hiU,mem_image_of_mem _ hiA⟩,fun h => hpNo ⟨i,h⟩⟩

#print axioms accumulationSet_isClosed
#print axioms compactSubsetAccumulation_is_accumulation

end InvariantsUniversality.Return.CountableSeparation
