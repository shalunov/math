import IU1851OriginalFrechetCantorRepresentation

open Set Filter Function
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

def BoundedOn {N : Type*} (j : N → ℕ) (A : Set N) : Prop :=
  ∃ k : ℕ, ∀ x∈A, j x ≤ k

def AdmissibleOmegaVector {N : Type*} (I : PrintedIdeal N) (j : N → ℕ) : Prop :=
  ∀ A∈I.carrier, BoundedOn j A

def OmegaWitnessFamily {N : Type*} (I : PrintedIdeal N) (J : Set (N→ℕ)) : Prop :=
  J.Nonempty ∧ (∀ j∈J, AdmissibleOmegaVector I j) ∧
    ∀ U∉I.carrier, ∃ j∈J, ¬ BoundedOn j U

/-- At the actual height omega a positive set is detected by the
unbounded values of a vector; the outside values are zero. -/
theorem omegaBoundTest_iff_mem_of_frechet {N : Type*} (I : PrintedIdeal N)
    (hF : IsFrechet I) (U : Set N) :
    (∀ j, AdmissibleOmegaVector I j → BoundedOn j U) ↔ U∈I.carrier := by
  classical
  constructor
  · intro h
    by_contra hn
    obtain ⟨B,hBU,hBO,hBI⟩ := exists_infinite_orthogonal_subset I hF hn
    let g : ℕ ↪ B := hBI.natEmbedding B
    let f : ℕ ↪ N := g.trans (Embedding.subtype (fun x => x∈B))
    let j (x : N) : ℕ := if hx : x∈range f then Classical.choose hx else 0
    have hj (n : ℕ) : j (f n) = n := by
      have hn : f n∈range f := mem_range_self n
      unfold j
      rw [dite_eq_left hn]
      exact f.injective (Classical.choose_spec hn)
    have hAdm : AdmissibleOmegaVector I j := by
      intro A hAI
      have hf : ((A∩B) : Set N).Finite := hBO A hAI
      obtain ⟨k,hk⟩ := (hf.image j).bddAbove
      refine ⟨k,fun x hx => ?_⟩
      by_cases hxR : x∈range f
      · apply hk
        refine ⟨x,⟨hx,?_⟩,rfl⟩
        obtain ⟨n,rfl⟩ := hxR
        exact (g n).property
      · simp only [j,dite_eq_right hxR,zero_le]
    obtain ⟨k,hk⟩ := h j hAdm
    have hh := hk (f (k+1)) (hBU (g (k+1)).property)
    rw [hj] at hh
    exact Nat.not_succ_le_self k hh
  · exact fun h j hj => hj U h

def vectorTail {N : Type*} (j : N → ℕ) (n : ℕ) : Set N := {i | n≤j i}

def vectorCluster {N : Type*} (e : N → Cantor) (j : N → ℕ) (U : Set N) : Set Cantor :=
  ⋂ n, closure (e '' (U∩vectorTail j n))

theorem vectorCluster_isCompact {N : Type*} (e : N → Cantor) (j : N → ℕ) (U : Set N) :
    IsCompact (vectorCluster e j U) :=
  (isClosed_iInter fun _ => isClosed_closure).isCompact

/-- An actual discrete code point cannot be a cluster of tails of
ever higher vector values. The sector excludes that very index. -/
theorem vectorCluster_avoids_range {N : Type*} {e : N → Cantor}
    (he : Injective e) (hd : IsDiscrete (range e)) {j : N → ℕ} {U : Set N}
    {p : Cantor} (hp : p∈vectorCluster e j U) : p∉range e := by
  rintro ⟨i,rfl⟩
  obtain ⟨V,oV,hV⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hd (e i) (mem_range_self i)
  have hiV : e i∈V := by
    have h : e i∈V∩range e := hV.symm ▸ mem_singleton (e i)
    exact h.1
  have hpT : e i∈closure (e '' (U∩vectorTail j (j i+1))) :=
    mem_iInter.1 hp (j i+1)
  obtain ⟨_,hxV,⟨a,ha,rfl⟩⟩ := mem_closure_iff.1 hpT V oV hiV
  have hx : e a∈V∩range e := ⟨hxV,mem_range_self a⟩
  have hEq : a=i := he (mem_singleton_iff.1 (hV ▸ hx))
  exact Nat.not_succ_le_self (j i) (hEq ▸ ha.2)

theorem vectorCluster_subset_accumulation {N : Type*} {e : N → Cantor}
    (he : Injective e) (hd : IsDiscrete (range e)) {j : N → ℕ} {U : Set N} :
    vectorCluster e j U ⊆ accumulation e U := by
  intro p hp
  have hC : p∈closure (e '' U) :=
    (closure_mono (image_mono inter_subset_left)) (mem_iInter.1 hp 0)
  have hpNo := vectorCluster_avoids_range he hd hp
  rw [closure_eq_union_accumulationSet] at hC
  exact hC.resolve_left (fun ⟨i,_,hi⟩ => hpNo ⟨i,hi⟩)

theorem vectorCluster_nonempty_of_unbounded {N : Type*} {e : N → Cantor}
    {j : N → ℕ} {U : Set N} (hu : ¬ BoundedOn j U) :
    (vectorCluster e j U).Nonempty := by
  classical
  let F (n : ℕ) := closure (e '' (U∩vectorTail j n))
  have hIn (n : ℕ) : (F n).Nonempty := by
    by_contra hz
    apply hu
    refine ⟨n,fun i hi => le_of_not_gt (fun h => hz ?_)⟩
    exact ⟨e i,subset_closure (mem_image_of_mem e ⟨hi,h.le⟩)⟩
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F ?_ hIn
    isClosed_closure.isCompact (fun _ => isClosed_closure)
  intro n
  exact closure_mono (image_mono (fun _ hx => ⟨hx.1,(Nat.le_succ n).trans hx.2⟩))

def prefixNeighborhood (p : Cantor) (n : ℕ) : Set Cantor := {q | ∀ k<n, q k=p k}

theorem isOpen_prefixNeighborhood (p : Cantor) (n : ℕ) : IsOpen (prefixNeighborhood p n) := by
  classical
  let i : ℕ ↪ ℕ×Bool := ⟨fun k => (k,p k),fun _ _ h => congrArg Prod.fst h⟩
  have e : prefixNeighborhood p n = finiteCylinder ((Finset.range n).map i) := by
    ext q
    constructor
    · intro h a ha
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.1 ha
      exact h k (Finset.mem_range.1 hk)
    · intro h k hk
      exact h (i k) (Finset.mem_map.2 ⟨k,Finset.mem_range.2 hk,rfl⟩)
  rw [e]
  exact (isClopen_finiteCylinder _).isOpen

theorem tendsto_of_mem_prefixNeighborhood {p : Cantor} {u : ℕ → Cantor}
    (h : ∀ n, u n∈prefixNeighborhood p n) : Tendsto u atTop (𝓝 p) := by
  apply tendsto_iff_forall_eventually_mem.2
  intro U hU
  obtain ⟨F,hp,hF⟩ := exists_finiteCylinder_subset_of_mem_nhds hU
  let K := F.sup (fun a => a.1+1)
  apply eventually_atTop.2
  refine ⟨K,fun n hn => hF ?_⟩
  intro a ha
  have hlt : a.1<n := (Nat.lt_succ_self _).trans_le
    ((Finset.le_sup (f := fun a : ℕ×Bool => a.1+1) ha).trans hn)
  exact (h n a.1 hlt).trans (hp a ha)

/-- The closed tail cluster of an admissible vector is a compact
subset of the genuinely opposite half of the original representation. -/
theorem admissible_vectorCluster_subset_P {N : Type*} {I : PrintedIdeal N}
    (R : CantorRepresentation I) {j : N → ℕ} (hAdm : AdmissibleOmegaVector I j) :
    vectorCluster R.e j univ ⊆ R.P := by
  classical
  intro p hp
  have hpK := vectorCluster_subset_accumulation R.injective R.discrete hp
  have hpUnion : p∈R.H ∨ p∈R.P := show p∈R.H∪R.P from R.full.symm ▸ hpK
  refine hpUnion.resolve_left ?_
  intro hpH
  have chooseIndex (n : ℕ) : ∃ i : N, n≤j i ∧ R.e i∈prefixNeighborhood p n := by
    have hpCl := mem_iInter.1 hp n
    obtain ⟨_,hN,⟨i,hi,rfl⟩⟩ := mem_closure_iff.1 hpCl (prefixNeighborhood p n)
      (isOpen_prefixNeighborhood p n) (fun _ _ => rfl)
    exact ⟨i,hi.2,hN⟩
  choose f hf hPrefix using chooseIndex
  have hLim : Tendsto (fun k => R.e (f k)) atTop (𝓝 p) :=
    tendsto_of_mem_prefixNeighborhood hPrefix
  have hpNo := vectorCluster_avoids_range R.injective R.discrete hp
  have hAcc : p∈accumulation R.e (range f) := by
    apply accPt_iff_nhds.2
    intro V hV
    obtain ⟨k,hk⟩ := (hLim.eventually_mem hV).exists
    exact ⟨R.e (f k),⟨hk,⟨f k,mem_range_self k,rfl⟩⟩,fun heq => hpNo ⟨f k,heq⟩⟩
  obtain ⟨A,hAF,hAInf,hAP⟩ := exists_infinite_subset_with_exact_accumulation hAcc hpNo
  have hA : A∈I.carrier := (R.ideal_iff A).2 (by
    rw [hAP]
    exact singleton_subset_iff.2 hpH)
  obtain ⟨K,hK⟩ := hAdm A hA
  apply hAInf
  refine ((finite_le_nat K).image f).subset ?_
  intro a ha
  obtain ⟨k,rfl⟩ := hAF ha
  exact ⟨k,(hf k).trans (hK _ ha),rfl⟩

#print axioms omegaBoundTest_iff_mem_of_frechet
#print axioms vectorCluster_nonempty_of_unbounded
#print axioms admissible_vectorCluster_subset_P

end InvariantsUniversality.Return.CountableSeparation
