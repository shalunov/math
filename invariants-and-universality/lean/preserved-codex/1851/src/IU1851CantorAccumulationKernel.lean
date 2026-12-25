import Mathlib.Topology.ClusterPt
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Sequences
import Mathlib.Topology.Compactness.Compact
import Mathlib.Logic.Equiv.Finset
import Mathlib.Data.Nat.Pairing

open Set Filter Function TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

abbrev Cantor := ℕ → Bool

def coordCylinder (k : ℕ) (b : Bool) : Set Cantor := {x | x k = b}

theorem isClopen_coordCylinder (k : ℕ) (b : Bool) : IsClopen (coordCylinder k b) :=
  (isClopen_discrete ({b} : Set Bool)).preimage (continuous_apply k)

def finiteCylinder (F : Finset (ℕ × Bool)) : Set Cantor :=
  {x | ∀ a∈F, x a.1 = a.2}

theorem isClopen_finiteCylinder (F : Finset (ℕ × Bool)) : IsClopen (finiteCylinder F) := by
  have e : finiteCylinder F = ⋂ a ∈ F, coordCylinder a.1 a.2 := by
    ext x
    simp only [finiteCylinder,coordCylinder,mem_ofPred_eq,mem_iInter]
  rw [e]
  exact isClopen_biInter_finset fun a _ => isClopen_coordCylinder a.1 a.2

theorem exists_finiteCylinder_subset_of_mem_nhds {p : Cantor} {V : Set Cantor}
    (hV : V∈𝓝 p) : ∃ F : Finset (ℕ × Bool), p∈finiteCylinder F ∧ finiteCylinder F⊆V := by
  classical
  obtain ⟨_,⟨A,J,_hA,rfl⟩,hp,hsub⟩ :=
    (isTopologicalBasis_pi (fun _ : ℕ => isTopologicalBasis_singletons Bool)).mem_nhds_iff.1 hV
  let i : ℕ ↪ ℕ×Bool := ⟨fun k => (k,p k), fun _ _ h => congrArg Prod.fst h⟩
  refine ⟨J.map i,?_,?_⟩
  · intro q hq
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.1 hq
    rfl
  · intro x hx
    apply hsub
    intro k hk
    have hpk : p k∈A k := hp k hk
    have hxk : x k = p k := hx (i k) (Finset.mem_map.2 ⟨k,hk,rfl⟩)
    rw [hxk]
    exact hpk

/-- The ordinary topological derived set, using stock AccPt directly.
This local alias avoids importing the unrelated Peel tactic. -/
def accumulationSet (A : Set Cantor) : Set Cantor := {p | AccPt p (𝓟 A)}

theorem accumulationSet_subset_closure (A : Set Cantor) : accumulationSet A⊆closure A :=
  fun p hp => mem_closure_iff_clusterPt.2 (show AccPt p (𝓟 A) from hp).clusterPt

theorem accumulationSet_mono {A B : Set Cantor} (h : A⊆B) :
    accumulationSet A⊆accumulationSet B :=
  fun p hp => (show AccPt p (𝓟 A) from hp).mono (le_principal_iff.2 (mem_principal.2 h))

theorem closure_eq_union_accumulationSet (A : Set Cantor) :
    closure A = A∪accumulationSet A := by
  ext p
  exact mem_closure_iff_clusterPt.trans clusterPt_principal

abbrev accumulation {N : Type*} (e : N → Cantor) (A : Set N) : Set Cantor :=
  accumulationSet (e '' A)

theorem accumulation_mono {N : Type*} {e : N → Cantor} {A B : Set N} (h : A⊆B) :
    accumulation e A ⊆ accumulation e B :=
  accumulationSet_mono (image_mono h)

theorem accumulation_nonempty_of_infinite {N : Type*} {e : N → Cantor} (he : Injective e)
    {A : Set N} (hA : A.Infinite) : (accumulation e A).Nonempty := by
  obtain ⟨p,hp⟩ := ((infinite_image_iff he.injOn).2 hA).exists_accPt_principal
  exact ⟨p,hp⟩

theorem accumulation_univ_avoids_discrete_range {N : Type*} {e : N → Cantor}
    (he : IsDiscrete (range e)) {p : Cantor} (hp : p∈accumulation e univ) :
    p∉range e := by
  intro hpR
  have hAcc : AccPt p (𝓟 (range e)) := by
    simpa only [accumulation,accumulationSet,mem_ofPred_eq,image_univ] using hp
  exact (neBot_iff.1 hAcc) ((isDiscrete_iff_nhdsNE.1 he) p hpR)

/-- A cluster point can be read by a true infinite subfamily of indices
whose only accumulation point is that same point. -/
theorem exists_infinite_subset_with_exact_accumulation {N : Type*}
    {e : N → Cantor} {A : Set N} {p : Cantor}
    (hp : p∈accumulation e A) (hpR : p∉range e) :
    ∃ B⊆A, B.Infinite ∧ accumulation e B={p} := by
  have hClos : p∈closure (e '' A) := accumulationSet_subset_closure _ hp
  obtain ⟨u,hm,ht⟩ := mem_closure_iff_seq_limit.1 hClos
  choose v hA hv using hm
  let B : Set N := range v
  have hImage : e '' B = range u := by
    ext z
    constructor
    · rintro ⟨_,⟨k,rfl⟩,rfl⟩
      exact ⟨k,(hv k).symm⟩
    · rintro ⟨k,rfl⟩
      exact ⟨v k,mem_range_self k,hv k⟩
  have hInf : B.Infinite := by
    intro hf
    have hFin : (range u).Finite := hImage ▸ hf.image e
    have hP : p∈range u := hFin.isClosed.mem_of_tendsto ht (Eventually.of_forall mem_range_self)
    obtain ⟨k,hk⟩ := hP
    exact hpR ⟨v k,(hv k).trans hk⟩
  refine ⟨B,?_,hInf,?_⟩
  · rintro _ ⟨k,rfl⟩
    exact hA k
  · change accumulationSet (e '' B) = {p}
    rw [hImage]
    apply Set.Subset.antisymm
    · intro q hq
      by_contra hn
      have hne : q≠p := fun h => hn (mem_singleton_iff.2 h)
      obtain ⟨U,V,oU,oV,qU,pV,hd⟩ := t2_separation hne
      obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually_mem (oV.mem_nhds pV))
      let F : Set Cantor := u '' {k : ℕ | k < K}
      have hF : F.Finite := (finite_lt_nat K).image _
      have hqU : q∈U \ (F \ {q}) := ⟨qU,fun h => h.2 (mem_singleton q)⟩
      have hN : U \ (F \ {q}) ∈ 𝓝 q :=
        (oU.sdiff (hF.subset sdiff_subset).isClosed).mem_nhds hqU
      obtain ⟨y,hy,hyn⟩ := accPt_iff_nhds.1 hq _ hN
      obtain ⟨k,hk⟩ := hy.2
      have hLt : k<K := by
        by_contra! hk'
        exact (Set.disjoint_left.1 hd hy.1.1) (hk ▸ hK k hk')
      exact hy.1.2 ⟨⟨k,hLt,hk⟩,fun h => hyn (mem_singleton_iff.1 h)⟩
    · rintro q hq
      have hqp : q=p := mem_singleton_iff.1 hq
      subst q
      apply accPt_iff_nhds.2
      intro U hU
      obtain ⟨k,hk⟩ := (ht.eventually_mem hU).exists
      exact ⟨u k,⟨hk,mem_range_self k⟩,fun h => hpR ⟨v k,(hv k).trans h⟩⟩

theorem accumulation_inter_preimage_of_isOpen {N : Type*} {e : N → Cantor}
    {A : Set N} {V : Set Cantor} (hV : IsOpen V)
    {p : Cantor} (hpV : p∈V) (hp : p∈accumulation e A) :
    p∈accumulation e (A∩e ⁻¹' V) := by
  apply accPt_iff_nhds.2
  intro U hU
  obtain ⟨y,⟨hy,⟨x,hx,rfl⟩⟩,hne⟩ :=
    accPt_iff_nhds.1 hp _ (inter_mem hU (hV.mem_nhds hpV))
  exact ⟨e x,⟨hy.1,⟨x,⟨hx,hy.2⟩,rfl⟩⟩,hne⟩

#print axioms exists_finiteCylinder_subset_of_mem_nhds
#print axioms exists_infinite_subset_with_exact_accumulation
#print axioms accumulation_inter_preimage_of_isOpen

end InvariantsUniversality.Return.CountableSeparation
