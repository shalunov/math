import IUMarkedPositiveIdealTypesStock
import IUMarkedSingletonBandDichotomyStock

namespace InvariantsUniversality.MarkedFreeze
open Set Function
open scoped Classical
noncomputable section

def RowFiber (f : ℕ→ℕ) (a : ℕ) : Set ℕ := f ⁻¹' {a}

def InfiniteRows (f : ℕ→ℕ) : Set ℕ := {a | (RowFiber f a).Infinite}

def ActiveRows (f : ℕ→ℕ) : Set ℕ := f ⁻¹' InfiniteRows f

theorem exists_nat_equiv_of_subset_infinite {A : Set ℕ} (hA : A.Infinite) :
    Nonempty (ℕ≃A) := by
  let : Infinite A := hA.to_subtype
  exact Cardinal.eq.mp (le_antisymm (Cardinal.mk_le_of_injective (Infinite.natEmbedding A).injective)
    (Cardinal.mk_le_of_injective (show Injective (Subtype.val : A→ℕ) from Subtype.val_injective)))

theorem fiber_finite_iff_active_inter_finite (f : ℕ→ℕ) (hJ : (InfiniteRows f).Finite)
    (D : Set ℕ) :
    (∀ n,{i | i∈D ∧ f i=n}.Finite) ↔ (D∩ActiveRows f).Finite := by
  constructor
  · intro h
    refine (hJ.biUnion (fun n _=>h n)).subset ?_
    rintro i ⟨hi,ha⟩
    exact mem_iUnion.mpr ⟨f i,mem_iUnion.mpr ⟨ha,hi,rfl⟩⟩
  · intro h n
    by_cases hn : n∈InfiniteRows f
    · exact h.subset fun i hi=>⟨hi.1,show f i∈InfiniteRows f from hi.2.symm ▸ hn⟩
    · exact ((not_infinite.mp hn).subset (fun i hi=>hi.2) : {i | i∈D ∧ f i=n}.Finite)

theorem finite_active_branch (I : BorelNatIdeal) (f : ℕ→ℕ)
    (hI : ∀ D : Set ℕ,I.small D ↔ ∀ n,{i | i∈D ∧ f i=n}.Finite)
    (hJ : (InfiniteRows f).Finite) :
    IsFinIdeal I ∨ IsFinPlusFullIdeal I := by
  let A := ActiveRows f
  have hSmall (D : Set ℕ) : I.small D ↔ (D∩A).Finite :=
    (hI D).trans (fiber_finite_iff_active_inter_finite f hJ D)
  have hA : A.Infinite := by
    intro h
    exact I.proper ((hSmall univ).mpr (by simpa using h))
  by_cases hC : Aᶜ.Finite
  · apply Or.inl
    intro D
    rw [hSmall D]
    refine ⟨fun h=> (h.union hC).subset ?_,fun h=>h.subset inter_subset_left⟩
    intro i hi
    by_cases ha : i∈A
    · exact Or.inl ⟨hi,ha⟩
    · exact Or.inr ha
  · apply Or.inr
    obtain ⟨u⟩ := exists_nat_equiv_of_subset_infinite hA
    obtain ⟨v⟩ := exists_nat_equiv_of_subset_infinite hC
    let e : ℕ⊕ℕ ≃ ℕ := (Equiv.sumCongr u v).trans (Equiv.sumCompl (·∈A))
    refine ⟨e,fun D=>?_⟩
    have he : (fun i : ℕ=>e (.inl i)) '' {i | e (.inl i)∈D}=D∩A := by
      ext a
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨hi,(u i).property⟩
      · rintro ⟨ha,hA⟩
        obtain ⟨i,hi⟩ := u.surjective ⟨a,hA⟩
        have heq : e (.inl i)=a := congrArg Subtype.val hi
        exact ⟨i,(show e (.inl i)∈D from heq.symm ▸ ha),heq⟩
    rw [hSmall D,←he]
    exact Set.finite_image_iff (fun _ _ _ _ h=>Sum.inl.inj (e.injective h))

def pointRetiling (f : ℕ→ℕ) (put : ↑((ActiveRows f)ᶜ : Set ℕ)→InfiniteRows f) (i : ℕ) :
    InfiniteRows f :=
  if h : i∈ActiveRows f then ⟨f i,h⟩ else put ⟨i,h⟩

theorem retiled_fiber_contains (f : ℕ→ℕ) (put : ↑((ActiveRows f)ᶜ : Set ℕ)→InfiniteRows f)
    (a : InfiniteRows f) :
    RowFiber f a.val ⊆ {i | pointRetiling f put i=a} := by
  intro i hi
  change f i=a.val at hi
  have ha : i∈ActiveRows f := show f i∈InfiniteRows f from hi.symm ▸ a.property
  change pointRetiling f put i=a
  rw [pointRetiling,dite_eq_left ha]
  exact Subtype.ext hi

theorem finite_on_retiling_iff (f : ℕ→ℕ) {put : ↑((ActiveRows f)ᶜ : Set ℕ)→InfiniteRows f}
    (hPut : Injective put) (D : Set ℕ) :
    (∀ n,{i | i∈D ∧ f i=n}.Finite) ↔
      ∀ a : InfiniteRows f,{i | i∈D ∧ pointRetiling f put i=a}.Finite := by
  constructor
  · intro h a
    have hp : {i | ∃ hi : i∉ActiveRows f,put ⟨i,hi⟩=a}.Subsingleton := by
      rintro i ⟨hi,hi'⟩ j ⟨hj,hj'⟩
      exact congrArg Subtype.val (hPut (hi'.trans hj'.symm))
    refine ((h a.val).union hp.finite).subset ?_
    rintro i ⟨hi,he⟩
    by_cases ha : i∈ActiveRows f
    · have hh : f i=a.val := by simpa [pointRetiling,ha] using congrArg Subtype.val he
      exact Or.inl ⟨hi,hh⟩
    · exact Or.inr ⟨ha,by simpa [pointRetiling,ha] using he⟩
  · intro h n
    by_cases hn : n∈InfiniteRows f
    · exact (h ⟨n,hn⟩).subset fun i hi=>⟨hi.1,retiled_fiber_contains f put ⟨n,hn⟩ hi.2⟩
    · exact (not_infinite.mp hn).subset fun i hi=>hi.2

theorem infinite_active_branch (I : BorelNatIdeal) (f : ℕ→ℕ)
    (hI : ∀ D : Set ℕ,I.small D ↔ ∀ n,{i | i∈D ∧ f i=n}.Finite)
    (hJ : (InfiniteRows f).Infinite) : IsJThreeIdeal I := by
  obtain ⟨u⟩ := exists_nat_equiv_of_subset_infinite hJ
  let put (i : ↑((ActiveRows f)ᶜ : Set ℕ)) : InfiniteRows f := u i.val
  have hp : Injective put := fun a b h=>Subtype.ext (u.injective h)
  let row := pointRetiling f put
  have hinf (n : InfiniteRows f) : {i | row i=n}.Infinite :=
    n.property.mono (retiled_fiber_contains f put n)
  let v (n : InfiniteRows f) : ℕ≃{i | row i=n} := (exists_nat_equiv_of_subset_infinite (hinf n)).some
  let e : ℕ×ℕ ≃ ℕ := (Equiv.sigmaEquivProd ℕ ℕ).symm.trans
    ((Equiv.sigmaCongrRight (fun r : ℕ=>v (u r))).trans
      ((Equiv.sigmaCongrLeft u).trans (Equiv.sigmaFiberEquiv row)))
  refine ⟨e,fun D=>?_⟩
  have he (n : ℕ) :
      {i | i∈D ∧ row i=u n} =
      (fun i=> e (n,i)) '' {i | e (n,i)∈D} := by
    ext a
    constructor
    · rintro ⟨ha,hn⟩
      obtain ⟨i,hi⟩ := (v (u n)).surjective ⟨a,hn⟩
      have hv : e (n,i)=a := congrArg Subtype.val hi
      exact ⟨i,(show e (n,i)∈D from hv.symm ▸ ha),hv⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨hi,((v (u n)) i).property⟩
  rw [hI D,finite_on_retiling_iff f hp D]
  constructor
  · intro h n
    have hn := h (u n)
    rw [he] at hn
    exact hn.of_finite_image (fun i _ j _ h=>congrArg Prod.snd (e.injective h))
  · intro h a
    obtain ⟨n,rfl⟩ := u.surjective a
    rw [he n]
    exact (h n).image _

theorem band_ideals_three_types (I : BorelNatIdeal) (f : ℕ→ℕ)
    (hI : ∀ D : Set ℕ,I.small D ↔ ∀ n,{i | i∈D ∧ f i=n}.Finite) :
    IsFinIdeal I ∨ IsFinPlusFullIdeal I ∨ IsJThreeIdeal I := by
  by_cases h : (InfiniteRows f).Finite
  · exact (finite_active_branch I f hI h).elim Or.inl (fun h=>Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (infinite_active_branch I f hI h))

theorem nonstandard_exhausted_ideal_has_nonexhausting_singleton_tail
    (I : BorelNatIdeal) (M : Submeasure.ExhaustionMass)
    (hI : ∀ S,I.small S ↔ M.Exh S)
    (h : ¬(IsFinIdeal I ∨ IsFinPlusFullIdeal I ∨ IsJThreeIdeal I)) :
    ∃ S,Submeasure.SingletonTailSmall M S ∧ ¬I.small S := by
  rcases Submeasure.exhaustion_mask_dichotomy M with H|H
  · obtain ⟨S,hS,hE⟩ := H
    exact ⟨S,hS,fun hI'=>hE ((hI S).mp hI')⟩
  · exact (h (band_ideals_three_types I (Submeasure.singletonLevel M)
      (fun S=>(hI S).trans (H S)))).elim

end
end InvariantsUniversality.MarkedFreeze

#print axioms InvariantsUniversality.MarkedFreeze.band_ideals_three_types
#print axioms InvariantsUniversality.MarkedFreeze.nonstandard_exhausted_ideal_has_nonexhausting_singleton_tail
