import IUGregoryActualNamedHCFoundation
import IUGregoryActualCanonicalSharedTypedRawShape

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical

/-- A reading of the accessible raw nodes by genuine physical HC
values. Exactness is both in the raw and in the physical direction,
not merely preservation of membership on already selected pairs. -/
structure PhysicalHCReading {A : Type*} (E : ℕ→ℕ→Bool) where
  raw : A ↪ ℕ
  val : A ↪ HCUniverse.{0}
  raw_exact : ∀ i j, rawMem E j (raw i) ↔ ∃ x, raw x=j ∧ hcMem (val x) (val i)
  physical_exact : ∀ i a, hcMem a (val i) ↔ ∃ x, rawMem E (raw x) (raw i) ∧ val x=a

namespace PhysicalHCReading

variable {A : Type*} {E : ℕ→ℕ→Bool} (M : PhysicalHCReading (A:=A) E)

theorem mem_iff (a b : A) : rawMem E (M.raw a) (M.raw b) ↔ hcMem (M.val a) (M.val b) := by
  refine (M.raw_exact b (M.raw a)).trans ⟨?_,fun h=>⟨a,rfl,h⟩⟩
  rintro ⟨x,hx,h⟩
  exact M.raw.injective hx ▸ h

theorem mem_exists_of_physical {i : A} {x : HCUniverse.{0}} (h : hcMem x (M.val i)) :
    ∃ j, M.val j=x := by
  obtain ⟨j,_,e⟩ := (M.physical_exact i x).mp h
  exact ⟨j,e⟩

theorem raw_mem_singleton {i x : A} (h : M.val i=HCUniverse.singleton (M.val x))
    (j : ℕ) : rawMem E j (M.raw i) ↔ j=M.raw x := by
  refine (M.raw_exact i j).trans ?_
  simp only [h,HCUniverse.mem_singleton,M.val.injective.eq_iff]
  exact ⟨fun ⟨a,ha,e⟩=>e ▸ ha.symm,fun e=>⟨x,e.symm,rfl⟩⟩

theorem raw_mem_unorderedPair {i x y : A}
    (h : M.val i=HCUniverse.unorderedPair (M.val x) (M.val y))
    (j : ℕ) : rawMem E j (M.raw i) ↔ j=M.raw x ∨ j=M.raw y := by
  refine (M.raw_exact i j).trans ?_
  simp only [h,HCUniverse.mem_unorderedPair,M.val.injective.eq_iff]
  constructor
  · rintro ⟨a,ha,e|e⟩
    · exact Or.inl (e ▸ ha.symm)
    · exact Or.inr (e ▸ ha.symm)
  · rintro (e|e)
    · exact ⟨x,e.symm,Or.inl rfl⟩
    · exact ⟨y,e.symm,Or.inr rfl⟩

theorem orderedPair_of_eq {i x y : A}
    (h : M.val i=HCUniverse.orderedPair (M.val x) (M.val y)) :
    ModelsSetPair (rawMem E) (M.raw i) (M.raw x) (M.raw y) := by
  have hs : hcMem (HCUniverse.singleton (M.val x)) (M.val i) := by
    rw [h,HCUniverse.mem_orderedPair]
    exact Or.inl rfl
  have ht : hcMem (HCUniverse.unorderedPair (M.val x) (M.val y)) (M.val i) := by
    rw [h,HCUniverse.mem_orderedPair]
    exact Or.inr rfl
  obtain ⟨s,es⟩ := M.mem_exists_of_physical hs
  obtain ⟨t,et⟩ := M.mem_exists_of_physical ht
  refine ⟨M.raw s,M.raw t,M.raw_mem_singleton es,M.raw_mem_unorderedPair et,fun j=>?_⟩
  refine (M.raw_exact i j).trans ?_
  simp only [h,HCUniverse.mem_orderedPair,← es,← et,M.val.injective.eq_iff]
  constructor
  · rintro ⟨a,ha,e|e⟩
    · exact Or.inl (e ▸ ha.symm)
    · exact Or.inr (e ▸ ha.symm)
  · rintro (e|e)
    · exact ⟨s,e.symm,Or.inl rfl⟩
    · exact ⟨t,e.symm,Or.inr rfl⟩

/-- Both fields of an actual ordered-pair node belong to the true
transitive readout range, including when the fields coincide. -/
theorem decoded_pair_fields {i : A} {x y : HCUniverse.{0}}
    (h : M.val i=HCUniverse.orderedPair x y) :
    ∃ a b, M.val a=x ∧ M.val b=y ∧ ModelsSetPair (rawMem E) (M.raw i) (M.raw a) (M.raw b) := by
  have ht : hcMem (HCUniverse.unorderedPair x y) (M.val i) := by
    rw [h,HCUniverse.mem_orderedPair]
    exact Or.inr rfl
  obtain ⟨t,et⟩ := M.mem_exists_of_physical ht
  have hx : hcMem x (M.val t) := by
    rw [et,HCUniverse.mem_unorderedPair]
    exact Or.inl rfl
  have hy : hcMem y (M.val t) := by
    rw [et,HCUniverse.mem_unorderedPair]
    exact Or.inr rfl
  obtain ⟨a,ea⟩ := M.mem_exists_of_physical hx
  obtain ⟨b,eb⟩ := M.mem_exists_of_physical hy
  exact ⟨a,b,ea,eb,M.orderedPair_of_eq (by rw [ea,eb,h])⟩

end PhysicalHCReading
end InvariantsUniversality.GregoryFragment
