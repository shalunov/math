module
public import RelativeBaseOpen14
public import ResidueRelations14

@[expose] public section
noncomputable section
open Set Matrix
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
variable {K : Type} [Field K] [Algebra ℂ K] {n k m : ℕ} {V : Set (Point n)}
  {q : (Point n → ℂ) →ₐ[ℂ] K}

abbrev placeGenerators (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) (Z : Finset (slowField q A)) :
    ((Fin n ⊕ Fin k) ⊕ Z) → slowField q A := Sum.elim (slowValue q A) Subtype.val

abbrev placeRing (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) (Z : Finset (slowField q A)) :=
  Algebra.adjoin (baseAffine q A) (range (placeGenerators q A Z))

def placeSlow (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) (Z : Finset (slowField q A))
    (j : Fin n ⊕ Fin k) : placeRing q A Z :=
  ⟨slowValue q A j,Algebra.subset_adjoin (mem_range_self (f := placeGenerators q A Z) (.inl j))⟩

def placeLin (q : (Point n → ℂ) →ₐ[ℂ] K) (A : Rows k n) (Z : Finset (slowField q A))
    (a : Row n) : placeRing q A Z := ∑ i, (a i : placeRing q A Z) * placeSlow q A Z (.inl i)

theorem placeLin_val (A : Rows k n) (Z : Finset (slowField q A)) (a : Row n) :
    (placeLin q A Z a).val = slowLin q A a := by
  let j := (placeRing q A Z).val
  change j (∑ i, (a i : placeRing q A Z) * placeSlow q A Z (.inl i)) = _
  rw [map_sum j]
  rfl

def ShortRows (m M : ℕ) := {a : Row m // a ≠ 0 ∧ ∀ i, |a i| ≤ (M:ℤ)}

instance (m M : ℕ) : Finite (ShortRows m M) :=
  Finite.of_injective (fun a : ShortRows m M => (fun i : Fin m =>
    (⟨a.val i,abs_le.mp (a.property.2 i)⟩ : Set.Icc (-(M:ℤ)) (M:ℤ))))
    (fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))

theorem placeExtra_mem (A : Rows k n) (Z : Finset (slowField q A)) {v : slowField q A} (h : v ∈ Z) :
    v ∈ placeRing q A Z := Algebra.subset_adjoin (mem_range_self (f := placeGenerators q A Z) (.inr ⟨v,h⟩))

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem placeBase_mem (A : Rows k n) (Z : Finset (slowField q A)) (v : slowRing q A) :
    algebraMap (slowRing q A) (slowField q A) v ∈ placeRing q A Z := by
  let T := (placeRing q A Z).restrictScalars ℂ
  have sub : slowRing q A ≤ T.map (slowField q A).val := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact ⟨slowValue q A j,(placeSlow q A Z j).property,rfl⟩
  obtain ⟨w,hw,eq⟩ := sub v.property
  exact (show w = algebraMap (slowRing q A) (slowField q A) v from Subtype.ext eq) ▸ hw

open scoped IntermediateField.algebraAdjoinAdjoin in
def placeBaseMap (A : Rows k n) (Z : Finset (slowField q A)) : slowRing q A →+* placeRing q A Z :=
  (algebraMap (slowRing q A) (slowField q A)).codRestrict
    (placeRing q A Z).toSubring (placeBase_mem A Z)

end EAC.ResultI.Count.HP.Path.Relative
end
