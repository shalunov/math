module
public import JointGroupsGlobalAlternationMultiExact
public import JointGroupsPureExtensionExact

@[expose] public section
open scoped Classical BigOperators
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev TensorWords (A : Type u) (r : ℕ) := (Fin r → A) →₀ ℤ

def tensorWord {A : Type u} {r : ℕ} (x : Fin r → A) : TensorWords A r :=
  Finsupp.single x 1

def tensorRelations (A : Type u) [AddCommGroup A] (r : ℕ) : Set (TensorWords A r) :=
  {p | (∃ (x : Fin r → A) (i : Fin r) (a b : A),
      p = tensorWord (Function.update x i (a+b)) -
        (tensorWord (Function.update x i a) + tensorWord (Function.update x i b))) ∨
    ∃ (x : Fin r → A) (i : Fin r) (z : ℤ) (a : A),
      p = tensorWord (Function.update x i (z • a)) - z • tensorWord (Function.update x i a)}

def repeatedRelations (A : Type u) (r : ℕ) : Set (TensorWords A r) :=
  {p | ∃ (x : Fin r → A) (i j : Fin r), i ≠ j ∧ x i = x j ∧ p = tensorWord x}

def tensorIdeal (A : Type u) [AddCommGroup A] (r : ℕ) :=
  AddSubgroup.closure (tensorRelations A r)

def exteriorIdeal (A : Type u) [AddCommGroup A] (r : ℕ) :=
  AddSubgroup.closure (tensorRelations A r ∪ repeatedRelations A r)

abbrev MultiTensorPower (A : Type u) [AddCommGroup A] (r : ℕ) := TensorWords A r ⧸ tensorIdeal A r
abbrev ExteriorPowerCode (A : Type u) [AddCommGroup A] (r : ℕ) := TensorWords A r ⧸ exteriorIdeal A r

theorem tensorIdeal_le_exteriorIdeal {A : Type u} [AddCommGroup A] {r : ℕ} :
    tensorIdeal A r ≤ exteriorIdeal A r :=
  AddSubgroup.closure_mono Set.subset_union_left

def tensorQuotientBasis {A : Type u} [AddCommGroup A] {r : ℕ}
    (N : AddSubgroup (TensorWords A r)) (hN : tensorRelations A r ⊆ N) :
    MultilinearMap ℤ (fun _ : Fin r => A) (TensorWords A r ⧸ N) :=
  let q := QuotientAddGroup.mk' N
  MultilinearMap.mk' (fun x => q (tensorWord x))
    (fun x i a b => sub_eq_zero.mp (by
      rw [← map_add,← map_sub]
      exact (QuotientAddGroup.eq_zero_iff _).mpr (hN (Or.inl ⟨x,i,a,b,rfl⟩))))
    (fun x i z a => sub_eq_zero.mp (by
      rw [← map_zsmul,← map_sub]
      exact (QuotientAddGroup.eq_zero_iff _).mpr (hN (Or.inr ⟨x,i,z,a,rfl⟩))))

def universalMultiTensor {A : Type u} [AddCommGroup A] {r : ℕ} :
    MultilinearMap ℤ (fun _ : Fin r => A) (MultiTensorPower A r) :=
  tensorQuotientBasis (tensorIdeal A r) AddSubgroup.subset_closure

def universalExterior {A : Type u} [AddCommGroup A] {r : ℕ} :
    A [⋀^Fin r]→ₗ[ℤ] ExteriorPowerCode A r where
  toMultilinearMap := tensorQuotientBasis (exteriorIdeal A r)
    (fun _ h => AddSubgroup.subset_closure (Or.inl h))
  map_eq_zero_of_eq' x i j h hne :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Or.inr ⟨x,i,j,hne,h,rfl⟩))

theorem universalMultiTensor_word {A : Type u} [AddCommGroup A] {r : ℕ} (x : Fin r → A) :
    universalMultiTensor x = QuotientAddGroup.mk' (tensorIdeal A r) (tensorWord x) :=
  rfl

theorem universalExterior_word {A : Type u} [AddCommGroup A] {r : ℕ} (x : Fin r → A) :
    universalExterior x = QuotientAddGroup.mk' (exteriorIdeal A r) (tensorWord x) :=
  rfl

theorem tensorWords_hom_ext {A D : Type u} [AddCommGroup D] {r : ℕ} {f g : TensorWords A r →+ D}
    (h : ∀ x, f (tensorWord x) = g (tensorWord x)) : f = g := by
  apply Finsupp.addHom_ext
  intro x z
  have hz : Finsupp.single x z = z • tensorWord x := by
    rw [tensorWord,Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [hz,map_zsmul,map_zsmul,h]

theorem tensorQuotient_hom_ext {A D : Type u} [AddCommGroup D] {r : ℕ}
    (N : AddSubgroup (TensorWords A r)) {f g : (TensorWords A r ⧸ N) →+ D}
    (h : ∀ x, f (QuotientAddGroup.mk' N (tensorWord x)) = g (QuotientAddGroup.mk' N (tensorWord x))) :
    f = g := by
  have H : f.comp (QuotientAddGroup.mk' N) = g.comp (QuotientAddGroup.mk' N) :=
    tensorWords_hom_ext h
  apply AddMonoidHom.ext
  intro z
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective N z
  exact DFunLike.congr_fun H w

section TensorLift
variable {A D : Type u} [AddCommGroup A] [AddCommGroup D] {r : ℕ}

abbrev tensorWordEvaluator (t : MultilinearMap ℤ (fun _ : Fin r => A) D) : TensorWords A r →+ D :=
  evaluateCoefficientHom t

theorem tensorWordEvaluator_word (t : MultilinearMap ℤ (fun _ : Fin r => A) D)
    (x : Fin r → A) : tensorWordEvaluator t (tensorWord x) = t x :=
  evaluateCoefficientHom_single t x

theorem tensorWordEvaluator_relations (t : MultilinearMap ℤ (fun _ : Fin r => A) D) :
    tensorRelations A r ⊆ (tensorWordEvaluator t).ker := by
  intro w hw
  change tensorWordEvaluator t w = 0
  rcases hw with ⟨x,i,a,b,rfl⟩ | ⟨x,i,z,a,rfl⟩
  · rw [map_sub,map_add,tensorWordEvaluator_word,tensorWordEvaluator_word,tensorWordEvaluator_word,
      t.map_update_add,sub_self]
  · rw [map_sub,map_zsmul,tensorWordEvaluator_word,tensorWordEvaluator_word,t.map_update_smul,sub_self]

def liftMultiTensor (t : MultilinearMap ℤ (fun _ : Fin r => A) D) : MultiTensorPower A r →+ D :=
  QuotientAddGroup.lift (tensorIdeal A r) (tensorWordEvaluator t)
    ((AddSubgroup.closure_le _).mpr (tensorWordEvaluator_relations t))

def liftExterior (t : A [⋀^Fin r]→ₗ[ℤ] D) : ExteriorPowerCode A r →+ D :=
  QuotientAddGroup.lift (exteriorIdeal A r) (tensorWordEvaluator t.toMultilinearMap)
    ((AddSubgroup.closure_le _).mpr (by
      intro w h
      rcases h with h | ⟨x,i,j,hne,he,rfl⟩
      · exact tensorWordEvaluator_relations t.toMultilinearMap h
      · change tensorWordEvaluator t.toMultilinearMap (tensorWord x) = 0
        rw [tensorWordEvaluator_word]
        exact t.map_eq_zero_of_eq x he hne))

theorem liftMultiTensor_on (t : MultilinearMap ℤ (fun _ : Fin r => A) D) (x : Fin r → A) :
    liftMultiTensor t (universalMultiTensor x) = t x := by
  rw [universalMultiTensor_word]
  change tensorWordEvaluator t (tensorWord x) = _
  exact tensorWordEvaluator_word t x

theorem liftExterior_on (t : A [⋀^Fin r]→ₗ[ℤ] D) (x : Fin r → A) :
    liftExterior t (universalExterior x) = t x := by
  rw [universalExterior_word]
  change tensorWordEvaluator t.toMultilinearMap (tensorWord x) = _
  exact tensorWordEvaluator_word t.toMultilinearMap x

theorem multiTensor_universal_property (t : MultilinearMap ℤ (fun _ : Fin r => A) D) :
    ∃! f : MultiTensorPower A r →+ D, ∀ x, f (universalMultiTensor x) = t x := by
  refine ⟨liftMultiTensor t,liftMultiTensor_on t,fun f hf => ?_⟩
  apply tensorQuotient_hom_ext
  exact fun x => (hf x).trans (liftMultiTensor_on t x).symm

theorem exterior_universal_property (t : A [⋀^Fin r]→ₗ[ℤ] D) :
    ∃! f : ExteriorPowerCode A r →+ D, ∀ x, f (universalExterior x) = t x := by
  refine ⟨liftExterior t,liftExterior_on t,fun f hf => ?_⟩
  apply tensorQuotient_hom_ext
  exact fun x => (hf x).trans (liftExterior_on t x).symm
end TensorLift

#print axioms multiTensor_universal_property
#print axioms exterior_universal_property
end
end IU.Root.Ch17.JointGroups
