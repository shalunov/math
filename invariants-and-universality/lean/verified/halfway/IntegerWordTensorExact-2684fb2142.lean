module
public import BorelCharacterPaletteExact
public import DivisibleMultilinearExtensionExact
public import Mathlib.LinearAlgebra.Multilinear.DFinsupp

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators LevelDivision.Code LevelDivision
open Function Set MeasureTheory LevelDivision LevelDivision.Code
noncomputable section

def integerWordTensor {r : ℕ} {I : Fin r → Type*} {D : Type*} [AddCommGroup D]
    (T : (∀ i, I i) → D) : MultilinearMap ℤ (fun i => I i →₀ ℤ) D :=
  let H := MultilinearMap.dfinsuppFamily (fun z => MultilinearMap.mkPiRing ℤ (Fin r) (T z))
  let t : (Π₀ _ : ((i : Fin r) → I i), D) →+ D := DFinsupp.sumAddHom (fun _ => AddMonoidHom.id D)
  t.toIntLinearMap.compMultilinearMap (H.compLinearMap (fun _ => (finsuppLequivDFinsupp ℤ).toLinearMap))

theorem integerWordTensor_single {r : ℕ} {I : Fin r → Type*} {D : Type*} [AddCommGroup D]
    (T : (∀ i, I i)→D) (j : ∀ i, I i) (a : Fin r → ℤ) :
    integerWordTensor T (fun i => Finsupp.single (j i) (a i)) = (∏ i, a i) • T j := by
  unfold integerWordTensor
  simp only [LinearMap.compMultilinearMap_apply,MultilinearMap.compLinearMap_apply]
  have H : (fun i => (finsuppLequivDFinsupp ℤ).toLinearMap (Finsupp.single (j i) (a i))) =
      fun i => DFinsupp.single (j i) (a i) := by
    funext i
    exact Finsupp.toDFinsupp_single (j i) (a i)
  rw [H,MultilinearMap.dfinsuppFamily_single]
  exact DFinsupp.sumAddHom_single (fun _ : (∀ i, I i) => AddMonoidHom.id D) j ((∏ i, a i) • T j)

theorem integerWordTensor_raw_eval {r : ℕ} {I : Fin r → Type*} {D : Type*} [AddCommGroup D]
    (T : (∀ i, I i)→D) (p : ∀ i, Raw (I i) ℤ) :
    integerWordTensor T (fun i => pack (p i)) =
      ∑ j : (∀ i, Fin (p i).1), (∏ i, ((p i).2 (j i)).2) • T (fun i => ((p i).2 (j i)).1) := by
  simp only [pack]
  rw [(integerWordTensor T).map_sum]
  exact Finset.sum_congr rfl (fun j _ => integerWordTensor_single T _ _)

theorem integerWordTensor_raw_param_measurable {r : ℕ} {I : Fin r → Type} {P D : Type}
    [∀ i, MeasurableSpace (I i)] [MeasurableSpace P] [AddCommGroup D] [MeasurableSpace D]
    (T : P → (∀ i, I i)→D) (hT : Measurable (fun z : P × (∀ i, I i) => T z.1 z.2))
    (ha : Measurable (fun z : D×D => z.1+z.2))
    (hs : Measurable (fun z : ℤ×D => z.1 • z.2)) :
    Measurable (fun p : P × (∀ i, Raw (I i) ℤ) => integerWordTensor (T p.1) (fun i => pack (p.2 i))) := by
  let R := P × (∀ i, Raw (I i) ℤ)
  let c (p : R) (i : Fin r) := (p.2 i).1
  have hc : Measurable c := Measurable.of_eval (fun i => ((measurable_pi_apply i).comp measurable_snd).fst)
  let G (a : Fin r → ℕ) (p : R) := ∑ j : (∀ i, Fin (a i)),
    (∏ i, ((p.2 i).2 (j i)).2) • T p.1 (fun i => ((p.2 i).2 (j i)).1)
  have hG (a : Fin r → ℕ) : Measurable (G a) := by
    let term (j : ∀ i, Fin (a i)) (p : R) :=
      (∏ i, ((p.2 i).2 (j i)).2) • T p.1 (fun i => ((p.2 i).2 (j i)).1)
    have ht (j : ∀ i, Fin (a i)) : Measurable (term j) := by
      have h (i : Fin r) : Measurable (fun p : R => (p.2 i).2 (j i).val) :=
        (rawEntry_measurable _).comp ((measurable_pi_apply i).comp measurable_snd)
      have hm : Measurable (fun p : R => ∏ i, ((p.2 i).2 (j i)).2) :=
        measurable_countable_finset_prod Finset.univ _ (fun i _ => (h i).snd)
      have hlabels : Measurable (fun p : R => fun i => ((p.2 i).2 (j i)).1) :=
        Measurable.of_eval (fun i => (h i).fst)
      exact hs.comp (hm.prodMk (hT.comp (measurable_fst.prodMk hlabels)))
    have hsum (s : Finset (∀ i, Fin (a i))) : Measurable (fun p => ∑ j ∈ s, term j p) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact measurable_const
      | insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact ha.comp ((ht j).prodMk ih)
    exact hsum Finset.univ
  simp_rw [integerWordTensor_raw_eval]
  exact measurable_countable_cases c hc G hG

theorem integerWordTensor_param_measurable {r : ℕ} {I : Fin r → Type} {P D : Type}
    [∀ i, LinearOrder (I i)] [∀ i, Inhabited (I i)] [∀ i, MeasurableSpace (I i)]
    [MeasurableSpace P] [AddCommGroup D] [MeasurableSpace D]
    (T : P → (∀ i, I i)→D) (hT : Measurable (fun z : P × (∀ i, I i) => T z.1 z.2))
    (ha : Measurable (fun z : D×D => z.1+z.2))
    (hs : Measurable (fun z : ℤ×D => z.1 • z.2)) :
    Measurable (fun p : P × (∀ i, (I i →₀ ℤ)) => integerWordTensor (T p.1) p.2) := by
  have hc : Measurable (fun p : P × (∀ i, I i →₀ ℤ) => (p.1,fun i => (canonicalCode (p.2 i)).val)) :=
    measurable_fst.prodMk (Measurable.of_eval (fun i =>
      (measurable_subtype_coe.comp canonicalCode_measurable).comp ((measurable_pi_apply i).comp measurable_snd)))
  simpa only [Function.comp_def,pack_canonicalCode] using
    (integerWordTensor_raw_param_measurable T hT ha hs).comp hc

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.integerWordTensor_param_measurable
