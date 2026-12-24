module
public import FiniteBorelPaletteReaderExact
public import LevelDivisionBorelFiniteSumExact
public import Mathlib.LinearAlgebra.Multilinear.DFinsupp

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators LevelDivision.Code Cardinal
open MeasureTheory Function Set KunenBorel Cardinal
open LevelDivision LevelDivision.Code
noncomputable section

def RationalMultilinearLaw {D : Type*} [AddCommGroup D] {r : ℕ} (f : (Fin r→ℚ)→D) : Prop :=
  (∀ (x : Fin r→ℚ) (i : Fin r) (a b : ℚ),
    f (update x i (a+b)) = f (update x i a) + f (update x i b)) ∧
  (∀ (x : Fin r→ℚ) (i : Fin r) (k : ℤ) (a : ℚ),
    f (update x i (k • a)) = k • f (update x i a))

abbrev RationalMultilinearCode (D : Type*) [AddCommGroup D] (r : ℕ) :=
  {f : (Fin r→ℚ)→D // RationalMultilinearLaw f}

def rationalMultilinearCodeEquiv (D : Type*) [AddCommGroup D] (r : ℕ) :
    RationalMultilinearCode D r ≃ MultilinearMap ℤ (fun _ : Fin r => ℚ) D where
  toFun z := MultilinearMap.mk' z.val z.property.1 z.property.2
  invFun z := ⟨z,z.map_update_add,z.map_update_smul⟩
  left_inv z := by apply Subtype.ext; rfl
  right_inv z := by ext x; rfl

theorem rationalMultilinearCode_standardBorel {D : Type*} [AddCommGroup D] [MeasurableSpace D]
    [StandardBorelSpace D] (ha : Measurable (fun z : D×D => z.1+z.2))
    (hs : Measurable (fun z : ℤ×D => z.1 • z.2)) (r : ℕ) :
    StandardBorelSpace (RationalMultilinearCode D r) := by
  have h : MeasurableSet {f : (Fin r→ℚ)→D | RationalMultilinearLaw f} := by
    apply MeasurableSet.inter
    · refine measurable_forall _ (fun x => measurable_forall _ (fun i =>
        measurable_forall _ (fun a => measurable_forall _ (fun b => ?_))))
      let G (f : (Fin r→ℚ)→D) := (f (update x i a), f (update x i b))
      have hG : Measurable G := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      exact measurableSet_eq_fun (measurable_pi_apply _) (ha.comp hG)
    · refine measurable_forall _ (fun x => measurable_forall _ (fun i =>
        measurable_forall _ (fun k => measurable_forall _ (fun a => ?_))))
      let G (f : (Fin r→ℚ)→D) := (k, f (update x i a))
      have hG : Measurable G := measurable_const.prodMk (measurable_pi_apply _)
      exact measurableSet_eq_fun (measurable_pi_apply _) (hs.comp hG)
  exact h.standardBorel

theorem rationalMultilinearCode_eval_measurable {D : Type*} [AddCommGroup D] [MeasurableSpace D]
    (r : ℕ) : Measurable (fun z : RationalMultilinearCode D r × (Fin r→ℚ) => z.1.val z.2) :=
  measurable_countable_cases Prod.snd measurable_snd _ (fun x =>
    (measurable_pi_apply x).comp (measurable_subtype_coe.comp measurable_fst))

def rationalWordForm {r : ℕ} {I : Fin r → Type*} {D : Type*} [AddCommGroup D]
    (T : (∀ i, I i)→RationalMultilinearCode D r) :
    MultilinearMap ℤ (fun i => I i →₀ ℚ) D :=
  let H := MultilinearMap.dfinsuppFamily (fun z => rationalMultilinearCodeEquiv D r (T z))
  let t : (Π₀ _ : ((i : Fin r) → I i), D) →+ D := DFinsupp.sumAddHom (fun _ => AddMonoidHom.id D)
  t.toIntLinearMap.compMultilinearMap (H.compLinearMap (fun _ => (finsuppLequivDFinsupp ℤ).toLinearMap))

theorem rationalWordForm_single {r : ℕ} {I : Fin r → Type*} {D : Type*} [AddCommGroup D]
    (T : (∀ i, I i)→RationalMultilinearCode D r) (j : ∀ i, I i) (a : Fin r → ℚ) :
    rationalWordForm T (fun i => Finsupp.single (j i) (a i)) = (T j).val a := by
  unfold rationalWordForm
  simp only [LinearMap.compMultilinearMap_apply,MultilinearMap.compLinearMap_apply]
  have H : (fun i => (finsuppLequivDFinsupp ℤ).toLinearMap (Finsupp.single (j i) (a i))) =
      fun i => DFinsupp.single (j i) (a i) := by
    funext i
    exact Finsupp.toDFinsupp_single (j i) (a i)
  rw [H,MultilinearMap.dfinsuppFamily_single]
  exact DFinsupp.sumAddHom_single (fun _ : (∀ i, I i) => AddMonoidHom.id D) j ((T j).val a)

theorem rationalWordForm_eval_raw {r : ℕ} {I : Fin r → Type*} {D : Type*} [AddCommGroup D]
    (T : (∀ i, I i)→RationalMultilinearCode D r) (p : ∀ i, Raw (I i) ℚ) :
    rationalWordForm T (fun i => pack (p i)) =
      ∑ j : (∀ i, Fin (p i).1), (T (fun i => ((p i).2 (j i)).1)).val (fun i => ((p i).2 (j i)).2) := by
  simp only [pack]
  rw [(rationalWordForm T).map_sum]
  exact Finset.sum_congr rfl (fun j _ => rationalWordForm_single T _ _)

theorem rationalWordForm_raw_measurable {r : ℕ} {I : Fin r → Type*} {D : Type*} [AddCommGroup D]
    [∀ i, MeasurableSpace (I i)] [MeasurableSpace D]
    (T : (∀ i, I i)→RationalMultilinearCode D r) (hT : Measurable T)
    (ha : Measurable (fun z : D×D => z.1+z.2)) :
    Measurable (fun p : ∀ i, Raw (I i) ℚ => rationalWordForm T (fun i => pack (p i))) := by
  let P := ∀ i, Raw (I i) ℚ
  let C (p : P) (i : Fin r) := (p i).1
  have hC : Measurable C := Measurable.of_eval (fun i => (measurable_pi_apply i).fst)
  let G (a : Fin r → ℕ) (p : P) := ∑ j : (∀ i, Fin (a i)),
    (T (fun i => ((p i).2 (j i)).1)).val (fun i => ((p i).2 (j i)).2)
  have hG (a : Fin r → ℕ) : Measurable (G a) := by
    let term (j : ∀ i, Fin (a i)) (p : P) :=
      (T (fun i => ((p i).2 (j i)).1)).val (fun i => ((p i).2 (j i)).2)
    have ht (j : ∀ i, Fin (a i)) : Measurable (term j) := by
      have h (i : Fin r) : Measurable (fun p : P => (p i).2 (j i).val) :=
        (rawEntry_measurable _).comp (measurable_pi_apply i)
      exact (rationalMultilinearCode_eval_measurable r).comp
        ((hT.comp (Measurable.of_eval fun i => (h i).fst)).prodMk (Measurable.of_eval fun i => (h i).snd))
    have hsum (s : Finset (∀ i, Fin (a i))) : Measurable (fun p => ∑ j ∈ s, term j p) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact measurable_const
      | insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact ha.comp ((ht j).prodMk ih)
    exact hsum Finset.univ
  simp_rw [rationalWordForm_eval_raw]
  exact measurable_countable_cases C hC G hG

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.rationalWordForm_raw_measurable
