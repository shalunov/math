import IU931Finite
import HKLEmbedding
import DJKEmbedding
import CubeTrace
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! §9.3.1. Use one binary row for each nonsmooth coordinate, and the
Dougherty–Jackson–Kechris embeddings for the reverse hyperfinite bound. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open Set MeasureTheory CubeTrace MeasureCategory
open HKLColoring (graphOf)
open JPCube (Cantor)

universe u

theorem row_iff {x y : Cantor} : E0 x y ↔ TauCeti.eZero x y :=
  TauCeti.eZero_iff_finite.symm

def eThree : Setoid Grid :=
  ⟨E3, ⟨fun x i => row_iff.mpr (TauCeti.eZero.refl (x i)),
    fun h i => row_iff.mpr (TauCeti.eZero.symm (row_iff.mp (h i))),
    fun h k i => row_iff.mpr (TauCeti.eZero.trans (row_iff.mp (h i)) (row_iff.mp (k i)))⟩⟩

theorem eThree_borel : MeasurableSet (graphOf eThree) := by
  have eq : graphOf eThree =
      ⋂ i : ℕ, ⋃ N : ℕ, ⋂ j ∈ Ici N, {p : Grid × Grid | p.1 i j = p.2 i j} := by
    ext p
    change (∀ i, E0 (p.1 i) (p.2 i)) ↔ _
    simp only [mem_iInter, mem_iUnion, mem_Ici, mem_ofPred_eq, e0_iff_eventual]
  rw [eq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun N =>
    MeasurableSet.biInter (Set.to_countable _) fun j _ =>
      measurableSet_eq_fun
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst))
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd))

theorem nonsmooth_row {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
    {F : Setoid Y} (hF : MeasurableSet (graphOf F)) (hn : ¬ Smooth F) :
    ∃ r : Cantor → Y, Measurable r ∧ ∀ a b, E0 a b ↔ F (r a) (r b) := by
  rcases HKLEmbedding.hkl_standardBorel F hF with ⟨s, ms, hs⟩ | ⟨r, mr, _, hr⟩
  · obtain ⟨e, he⟩ := exists_measurableEmbedding_real Cantor
    exact (hn ⟨e ∘ s, he.measurable.comp ms,
      fun a b => (hs a b).symm.trans he.injective.eq_iff.symm⟩).elim
  · exact ⟨r, mr, fun a b => row_iff.trans (hr a b)⟩

variable {X : ℕ → Type u} [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)]
  {E : ∀ n, Setoid (X n)}

/-- A bijection with the nonsmooth coordinates sends each row to its own
factor. The smooth coordinates have constant values on the entire grid. -/
theorem infinite_reduction [∀ n, Nonempty (X n)]
    (h : ∀ n, MeasurableSet (graphOf (E n))) (hi : {n | ¬ Smooth (E n)}.Infinite) :
    ∃ f, Reduction eThree (productRel E) f := by
  classical
  let S := {n | ¬ Smooth (E n)}
  let : Infinite S := hi.to_subtype
  obtain ⟨a⟩ := (nonempty_equiv_of_countable : Nonempty (S ≃ ℕ))
  choose r mr hr using fun i : S => nonsmooth_row (h i.val) i.property
  let f (x : Grid) (n : ℕ) : X n :=
    if hn : n ∈ S then r ⟨n, hn⟩ (x (a ⟨n, hn⟩)) else Classical.arbitrary (X n)
  refine ⟨f, eThree_borel, product_borel h, measurable_pi_iff.mpr ?_, ?_⟩
  · intro n
    by_cases hn : n ∈ S
    · simp only [f, dite_eq_left hn]
      exact (mr ⟨n, hn⟩).comp
        (measurable_pi_apply (X := fun _ : ℕ => Cantor) (a ⟨n, hn⟩))
    · simp only [f, dite_eq_right hn]
      exact measurable_const
  · intro x y
    constructor
    · intro hxy n
      by_cases hn : n ∈ S
      · simp only [f, dite_eq_left hn]
        exact (hr ⟨n, hn⟩ _ _).mp (hxy _)
      · simp only [f, dite_eq_right hn]
        exact (E n).refl _
    · intro hxy k
      obtain ⟨i, rfl⟩ := a.surjective k
      apply (hr i _ _).mpr
      simpa only [f, dite_eq_left i.property] using hxy i.val

/-- The coordinate DJK maps preserve and reflect the literal row relation. -/
theorem hyperfinite_reduction (hf : ∀ n, DJK.Hyperfinite (E n)) :
    ∃ f, Reduction (productRel E) eThree f := by
  choose r mr _ hr using fun n =>
    DJK.exists_borel_embedding_eZero_of_hyperfinite (E n) (hf n)
  let f (x : ∀ n, X n) (n : ℕ) := r n (x n)
  have mf : Measurable f := measurable_pi_iff.mpr fun n => (mr n).comp (measurable_pi_apply n)
  have red (x y) : productRel E x y ↔ eThree (f x) (f y) :=
    forall_congr' fun n => (hr n (x n) (y n)).trans row_iff.symm
  refine ⟨f, ?_, eThree_borel, mf, red⟩
  rw [show graphOf (productRel E) = Prod.map f f ⁻¹' graphOf eThree from
    Set.ext fun p => red p.1 p.2]
  exact eThree_borel.preimage (mf.prodMap mf)

end InvariantsUniversality.ProductsAndOrbit931
