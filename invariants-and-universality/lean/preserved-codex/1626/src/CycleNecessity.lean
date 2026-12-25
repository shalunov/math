module
public import CycleSignature
public import IntegerWordTensorExact
public import Mathlib.SetTheory.Cardinal.Finsupp
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical Cardinal
open Function Set MeasureTheory KunenBorel BorelTensors
noncomputable section

/-! Necessity in §16.2.6, uni:borelcycles. The first component is the free
sum on generators indexed by *occurrences* and labels. The second summand
is reserved for output. Thus no aliasing of sorts identifies two generators
or makes nonzero output a new input generator. -/

abbrev MatrixGroup (r : ℕ) (K : Type) := ((Fin r × K) →₀ ℤ) × ZMod 2

variable {K : Type} {r : ℕ}

theorem matrixGroup_size (hk : ℵ₀ ≤ #K) (n : ℕ) : #(MatrixGroup (n+1) K) ≤ #K := by
  let : Infinite K := Cardinal.infinite_iff.2 hk
  have p {A B : Type} (a : #A ≤ #K) (b : #B ≤ #K) : #(A × B) ≤ #K := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' a b).trans_eq (Cardinal.mul_eq_self hk)
  apply p _ (Cardinal.mk_le_aleph0.trans hk)
  rw [Cardinal.mk_finsupp_of_infinite']
  exact max_le (p (Cardinal.mk_le_aleph0.trans hk) le_rfl) (Cardinal.mk_le_aleph0.trans hk)

/-- A tuple of generators with only positions i and j varying. -/
def matrixRow (i j : Fin r) (d x y : K) (k : Fin r) : Fin r × K :=
  (k, if k = i then x else if k = j then y else d)

def matrixGenerators (i j : Fin r) (d x y : K) (k : Fin r) : MatrixGroup r K :=
  (Finsupp.single (matrixRow i j d x y k) 1, 0)

def matrixBit (r : ℕ) (K : Type) : MatrixGroup r K := (0, 1)

def matrixTable (i j : Fin r) (d : K) (D : Set (K × K)) (u : Fin r → Fin r × K) :
    MatrixGroup r K :=
  if u = matrixRow i j d (u i).2 (u j).2 ∧ ((u i).2, (u j).2) ∈ D then matrixBit r K else 0

def matrixOperation (i j : Fin r) (d : K) (D : Set (K × K)) :
    MultilinearMap ℤ (fun _ : Fin r => MatrixGroup r K) (MatrixGroup r K) :=
  (integerWordTensor (I := fun _ : Fin r => Fin r × K) (matrixTable i j d D)).compLinearMap
    (fun _ => LinearMap.fst ℤ _ _)

theorem matrix_read (i j : Fin r) (h : i ≠ j) (d : K) (D : Set (K × K)) (x y : K) :
    matrixOperation i j d D (matrixGenerators i j d x y) =
      if (x, y) ∈ D then matrixBit r K else 0 := by
  have hi : (matrixRow i j d x y i).2 = x := by simp [matrixRow]
  have hj : (matrixRow i j d x y j).2 = y := by simp [matrixRow, Ne.symm h]
  have g := integerWordTensor_single (I := fun _ : Fin r => Fin r × K)
    (matrixTable i j d D) (matrixRow i j d x y) (fun _ => 1)
  simp only [Finset.prod_const_one, one_smul, matrixTable, hi, hj, eq_self, true_and] at g
  exact g

/-- Invoke the public Cantor-space rectangle pullback on a standard Borel test. -/
theorem matrix_pullback {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {S : Set (X × X)} (hS : MeasurableSet S) (p q : K → X) {D : Set (K × K)}
    (h : ∀ x y, (p x, q y) ∈ S ↔ (x,y) ∈ D) :
    @MeasurableSet _ (MeasurableSpace.generateFrom (Rectangles K)) D := by
  obtain ⟨f, mf, inj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  have e := mf.measurableEmbedding inj
  have E := e.prodMap e
  refine rect_pullback (E.measurableSet_image.2 hS) ⟨f ∘ p, f ∘ q, fun x y => ?_⟩
  rw [← h x y]
  constructor
  · rintro ⟨u, hu, he⟩
    have hu' : u = (p x, q y) := E.injective he
    exact hu' ▸ hu
  · exact fun hu => ⟨(p x, q y), hu, rfl⟩

variable {I J : Type} {n : J → ℕ} {src : ∀ j, Fin (n j + 1) → I} {out : J → I}

/-- Necessity for any designated non-unary operation. There is no bound
on the other arities and no condition separating any input or output sorts. -/
theorem kunen_of_universal (hk : ℵ₀ ≤ #K) (j : J) (hj : 2 ≤ n j + 1)
    (host : Universal K n src out) : Kunen K := by
  obtain ⟨H, h, m, std, _, _, F, mF, receive⟩ := host
  let _ := h
  let _ := m
  let _ := std
  intro D
  let i : Fin (n j + 1) := ⟨0, by omega⟩
  let b : Fin (n j + 1) := ⟨1, by omega⟩
  have ib : i ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let : Infinite K := Cardinal.infinite_iff.2 hk
  let d : K := Classical.choice inferInstance
  let A := MatrixGroup (n j + 1) K
  let G : Operations n src out (fun _ => A) :=
    fun t => if ht : t = j then ht.symm ▸ matrixOperation i b d D else 0
  obtain ⟨e, ie, read⟩ := receive (fun _ => A) (fun _ => matrixGroup_size hk (n j)) G
  let X := ∀ k, H (src j k)
  let tag (x y : K) : X := fun k => e (src j k) (matrixGenerators i b d x y k)
  let merge (p : X × X) : X := fun k => if k = i then p.1 k else p.2 k
  have mm : Measurable merge := by
    apply Measurable.of_eval
    intro k
    by_cases hki : k = i
    · simp only [merge, ite_eq_left hki]
      exact (measurable_pi_apply k).comp measurable_fst
    · simp only [merge, ite_eq_right hki]
      exact (measurable_pi_apply k).comp measurable_snd
  let test : Set (X × X) := {p | F j (merge p) ≠ 0}
  have mt : MeasurableSet test := ((mF j).comp mm) (measurableSet_singleton 0).compl
  refine matrix_pullback mt (fun x => tag x d) (fun y => tag d y) ?_
  intro x y
  have join : merge (tag x d, tag d y) = tag x y := by
    funext k
    by_cases hki : k = i <;> simp [merge, tag, matrixGenerators, matrixRow, hki]
  have evaluated : F j (tag x y) = e (out j) (if (x,y) ∈ D then matrixBit (n j + 1) K else 0) := by
    refine (read j (matrixGenerators i b d x y)).trans (congrArg (e (out j)) ?_)
    simp only [G, dite_eq_left rfl]
    exact matrix_read i b ib d D x y
  have nz : e (out j) (matrixBit (n j + 1) K) ≠ 0 := by
    intro hz
    have hz' := ie (out j) (hz.trans (map_zero (e (out j))).symm)
    exact one_ne_zero (α := ZMod 2) (congrArg Prod.snd hz')
  change F j (merge (tag x d, tag d y)) ≠ 0 ↔ (x,y) ∈ D
  rw [join, evaluated]
  by_cases ht : (x,y) ∈ D <;> simp [ht, nz]

#print axioms kunen_of_universal

end
end InvariantsUniversality.BorelCycles
