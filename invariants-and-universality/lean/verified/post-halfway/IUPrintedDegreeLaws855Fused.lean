import IUPrintedDyadicHaarSpectralGap10A3Fused
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.InnerProductSpace.PiL2
import IUObservationBayesEnergy10A1Stock
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import IUPrintedPredictionChange10A1Stock
import IUSpectralStraightening10A2Stock
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import IUCantorHaarPrefixDifferentiationStock
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Data.Finsupp.SMul
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import IUCantorHaarCylinderSamplingStock
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Group.Torsion
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Group
import Mathlib.Data.Part
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Logic.Equiv.List
import JPCube
import IUCountableObservationQuantile10A1Stock
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PrintedRawMissingFairSplit841
import Mathlib.Topology.Compactness.Compact
import Mathlib.MeasureTheory.Measure.Continuity
import PrintedRawUltrafilterFlip845
import PrintedLocalSelectionFull821
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Equiv.Finset
import SharpRepairFrontierMaps
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Basic.Denumerable
import Mathlib.Logic.Encodable.Pi
import Batteries.Tactic.GeneralizeProofs
import Mathlib.Basic.Rel
import Mathlib.Data.Nat.PSub
import PrintedRawMissingMass841
import PrintedRawUltrafilterCor845
import MeasureGeometry
import PrintedRawUltrafilterRep851
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Analysis.SpecificLimits.Basic
import TauKU

section ActualNativePosteriorStock


open scoped Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap

def rowDot {K : Type*} [Fintype K] (u v : K→ℝ) : ℝ := ∑ i,u i*v i

variable {J K : Type*} [Fintype J] [Fintype K]

theorem rowDot_linear_sum (u : J→K→ℝ) (v : K→ℝ) (a : J→ℝ) :
    rowDot (∑ j,a j • u j) v=∑ j,a j*rowDot (u j) v := by
  simp only [rowDot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem constant_gram_rows_independent (u : J→K→ℝ) (a b : ℝ)
    (hb : 0≤b) (hab : b<a) (hd : ∀ j,rowDot (u j) (u j)=a)
    (ho : ∀ j j',j≠j' → rowDot (u j) (u j')=b) :
    LinearIndependent ℝ u := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have H (j : J) : (a-b)*w j+b*(∑ i,w i)=0 := by
    have h := congrArg (fun v : K→ℝ=>rowDot v (u j)) hw
    rw [rowDot_linear_sum] at h
    have he (i : J) : rowDot (u i) (u j)=if i=j then a-b+b else b := by
      by_cases hij : i=j
      · subst i
        simpa using hd j
      · simp [hij,ho i j hij]
    simp_rw [he,show ∀ i : J,(if i=j then a-b+b else b)=(if i=j then a-b else 0)+b from
      fun i=>by split <;> simp, mul_add,Finset.sum_add_distrib,←Finset.sum_mul] at h
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,rowDot,
      Pi.zero_apply,zero_mul,Finset.sum_const_zero] at h
    simpa [mul_comm] using h
  intro j
  have hA : 0<a-b := sub_pos.mpr hab
  have hew (i : J) : w i=w j := by
    have hn : (a-b)*(w i-w j)=0 := by linear_combination H i - H j
    exact sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left hA.ne')
  have hsum : (∑ i,w i)=(Fintype.card J:ℝ)*w j := by
    simp_rw [hew,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h := H j
  rw [hsum] at h
  have he0 : (a-b+b*(Fintype.card J:ℝ))*w j=0 := by linear_combination h
  exact (mul_eq_zero.mp he0).resolve_left (by positivity)
    
theorem constant_gram_rows_equal (u : J→K→ℝ) (a b : ℝ)
    (hb : 0≤b) (hsize : Fintype.card K<Fintype.card J)
    (hd : ∀ j,rowDot (u j) (u j)=a)
    (ho : ∀ j j',j≠j' → rowDot (u j) (u j')=b) :
    ∀ j j',u j=u j' := by
  intro i j
  by_cases hij : i=j
  · exact congrArg u hij
  have hnorm : (∑ k,(u i k-u j k)^2)=2*(a-b) := by
    rw [show (∑ k,(u i k-u j k)^2)=(∑ k,(u i k)^2)-2*(∑ k,u i k*u j k)+(∑ k,(u j k)^2) from by
      rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _=>by ring)]
    have e (w : J) : (∑ k,(u w k)^2)=a := by simpa [rowDot,pow_two] using hd w
    rw [e i,e j,show (∑ k,u i k*u j k)=b from ho i j hij]
    ring
  have hba : b≤a := by
    have hh : 0≤∑ k,(u i k-u j k)^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    linarith
  have hnot : ¬ b<a := by
    intro h
    have hi := (constant_gram_rows_independent u a b hb h hd ho).fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at hi
    exact hsize.not_ge hi
  have he : a=b := le_antisymm (le_of_not_gt hnot) hba
  funext k
  have hs : (u i k-u j k)^2≤∑ l,(u i l-u j l)^2 :=
    Finset.single_le_sum (f:=fun l=>(u i l-u j l)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ k)
  nlinarith

theorem almost_diagonal_rows_independent [Nonempty J] (u : J→K→ℝ)
    (hd : ∀ j,rowDot (u j) (u j)=1)
    (ho : ∀ i j,i≠j → |rowDot (u i) (u j)|≤(2*(Fintype.card J:ℝ))⁻¹) :
    LinearIndependent ℝ u := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset J) (fun j=>|w j|) Finset.univ_nonempty
  intro j
  suffices hi0 : |w i|=0 by
    exact abs_eq_zero.mp (le_antisymm ((hi j (Finset.mem_univ _)).trans_eq hi0) (abs_nonneg _))
  have hh := congrArg (fun v : K→ℝ=>rowDot v (u i)) hw
  rw [rowDot_linear_sum] at hh
  have hz : rowDot (0 : K→ℝ) (u i)=0 := by simp [rowDot]
  rw [hz] at hh
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),hd i,mul_one] at hh
  have eq : |w i|=|∑ l∈Finset.univ.erase i,w l*rowDot (u l) (u i)| := by
    have e0 : w i=-(∑ l∈Finset.univ.erase i,w l*rowDot (u l) (u i)) := by linarith
    exact (congrArg abs e0).trans (abs_neg _)
  let c := (2*(Fintype.card J:ℝ))⁻¹
  have hcard : 0<(Fintype.card J:ℝ) := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card J)
  have hc : 0≤c := by positivity
  have hbound : |w i|≤(Fintype.card J:ℝ)*(|w i| * c) := by
    calc
      _ = _ := eq
      _ ≤ ∑ l∈Finset.univ.erase i,|w l*rowDot (u l) (u i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l∈Finset.univ.erase i,|w i| * c := by
        apply Finset.sum_le_sum
        intro l hl
        rw [abs_mul]
        exact mul_le_mul (hi l (Finset.mem_univ _)) (ho l i (Finset.ne_of_mem_erase hl)) (abs_nonneg _) (abs_nonneg _)
      _ ≤ (Fintype.card J:ℝ)*(|w i| * c) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)))
          (mul_nonneg (abs_nonneg _) hc)
  have hhalf : (Fintype.card J:ℝ)*c=1/2 := by
    dsimp [c]
    field_simp
  rw [mul_left_comm (Fintype.card J:ℝ),hhalf] at hbound
  linarith [abs_nonneg (w i)]

theorem almost_diagonal_rows_impossible [Nonempty J] (u : J→K→ℝ)
    (hsize : Fintype.card K<Fintype.card J)
    (hd : ∀ j,rowDot (u j) (u j)=1)
    (ho : ∀ i j,i≠j → |rowDot (u i) (u j)|≤(2*(Fintype.card J:ℝ))⁻¹) : False := by
  have hi := (almost_diagonal_rows_independent u hd ho).fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hi
  exact hsize.not_ge hi

end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.constant_gram_rows_equal
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.almost_diagonal_rows_impossible



open scoped Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap

open DyadicSpectralGap

abbrev BinaryRows (I : Type*) := (I→ZMod 2)×(I→ZMod 2)
def BinaryRows.Admissible {I : Type*} (x : BinaryRows I) : Prop :=
  x.1≠0 ∧ x.2≠0 ∧ x.1≠x.2

def rowShear {I : Type*} {i j : I} (hij : i≠j) : BinaryRows I≃BinaryRows I :=
  (frequencyShearEquiv hij (1:ZMod 2)).prodCongr (frequencyShearEquiv hij (1:ZMod 2))

def RowStep {I : Type*} (x y : BinaryRows I) : Prop :=
  ∃ (i j : I) (hij : i≠j),rowShear hij x=y

variable {I : Type*}

theorem rowShear_admissible {i j : I} (hij : i≠j) (x : BinaryRows I) :
    (rowShear hij x).Admissible↔x.Admissible := by
  let e : (I→ZMod 2)≃(I→ZMod 2) := frequencyShearEquiv hij 1
  have hz : e 0=0 := binaryShearEquiv_zero hij
  change (e x.1≠0 ∧ e x.2≠0 ∧ e x.1≠e x.2)↔_
  rw [←hz,e.injective.ne_iff,e.injective.ne_iff,e.injective.ne_iff]
  rfl

theorem rowShear_involutive {i j : I} (hij : i≠j) : Function.Involutive (rowShear hij) := by
  intro x
  exact Prod.ext (binaryShear_involution hij x.1) (binaryShear_involution hij x.2)

theorem rowStep_reverse {x y : BinaryRows I} (h : RowStep x y) : RowStep y x := by
  obtain ⟨i,j,hij,rfl⟩ := h
  exact ⟨i,j,hij,rowShear_involutive hij x⟩

theorem rowPath_reverse {x y : BinaryRows I} (h : Relation.ReflTransGen RowStep x y) :
    Relation.ReflTransGen RowStep y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head (rowStep_reverse hstep) ih

theorem rowPath_admissible {x y : BinaryRows I} (h : Relation.ReflTransGen RowStep x y)
    (hx : x.Admissible) : y.Admissible := by
  induction h with
  | refl => exact hx
  | tail _ hs ih =>
    obtain ⟨i,j,hij,rfl⟩ := hs
    exact (rowShear_admissible hij _).mpr ih

theorem extend_first_path {x y : I→ZMod 2} (h : Relation.ReflTransGen binaryShearStep x y)
    (z : I→ZMod 2) : ∃ z', Relation.ReflTransGen RowStep (x,z) (y,z') := by
  induction h with
  | refl => exact ⟨z,.refl⟩
  | tail _ hstep ih =>
    obtain ⟨z',hz'⟩ := ih
    obtain ⟨i,j,hij,rfl⟩ := hstep
    exact ⟨frequencyShearEquiv hij 1 z',
      hz'.tail ⟨i,j,hij,rfl⟩⟩

theorem row_clear_second (x y : I→ZMod 2) {j : I} (hx : x j=0) (hy : y j=1)
    (S : Finset I) (hjS : j∉S) :
    Relation.ReflTransGen RowStep (x,y) (x,zeroBinaryCoordinates y S) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show zeroBinaryCoordinates y ∅=y from funext (fun k=>by simp [zeroBinaryCoordinates])]
  | @insert i S hi ih =>
    have hji : j≠i := fun e=>hjS (Finset.mem_insert.mpr (Or.inl e))
    have hS : j∉S := fun h=>hjS (Finset.mem_insert.mpr (Or.inr h))
    have hCur := ih hS
    by_cases hi0 : y i=0
    · have e : zeroBinaryCoordinates y (insert i S)=zeroBinaryCoordinates y S := by
        funext k
        by_cases hk : k=i
        · subst k; simp [zeroBinaryCoordinates,hi,hi0]
        · simp [zeroBinaryCoordinates,hk]
      rwa [e]
    · have hi1 := binary_one_of_ne_zero hi0
      apply hCur.tail
      refine ⟨j,i,hji,Prod.ext ?_ ?_⟩
      · funext k
        change frequencyShear j i 1 x k=x k
        simp [frequencyShear,hx]
      · funext k
        change frequencyShear j i 1 (zeroBinaryCoordinates y S) k=
          zeroBinaryCoordinates y (insert i S) k
        by_cases hk : k=i
        · subst k
          simp [frequencyShear,zeroBinaryCoordinates,hS,hi,hy,hi1]
          decide
        · simp [frequencyShear,zeroBinaryCoordinates,hk]

theorem row_to_units [Fintype I] (x : BinaryRows I) (hx : x.Admissible) :
    ∃ (i j : I), i≠j ∧ Relation.ReflTransGen RowStep x (quotientUnit i,quotientUnit j) := by
  obtain ⟨i,hi⟩ : ∃ i,x.1 i≠0 := by
    by_contra! h
    exact hx.1 (funext h)
  obtain ⟨z,hz⟩ := extend_first_path (binaryShear_to_unit x.1 (binary_one_of_ne_zero hi)) x.2
  have hZ := rowPath_admissible hz hx
  obtain ⟨j,hji,hj⟩ : ∃ j,j≠i ∧ z j≠0 := by
    by_contra! h
    by_cases e : z i=0
    · apply hZ.2.1
      funext k
      by_cases hk : k=i
      · simpa [hk] using e
      · exact h k hk
    · apply hZ.2.2
      funext k
      by_cases hk : k=i
      · subst k; simp [quotientUnit,binary_one_of_ne_zero e]
      · simp [quotientUnit,hk,h k hk]
  have hu : quotientUnit (N:=2) i j=0 := by simp [quotientUnit,hji]
  have h' := row_clear_second (quotientUnit i) z hu (binary_one_of_ne_zero hj)
    (Finset.univ.erase j) (by simp)
  have eq : zeroBinaryCoordinates z (Finset.univ.erase j)=quotientUnit j := by
    funext k
    by_cases hk : k=j
    · subst k; simp [zeroBinaryCoordinates,quotientUnit,binary_one_of_ne_zero hj]
    · simp [zeroBinaryCoordinates,quotientUnit,hk]
  rw [eq] at h'
  exact ⟨i,j,hji.symm,hz.trans h'⟩

theorem binary_swap_shears {i j : I} (hij : i≠j) (x : I→ZMod 2) :
    frequencyShearEquiv hij 1 (frequencyShearEquiv hij.symm 1 (frequencyShearEquiv hij 1 x))=
      x ∘ Equiv.swap i j := by
  funext k
  change frequencyShear i j 1 (frequencyShear j i 1 (frequencyShear i j 1 x)) k=
    x (Equiv.swap i j k)
  by_cases hi : k=i
  · subst k
    simp [frequencyShear,hij,Equiv.swap_apply_left]
    calc
      x i+(x j+x i) = (x i+x i)+x j := by ring
      _=x j := by simp [show ∀ a : ZMod 2,a+a=0 by decide]
  · by_cases hj : k=j
    · subst k
      simp [frequencyShear,hij,hij.symm,Equiv.swap_apply_right]
      calc
        x j+x i+(x i+(x j+x i)) = (x j+x j)+(x i+x i)+x i := by ring
        _=x i := by simp [show ∀ a : ZMod 2,a+a=0 by decide]
    · simp [frequencyShear,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem rows_swap_path (x : BinaryRows I) (i j : I) :
    Relation.ReflTransGen RowStep x (x.1∘Equiv.swap i j,x.2∘Equiv.swap i j) := by
  by_cases h : i=j
  · subst j
    simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen RowStep x x)
  · have a : RowStep x (rowShear h x) := ⟨i,j,h,rfl⟩
    have b : RowStep (rowShear h x) (rowShear (Ne.symm h) (rowShear h x)) := ⟨j,i,Ne.symm h,rfl⟩
    have c : RowStep (rowShear (Ne.symm h) (rowShear h x)) (x.1∘Equiv.swap i j,x.2∘Equiv.swap i j) :=
      ⟨i,j,h,Prod.ext (binary_swap_shears h x.1) (binary_swap_shears h x.2)⟩
    exact ((Relation.ReflTransGen.single a).tail b).tail c

theorem unit_comp_swap (i j k : I) :
    (quotientUnit (N:=2) k ∘ Equiv.swap i j)=quotientUnit (Equiv.swap i j k) := by
  funext l
  simp only [Function.comp_apply,quotientUnit]
  have h : Equiv.swap i j l=k ↔ l=Equiv.swap i j k := by
    constructor
    · intro e
      exact (Equiv.swap_apply_self i j l).symm.trans (congrArg (Equiv.swap i j) e)
    · intro e
      rw [e,Equiv.swap_apply_self]
  rw [h]

theorem move_unit_pair {i j r s : I} (hij : i≠j) (hrs : r≠s) :
    Relation.ReflTransGen RowStep (quotientUnit i,quotientUnit j) (quotientUnit r,quotientUnit s) := by
  let j' := Equiv.swap i r j
  have h1 := rows_swap_path ((quotientUnit i,quotientUnit j):BinaryRows I) i r
  simp only [unit_comp_swap,Equiv.swap_apply_left] at h1
  have hj'r : j'≠r := by
    intro e
    have ee : (Equiv.swap i r) j=(Equiv.swap i r) i := e.trans (Equiv.swap_apply_left i r).symm
    exact hij ((Equiv.swap i r).injective ee).symm
  have h2 := rows_swap_path ((quotientUnit r,quotientUnit j'):BinaryRows I) j' s
  simp only [unit_comp_swap,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hj'r.symm hrs] at h2
  exact h1.trans h2

theorem rowPath_connected [Fintype I] (x y : BinaryRows I)
    (hx : x.Admissible) (hy : y.Admissible) : Relation.ReflTransGen RowStep x y := by
  obtain ⟨i,j,hij,hx'⟩ := row_to_units x hx
  obtain ⟨r,s,hrs,hy'⟩ := row_to_units y hy
  exact hx'.trans ((move_unit_pair hij hrs).trans (rowPath_reverse hy'))

end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.rowPath_connected



open Set Filter MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap

open DyadicSpectralGap
open InvariantsUniversality.JPCube (Cantor)

abbrev DistinctNonzeroTags (I : Type*) := {x : BinaryRows I // x.Admissible}

variable {I : Type*}

def distinctNonzeroTagShear {i j : I} (hij : i≠j) :
    DistinctNonzeroTags I≃DistinctNonzeroTags I where
  toFun x := ⟨rowShear hij x.1,(rowShear_admissible hij x.1).mpr x.2⟩
  invFun x := ⟨rowShear hij x.1,(rowShear_admissible hij x.1).mpr x.2⟩
  left_inv x := Subtype.ext (rowShear_involutive hij x.1)
  right_inv x := Subtype.ext (rowShear_involutive hij x.1)

def DistinctTagStep (x y : DistinctNonzeroTags I) : Prop :=
  ∃ (i j : I) (hij : i≠j),distinctNonzeroTagShear hij x=y

theorem lift_rowPath_to_tags {x y : BinaryRows I} (h : Relation.ReflTransGen RowStep x y)
    (hx : x.Admissible) (hy : y.Admissible) :
    Relation.ReflTransGen DistinctTagStep (⟨x,hx⟩ : DistinctNonzeroTags I) ⟨y,hy⟩ := by
  induction h with
  | refl => exact .refl
  | @tail z w hzw hstep ih =>
    obtain ⟨i,j,hij,rfl⟩ := hstep
    exact (ih (rowPath_admissible hzw hx)).tail ⟨i,j,hij,rfl⟩

theorem distinctNonzeroTag_connected [Fintype I] (x y : DistinctNonzeroTags I) :
    Relation.ReflTransGen DistinctTagStep x y :=
  lift_rowPath_to_tags (rowPath_connected x.1 y.1 x.2 y.2) x.2 y.2

theorem unit_zmod2_ne_zero (i : I) : quotientUnit (N:=2) i≠0 := by
  intro h
  have H := congrFun h i
  simp [quotientUnit] at H

theorem distinctNonzeroTags_nonempty [Nontrivial I] : Nonempty (DistinctNonzeroTags I) := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  refine ⟨⟨(quotientUnit i,quotientUnit j),unit_zmod2_ne_zero i,unit_zmod2_ne_zero j,?_⟩⟩
  intro h
  have H := congrFun h i
  simp [quotientUnit,hij] at H

def pairedDyadicTag {P B : Type*} (prefixMove : P→B≃B) :
    DyadicMoveIndex I P→(B×DistinctNonzeroTags I)≃(B×DistinctNonzeroTags I)
  | .inl p => (prefixMove p).prodCongr (Equiv.refl _)
  | .inr (.inl _) => Equiv.refl _
  | .inr (.inr (⟨_,hij⟩,_)) => (Equiv.refl B).prodCongr (distinctNonzeroTagShear hij)

theorem pairedDyadicTag_connected {B P : Type*} [Fintype I] (p : P→B≃B)
    (hp : ∀ b b' : B,∃ j,p j b=b') (x y : B×DistinctNonzeroTags I) :
    Relation.ReflTransGen (finiteTagStep (pairedDyadicTag (I:=I) p)) x y := by
  obtain ⟨p0,hp0⟩ := hp x.1 y.1
  have hP : finiteTagStep (pairedDyadicTag (I:=I) p) x (y.1,x.2) := ⟨.inl p0,Prod.ext hp0 rfl⟩
  have hR := (distinctNonzeroTag_connected x.2 y.2).lift (p:=finiteTagStep (pairedDyadicTag (I:=I) p))
    (fun u=>(y.1,u)) (fun u v h=>by
      obtain ⟨i,j,hij,e⟩ := h
      exact ⟨.inr (.inr (⟨(i,j),hij⟩,true)),Prod.ext rfl e⟩)
  exact (Relation.ReflTransGen.single hP).trans hR

section GeneralTagField
variable {J A : Type*} [Fintype I] [Fintype A] [Nonempty A]
  [MeasurableSpace A] [MeasurableSingletonClass A]

def dyadicFieldMove (tag : A≃A) {T : ∀ n,(I→ZMod (2^n))≃(I→ZMod (2^n))}
    (hT : CompatibleResidueMoves (fun n=>T n)) : (A×(I→Cantor))≃ᵐ(A×(I→Cantor)) where
  toEquiv := tag.prodCongr (actualDyadicEquiv T hT)
  measurable_toFun := (measurable_of_countable tag).prodMap (actualDyadicMeasurableEquiv T hT).measurable
  measurable_invFun := (measurable_of_countable tag.symm).prodMap
    (actualDyadicMeasurableEquiv T hT).symm.measurable

theorem dyadicFieldMove_preserving (tag : A≃A) {T : ∀ n,(I→ZMod (2^n))≃(I→ZMod (2^n))}
    (hT : CompatibleResidueMoves (fun n=>T n)) :
    MeasurePreserving (dyadicFieldMove tag hT) (dyadicOuterLaw A I) (dyadicOuterLaw A I) :=
  dyadicOuterLaw_measurableEquiv_preserving tag T hT

omit [Nonempty A] in
theorem dyadicFieldMove_read (tag : A≃A) {T : ∀ n,(I→ZMod (2^n))≃(I→ZMod (2^n))}
    (hT : CompatibleResidueMoves (fun n=>T n)) (n : ℕ) (x : A×(I→Cantor)) :
    dyadicRead n (dyadicFieldMove tag hT x)=(tag.prodCongr (T n)) (dyadicRead n x) :=
  Prod.ext rfl (dyadicLift_residue _ hT x.2 n)

variable [Fintype J]

theorem dyadic_field_gap_of_finite_gap
    (tag : J→A≃A) (T : ∀ (_j : J) n,(I→ZMod (2^n))≃(I→ZMod (2^n)))
    (hT : ∀ j,CompatibleResidueMoves (fun n=>T j n))
    (K : ℝ) (hK : 0≤K)
    (H : ∀ n (f : DyadicCode A I n→ℂ), (∑ z,f z)=0 →
      matrixSquare f≤K*blockMoveEnergy (fun j=>(tag j,T j n)) f) :
    ∀ h : A×(I→Cantor)→ℝ, MemLp h 2 (dyadicOuterLaw A I) →
    (∫ x,(h x-(∫ y,h y ∂dyadicOuterLaw A I))^2 ∂dyadicOuterLaw A I)≤
      K*∑ j,∫ x,(h (dyadicFieldMove (tag j) (hT j) x)-h x)^2 ∂dyadicOuterLaw A I := by
  let μ := dyadicOuterLaw A I
  let R := dyadicReadObservations A I
  apply R.centered_gap_of_prefixes μ (fun j=>dyadicFieldMove (tag j) (hT j))
    (fun j=>dyadicFieldMove_preserving (tag j) (hT j)) (fun j n=>(tag j).prodCongr (T j n))
    (fun j=>dyadicFieldMove_read (tag j) (hT j))
    (fun n x=>ne_of_gt ((dyadicRead_cell_mass n x).symm ▸ dyadicCode_mass_pos (A:=A) (I:=I) n)) K hK
  intro n a ha
  change DyadicCode A I n→ℝ at a
  let w := (((Fintype.card (DyadicCode A I n):ENNReal)⁻¹).toReal)
  have hw : 0<w := dyadicCode_mass_pos (A:=A) (I:=I) n
  change (∫ x,a (dyadicRead n x) ∂μ)=0 at ha
  have ha' : w*(∑ z,a z)=0 := (dyadicRead_integral_sum n a).symm.trans ha
  have hZ : (∑ z,a z)=0 := (mul_eq_zero.mp ha').resolve_left hw.ne'
  have hf : (∑ z,((a z):ℂ))=0 := by rw [←Complex.ofReal_sum,hZ,Complex.ofReal_zero]
  have hs : (∑ z,(a z)^2)≤K*∑ j,∑ z,(a (productMove (tag j,T j n) z)-a z)^2 := by
    simpa only [matrixSquare,blockMoveEnergy,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      using H n (fun z=>(a z:ℂ)) hf
  change (∫ x,(a (dyadicRead n x))^2 ∂μ)≤K*∑ j : J,
    ∫ x,(a (dyadicRead n (dyadicFieldMove (tag j) (hT j) x))-a (dyadicRead n x))^2 ∂μ
  rw [show (∫ x,(a (dyadicRead n x))^2 ∂μ)=w*∑ z,(a z)^2 from
    dyadicRead_integral_sum n (fun z=>(a z)^2)]
  have edge (j : J) :
      (∫ x,(a (dyadicRead n (dyadicFieldMove (tag j) (hT j) x))-a (dyadicRead n x))^2 ∂μ)=
      w*∑ z,(a (productMove (tag j,T j n) z)-a z)^2 := by
    refine (integral_congr_ae (ae_of_all μ (fun x=>?_))).trans
      (dyadicRead_integral_sum n (fun z=>(a (productMove (tag j,T j n) z)-a z)^2))
    rw [dyadicFieldMove_read]
    rfl
  simp_rw [edge]
  rw [←Finset.mul_sum,mul_left_comm K w]
  exact mul_le_mul_of_nonneg_left hs hw.le

end GeneralTagField

section PairGap
variable {B P : Type*} [Fintype I] [Nontrivial I] [Fintype B] [Nonempty B]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype P]

abbrev ActualDyadicPairSpace (B I : Type*) := (B×DistinctNonzeroTags I)×(I→Cantor)

def pairedDyadicMove (p : P→B≃B) (j : DyadicMoveIndex I P) :
    ActualDyadicPairSpace B I≃ᵐActualDyadicPairSpace B I :=
  dyadicFieldMove (pairedDyadicTag p j) (compatibleDyadicQuotient j)

theorem actual_dyadic_ordered_pair_gap (p : P→B≃B)
    (hp : ∀ b b',∃ j,p j b=b') :
    ∃ K : ℝ,0<K ∧ ∀ h : ActualDyadicPairSpace B I→ℝ,
      MemLp h 2 (dyadicOuterLaw (B×DistinctNonzeroTags I) I) →
      (∫ x,(h x-(∫ y,h y ∂dyadicOuterLaw (B×DistinctNonzeroTags I) I))^2
        ∂dyadicOuterLaw (B×DistinctNonzeroTags I) I)≤K*∑ j,
      ∫ x,(h (pairedDyadicMove p j x)-h x)^2 ∂dyadicOuterLaw (B×DistinctNonzeroTags I) I := by
  let A := B×DistinctNonzeroTags I
  let _ := distinctNonzeroTags_nonempty (I:=I)
  obtain ⟨K,hK,H⟩ := uniform_finite_quotient_gap I A (DyadicMoveIndex I P)
    (pairedDyadicTag p) (fun i=>.inr (.inl (i,true)))
    (fun i j hij=>.inr (.inr (⟨(j,i),hij.symm⟩,false))) (fun _=>rfl) (pairedDyadicTag_connected p hp)
  refine ⟨K,hK,?_⟩
  exact dyadic_field_gap_of_finite_gap (pairedDyadicTag p) (fun j n=>dyadicQuotientMove (N:=2^n) j)
    compatibleDyadicQuotient K hK.le
    (fun n=>H (2^n) dyadicQuotientMove (fun _ _=>rfl) (fun _ _ _ _=>rfl))

end PairGap
end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.actual_dyadic_ordered_pair_gap



open Set Filter Topology
open scoped Classical RealInnerProductSpace Topology
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def moveDifferenceSpan (U : J→H≃ₗᵢ[ℝ] H) : Submodule ℝ H :=
  Submodule.span ℝ (⋃ j,Set.range (fun x=>U j x-x))

theorem moveDifferenceSpan_orthogonal (U : J→H≃ₗᵢ[ℝ] H) (v : H) :
    v∈(moveDifferenceSpan U)ᗮ↔∀ j,U j v=v := by
  constructor
  · intro hv j
    have hp : U j v-v∈moveDifferenceSpan U :=
      Submodule.subset_span (Set.mem_iUnion.mpr ⟨j,⟨v,rfl⟩⟩)
    have hz := ((Submodule.mem_orthogonal _ _).mp hv) _ hp
    have eq : ⟪U j v,v⟫=⟪v,v⟫ := by
      rw [inner_sub_left] at hz
      exact sub_eq_zero.mp hz
    have he : ⟪U j v-v,U j v-v⟫=0 := by
      rw [inner_sub_left,inner_sub_right,inner_sub_right,
        LinearIsometryEquiv.inner_map_map]
      have eq' : ⟪v,U j v⟫=⟪v,v⟫ := (real_inner_comm (U j v) v).trans eq
      rw [eq',eq]
      ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp he)
  · intro hv
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,⟨x,rfl⟩⟩ := Set.mem_iUnion.mp hx
      rw [inner_sub_left,←hv j,LinearIsometryEquiv.inner_map_map,hv j,sub_self]
    | zero => simp
    | add x y hx hy ihx ihy => simp [inner_add_left,ihx,ihy]
    | smul a x hx ih => simp [real_inner_smul_left,ih]

def vanishingPairingSubmodule (u : ℕ→H) : Submodule ℝ H where
  carrier := {v | Tendsto (fun n=>⟪u n,v⟫) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change Tendsto (fun n=>⟪u n,x+y⟫) atTop (𝓝 0)
    simpa only [inner_add_right,add_zero] using hx.add hy
  smul_mem' := by
    intro a x hx
    change Tendsto (fun n=>⟪u n,a • x⟫) atTop (𝓝 0)
    simpa only [real_inner_smul_right,mul_zero] using (tendsto_const_nhds (x:=a)).mul hx

theorem vanishingPairingSubmodule_closed (u : ℕ→H) (hu : ∀ n,‖u n‖≤1) :
    IsClosed (vanishingPairingSubmodule u : Set H) := by
  apply isClosed_of_closure_subset
  intro z hz
  change Tendsto (fun n=>⟪u n,z⟫) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp hz (ε/2) (half_pos hε)
  have hwlim : Tendsto (fun n=>⟪u n,w⟫) atTop (𝓝 0) := hw
  filter_upwards [(Metric.tendsto_nhds.mp hwlim) (ε/2) (half_pos hε)] with n hn
  have hin : |⟪u n,z-w⟫|<ε/2 := by
    calc
      _ ≤ ‖u n‖*‖z-w‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z-w‖ := by simpa using mul_le_mul_of_nonneg_right (hu n) (norm_nonneg (z-w))
      _ < _ := by simpa [dist_comm,dist_eq_norm] using hd
  have hadd : ⟪u n,z⟫=⟪u n,z-w⟫+⟪u n,w⟫ := by rw [inner_sub_right]; ring
  rw [Real.dist_eq,sub_zero,hadd]
  rw [Real.dist_eq,sub_zero] at hn
  exact (abs_add_le _ _).trans_lt (by linarith)

theorem almost_invariant_weak_pairings [CompleteSpace H]
    (U : J→H≃ₗᵢ[ℝ] H) (u : ℕ→H) (hu : ∀ n,‖u n‖≤1)
    (hU : ∀ j,Tendsto (fun n=>U j (u n)-u n) atTop (𝓝 0))
    (v : H) (hv : ∀ w,(∀ j,U j w=w)→⟪w,v⟫=0) :
    Tendsto (fun n=>⟪u n,v⟫) atTop (𝓝 0) := by
  have hs : moveDifferenceSpan U≤vanishingPairingSubmodule u := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨j,⟨z,rfl⟩⟩ := Set.mem_iUnion.mp hz
    change Tendsto (fun n=>⟪u n,U j z-z⟫) atTop (𝓝 0)
    have eq (n : ℕ) : ⟪u n,U j z-z⟫=⟪-(U j (u n)-u n),U j z⟫ := by
      rw [neg_sub,inner_sub_right,inner_sub_left,LinearIsometryEquiv.inner_map_map]
    simp only [eq]
    simpa only [neg_zero,inner_zero_left] using (hU j).neg.inner tendsto_const_nhds
  have hcl := (moveDifferenceSpan U).topologicalClosure_minimal hs (vanishingPairingSubmodule_closed u hu)
  have hmem : v∈(moveDifferenceSpan U)ᗮᗮ := (Submodule.mem_orthogonal _ _).mpr fun w hw=>
    hv w ((moveDifferenceSpan_orthogonal U w).mp hw)
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hmem
  exact hcl hmem

theorem near_invariant_near_orthogonal_bank [CompleteSpace H] [Finite J]
    (U : J→H≃ₗᵢ[ℝ] H) (u : ℕ→H) (hu : ∀ n,‖u n‖=1)
    (hU : ∀ j,Tendsto (fun n=>U j (u n)-u n) atTop (𝓝 0))
    (hOrth : ∀ n w,(∀ j,U j w=w)→⟪w,u n⟫=0)
    (ε : ℝ) (hε : 0<ε) (m : ℕ) :
    ∃ a : Fin m→ℕ,
      (∀ i j,‖U j (u (a i))-u (a i)‖<ε) ∧
      (∀ i j,i≠j→|⟪u (a i),u (a j)⟫|<ε) := by
  have hsmall : ∀ᶠ n in atTop,∀ j,‖U j (u n)-u n‖<ε := by
    apply Filter.eventually_all.mpr
    intro j
    simpa [dist_zero_right] using (Metric.tendsto_nhds.mp (hU j)) ε hε
  have hp (k : ℕ) : ∀ᶠ n in atTop,|⟪u n,u k⟫|<ε := by
    have h := almost_invariant_weak_pairings U u (fun n=>(hu n).le) hU (u k) (hOrth k)
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp h) ε hε
  induction m with
  | zero => exact ⟨Fin.elim0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨a,ha,hp'⟩ := ih
    have hsmall' : ∀ᶠ n in atTop,∀ i : Fin m,|⟪u n,u (a i)⟫|<ε :=
      Filter.eventually_all.mpr (fun i=>hp (a i))
    obtain ⟨n,hn,hn'⟩ := (hsmall.and hsmall').exists
    refine ⟨Fin.snoc a n,?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j=>?_) i
      · simpa only [Fin.snoc_last] using hn
      · simpa only [Fin.snoc_castSucc] using ha j
    · intro i
      refine Fin.lastCases ?_ (fun l=>?_) i
      · intro j
        refine Fin.lastCases ?_ (fun r=>?_) j
        · exact fun h=>(h rfl).elim
        · intro _
          simpa only [Fin.snoc_last,Fin.snoc_castSucc] using hn' r
      · intro j
        refine Fin.lastCases ?_ (fun r=>?_) j
        · intro _
          simpa only [Fin.snoc_last,Fin.snoc_castSucc,real_inner_comm] using hn' l
        · intro hlr
          simpa only [Fin.snoc_castSucc] using hp' l r (fun e=>hlr (congrArg Fin.castSucc e))

end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.almost_invariant_weak_pairings
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.near_invariant_near_orthogonal_bank


open Set Filter Topology
open scoped Classical RealInnerProductSpace Topology
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype J]

def RelativeLinearGap (U : J→H≃ₗᵢ[ℝ] H) (C : ℝ) : Prop :=
  ∀ u,(∀ w,(∀ j,U j w=w)→⟪w,u⟫=0)→ ‖u‖^2≤C*∑ j,‖U j u-u‖^2

theorem unit_vectors_of_no_relative_gap (U : J→H≃ₗᵢ[ℝ] H)
    (h : ¬∃ C : ℝ,0<C ∧ RelativeLinearGap U C) (ε : ℝ) (hε : 0<ε) :
    ∃ u : H, ‖u‖=1 ∧ (∀ w,(∀ j,U j w=w)→⟪w,u⟫=0) ∧
      (∀ j,‖U j u-u‖<ε) := by
  have hC : 0<(ε^2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hε)
  have hn : ¬RelativeLinearGap U (ε^2)⁻¹ := fun hp=>h ⟨_,hC,hp⟩
  unfold RelativeLinearGap at hn
  push Not at hn
  obtain ⟨x,hx,hE⟩ := hn
  have hEnergy : 0≤∑ j,‖U j x-x‖^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hpos : 0<‖x‖ := by
    by_contra! hev
    have hx0 : ‖x‖=0 := le_antisymm hev (norm_nonneg _)
    rw [hx0,zero_pow (by decide : (2:ℕ)≠0)] at hE
    exact (not_lt_of_ge (mul_nonneg hC.le hEnergy)) hE
  let u := ‖x‖⁻¹ • x
  refine ⟨u,?_,?_,?_⟩
  · rw [show u=‖x‖⁻¹ • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  · intro w hw
    simp [u,real_inner_smul_right,hx w hw]
  · intro j
    have H : ‖U j x-x‖^2≤∑ i,‖U i x-x‖^2 :=
      Finset.single_le_sum (f:=fun i=>‖U i x-x‖^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ j)
    have h1 : ‖U j x-x‖^2<ε^2*‖x‖^2 := by
      have hh := (mul_le_mul_of_nonneg_left H hC.le).trans_lt hE
      rw [←div_eq_inv_mul] at hh
      exact (div_lt_iff₀ (sq_pos_of_pos hε)).mp hh |>.trans_eq (mul_comm _ _)
    have h2 : ‖U j x-x‖<ε*‖x‖ := by
      apply (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hε.le hpos.le)).mp
      simpa only [mul_pow] using h1
    have he : U j u-u=‖x‖⁻¹ • (U j x-x) := by simp [u,smul_sub]
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hpos.le),←div_eq_inv_mul]
    exact (div_lt_iff₀ hpos).mpr h2

theorem no_relative_gap_bank [CompleteSpace H] (U : J→H≃ₗᵢ[ℝ] H)
    (h : ¬∃ C : ℝ,0<C ∧ RelativeLinearGap U C)
    (ε : ℝ) (hε : 0<ε) (m : ℕ) :
    ∃ v : Fin m→H, (∀ i,‖v i‖=1) ∧ (∀ i j,‖U j (v i)-v i‖<ε) ∧
      (∀ i j,i≠j→|⟪v i,v j⟫|<ε) := by
  let b := fun n : ℕ=>(1+(n:ℝ))⁻¹
  have hb (n) : 0<b n := by dsimp [b]; positivity
  have ht : Tendsto b atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hN' : Tendsto (fun n : ℕ=>1+(n:ℝ)) atTop atTop := tendsto_atTop_add_const_left _ _ hN
    exact tendsto_inv_atTop_zero.comp hN'
  choose u hu hO hU using fun n=>unit_vectors_of_no_relative_gap U h (b n) (hb n)
  have hA (j : J) : Tendsto (fun n=>U j (u n)-u n) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n=>(hU n j).le) ht
  obtain ⟨a,hx,hy⟩ := near_invariant_near_orthogonal_bank U u hu hA hO ε hε m
  exact ⟨fun i=>u (a i),fun i=>hu (a i),hx,hy⟩

end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.no_relative_gap_bank



open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal RealInnerProductSpace Topology
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap

open DyadicSpectralGap (finiteUniform finiteUniform_map_perm finiteUniform_singleton)

variable {X K : Type*} [MeasurableSpace X] [Fintype K] [Nonempty K]
  [MeasurableSpace K] [MeasurableSingletonClass K]

def finiteSkewEquiv (e : X≃ᵐX) (c : X→Equiv.Perm K) [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)]
    (hc : Measurable c) : (X×K)≃ᵐ(X×K) where
  toEquiv :=
    { toFun := fun z=>(e z.1,c z.1 z.2)
      invFun := fun z=>(e.symm z.1,(c (e.symm z.1)).symm z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  measurable_toFun := by
    exact (e.measurable.comp measurable_fst).prodMk
      ((measurable_of_countable (fun p : Equiv.Perm K×K=>p.1 p.2)).comp
        ((hc.comp measurable_fst).prodMk measurable_snd))
  measurable_invFun := by
    exact (e.symm.measurable.comp measurable_fst).prodMk
      ((measurable_of_countable (fun p : Equiv.Perm K×K=>p.1.symm p.2)).comp
        ((hc.comp (e.symm.measurable.comp measurable_fst)).prodMk measurable_snd))

omit [Nonempty K] in
theorem finiteSkewEquiv_preserving (μ : Measure X) (e : X≃ᵐX)
    (he : MeasurePreserving e μ μ) (c : X→Equiv.Perm K) [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)]
    (hc : Measurable c) :
    MeasurePreserving (finiteSkewEquiv e c hc) (μ.prod (finiteUniform K)) (μ.prod (finiteUniform K)) := by
  let E := finiteSkewEquiv e c hc
  let ν := finiteUniform K
  refine ⟨E.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply E.measurable hs,Measure.prod_apply (E.measurable hs),Measure.prod_apply hs]
  calc
    _ = ∫⁻ x,ν (Prod.mk (e x) ⁻¹' s) ∂μ := by
      apply lintegral_congr
      intro x
      have hS : MeasurableSet (Prod.mk (e x) ⁻¹' s) := (measurable_prodMk_left) hs
      have H := congrArg (fun ρ : Measure K=>ρ (Prod.mk (e x) ⁻¹' s)) (finiteUniform_map_perm (c x))
      rw [Measure.map_apply (measurable_of_countable _) hS] at H
      exact H
    _ = _ := he.lintegral_comp (measurable_measure_prodMk_left hs)

omit [Nonempty K] in
theorem finiteUniform_ae_iff_all {p : K→Prop} : (∀ᵐ i ∂finiteUniform K,p i)↔∀ i,p i := by
  constructor
  · intro hp i
    by_contra! hn
    have h0 := ae_iff.mp hp
    have hs : ({i}:Set K)⊆{z | ¬p z} := by
      intro z hz
      have e := Set.mem_singleton_iff.mp hz
      rwa [e]
    have hle := measure_mono (μ:=finiteUniform K) hs
    rw [h0,finiteUniform_singleton] at hle
    exact (not_le_of_gt (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _))) hle
  · exact ae_of_all _

omit [Nonempty K] in
theorem finiteProduct_ae_iff_all {μ : Measure X} {p : X×K→Prop}
    (hp : MeasurableSet {z | p z}) :
    (∀ᵐ z ∂μ.prod (finiteUniform K),p z)↔∀ᵐ x ∂μ,∀ i,p (x,i) := by
  rw [Measure.ae_prod_iff_ae_ae hp]
  exact ⟨fun h=>h.mono (fun _ hx=>finiteUniform_ae_iff_all.mp hx),
    fun h=>h.mono (fun _ hx=>finiteUniform_ae_iff_all.mpr hx)⟩

theorem finiteUniform_integral (h : K→ℝ) :
    (∫ i,h i ∂finiteUniform K)=(Fintype.card K:ℝ)⁻¹*∑ i,h i := by
  rw [integral_fintype]
  · simp only [measureReal_def,finiteUniform_singleton,smul_eq_mul,ENNReal.toReal_inv,
      ENNReal.toReal_natCast,Finset.mul_sum]
  · exact Integrable.of_finite

variable {Ω : Type*} [MeasurableSpace Ω]

def koopmanEquiv (μ : Measure Ω) (E : Ω≃ᵐΩ) (hE : MeasurePreserving E μ μ) :
    Lp ℝ 2 μ≃ₗᵢ[ℝ]Lp ℝ 2 μ where
  toLinearEquiv :=
    { toLinearMap := Lp.compMeasurePreservingₗ ℝ E hE
      invFun := Lp.compMeasurePreserving E.symm (hE.symm E)
      left_inv := by
        intro f
        change Lp.compMeasurePreserving E.symm (hE.symm E) (Lp.compMeasurePreserving E hE f)=f
        rw [←Lp.compMeasurePreserving_comp_apply]
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving f (hE.comp (hE.symm E))]
          with x _hx
        simp
      right_inv := by
        intro f
        change Lp.compMeasurePreserving E hE (Lp.compMeasurePreserving E.symm (hE.symm E) f)=f
        rw [←Lp.compMeasurePreserving_comp_apply]
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving f ((hE.symm E).comp hE)]
          with x _hx
        simp }
  norm_map' f := Lp.norm_compMeasurePreserving f hE

theorem koopmanEquiv_ae (μ : Measure Ω) (E : Ω≃ᵐΩ) (hE : MeasurePreserving E μ μ)
    (f : Lp ℝ 2 μ) : (⇑(koopmanEquiv μ E hE f))=ᵐ[μ] (fun z=>f (E z)) :=
  Lp.coeFn_compMeasurePreserving f hE

end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.finiteSkewEquiv_preserving
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.finiteProduct_ae_iff_all
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.koopmanEquiv_ae

open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap

open DyadicSpectralGap (finiteUniform)

variable {X J K : Type*} [MeasurableSpace X] [Fintype J] [Fintype K] [Nonempty K]
  [MeasurableSpace K] [MeasurableSingletonClass K]

def IndexedScalarGap (μ : Measure X) (e : J→X→X) (C : ℝ) : Prop :=
  ∀ h : X→ℝ,MemLp h 2 μ→(∫ x,(h x-(∫ y,h y ∂μ))^2 ∂μ)≤
    C*∑ j,∫ x,(h (e j x)-h x)^2 ∂μ

theorem ae_const_of_indexed_gap (μ : Measure X) [IsProbabilityMeasure μ] {e : J→X→X} {C : ℝ}
    (hGap : IndexedScalarGap μ e C) (h : X→ℝ) (h₂ : MemLp h 2 μ)
    (hInv : ∀ j,(fun x=>h (e j x))=ᵐ[μ] h) :
    h=ᵐ[μ] fun _=>∫ x,h x ∂μ := by
  have he (j : J) : (∫ x,(h (e j x)-h x)^2 ∂μ)=0 := by
    rw [←integral_zero X ℝ]
    apply integral_congr_ae
    filter_upwards [hInv j] with x hx
    simp [hx]
  have hle := hGap h h₂
  simp only [he,Finset.sum_const_zero,mul_zero] at hle
  have hm : MemLp (fun x=>h x-(∫ y,h y ∂μ)) 2 μ := h₂.sub (memLp_const _)
  have hnon : 0≤ᵐ[μ] (fun x=>(h x-(∫ y,h y ∂μ))^2) := ae_of_all _ (fun _=>sq_nonneg _)
  have heq : (∫ x,(h x-(∫ y,h y ∂μ))^2 ∂μ)=0 := le_antisymm hle (integral_nonneg_of_ae hnon)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnon hm.integrable_sq).mp heq
  filter_upwards [hz] with x hx
  dsimp at hx
  nlinarith

def finiteFiberCount (s : Set (X×K)) (x : X) : ℝ :=
  ∑ i : K,if (x,i)∈s then 1 else 0

omit [Nonempty K] [MeasurableSingletonClass K] in
theorem finiteFiberCount_measurable {s : Set (X×K)} (hs : MeasurableSet s) :
    Measurable (finiteFiberCount s) := by
  exact Finset.measurable_sum _ (fun i _=>
    measurable_const.ite ((measurable_id.prodMk measurable_const) hs) measurable_const)

omit [MeasurableSpace X] [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem finiteFiberCount_integer (s : Set (X×K)) (x : X) :
    finiteFiberCount s x=((Finset.univ.filter (fun i=>(x,i)∈s)).card:ℝ) := by
  simp [finiteFiberCount,Finset.sum_boole]

omit [MeasurableSpace X] [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem finiteFiberCount_nonneg (s : Set (X×K)) (x : X) : 0≤finiteFiberCount s x := by
  rw [finiteFiberCount_integer]
  positivity

omit [MeasurableSpace X] [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem finiteFiberCount_le (s : Set (X×K)) (x : X) :
    finiteFiberCount s x≤(Fintype.card K:ℝ) := by
  rw [finiteFiberCount_integer]
  exact_mod_cast Finset.card_le_univ _

theorem finiteFiberCount_integral (μ : Measure X) [IsProbabilityMeasure μ]
    {s : Set (X×K)} (hs : MeasurableSet s) :
    (∫ x,finiteFiberCount s x ∂μ)=(Fintype.card K:ℝ)*(μ.prod (finiteUniform K)).real s := by
  let ν := finiteUniform K
  let H : X×K→ℝ := s.indicator (fun _=>1)
  have hH : Integrable H (μ.prod ν) := (integrable_const _).indicator hs
  have h := integral_prod H hH
  have he (x : X) : (∫ y,H (x,y) ∂ν)=(Fintype.card K:ℝ)⁻¹*finiteFiberCount s x := by
    rw [finiteUniform_integral]
    rfl
  simp_rw [he,integral_const_mul] at h
  have hL : (∫ z,H z ∂μ.prod ν)=(μ.prod ν).real s := by
    change (∫ z,s.indicator (fun _ : X×K=>(1:ℝ)) z ∂μ.prod ν)=(μ.prod ν).real s
    rw [integral_indicator hs,integral_const,smul_eq_mul,mul_one,measureReal_def,measureReal_def,
      Measure.restrict_apply MeasurableSet.univ,univ_inter]
  rw [hL] at h
  have hpos : 0<(Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  rwa [eq_comm,← div_eq_inv_mul,div_eq_iff hpos.ne',mul_comm] at h

theorem invariant_event_minimal_mass (μ : Measure X) [IsProbabilityMeasure μ]
    (e : J→X≃ᵐX) (c : J→X→Equiv.Perm K)
    [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)]
    (hc : ∀ j,Measurable (c j)) {C : ℝ}
    (hGap : IndexedScalarGap μ (fun j=>e j) C)
    {s : Set (X×K)} (hs : MeasurableSet s)
    (hInv : ∀ j,∀ᵐ z ∂μ.prod (finiteUniform K),finiteSkewEquiv (e j) (c j) (hc j) z∈s ↔ z∈s)
    (hpos : 0<(μ.prod (finiteUniform K)).real s) :
    (Fintype.card K:ℝ)⁻¹≤(μ.prod (finiteUniform K)).real s := by
  have hF : Measurable (finiteFiberCount s) := finiteFiberCount_measurable hs
  have hP : MemLp (finiteFiberCount s) 2 μ := MemLp.of_bound hF.aestronglyMeasurable _
    (ae_of_all _ (fun x=>by
      simpa [Real.norm_eq_abs,abs_of_nonneg (finiteFiberCount_nonneg s x)] using finiteFiberCount_le s x))
  have hinv (j : J) : (fun x=>finiteFiberCount s (e j x))=ᵐ[μ] finiteFiberCount s := by
    have hB : MeasurableSet {z : X×K | finiteSkewEquiv (e j) (c j) (hc j) z∈s ↔ z∈s} :=
      ((finiteSkewEquiv (e j) (c j) (hc j)).measurable hs).iff hs
    filter_upwards [(finiteProduct_ae_iff_all hB).mp (hInv j)] with x hx
    unfold finiteFiberCount
    have hP (i : K) : ((e j x,c j x i)∈s)↔(x,i)∈s := hx i
    have eq (i : K) : (if (e j x,c j x i)∈s then (1:ℝ) else 0)=(if (x,i)∈s then 1 else 0) :=
      if_congr (hP i) rfl rfl
    have hsum := Fintype.sum_equiv (c j x)
      (fun i=>if (e j x,c j x i)∈s then (1:ℝ) else 0)
      (fun i=>if (e j x,i)∈s then (1:ℝ) else 0) (fun _=>rfl)
    rw [←hsum]
    exact Finset.sum_congr rfl (fun i _=>eq i)
  have hConst := ae_const_of_indexed_gap μ hGap (finiteFiberCount s) hP hinv
  obtain ⟨x,hx⟩ := hConst.exists
  have hx' : finiteFiberCount s x=(Fintype.card K:ℝ)*(μ.prod (finiteUniform K)).real s :=
    hx.trans (finiteFiberCount_integral μ hs)
  rw [finiteFiberCount_integer] at hx'
  have hcard : 0<(Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : 0<(Finset.univ.filter (fun i=>(x,i)∈s)).card := by exact_mod_cast hx' ▸ mul_pos hcard hpos
  have h1 : (1:ℝ)≤((Finset.univ.filter (fun i=>(x,i)∈s)).card:ℝ) := by exact_mod_cast hm
  rw [hx'] at h1
  simpa [one_div] using (div_le_iff₀ hcard).mpr (by simpa [mul_comm] using h1 :
    1≤(μ.prod (finiteUniform K)).real s*(Fintype.card K:ℝ))

end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.invariant_event_minimal_mass

open Set Function MeasureTheory MeasurableSpace
open scoped Classical
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap

variable {Ω J : Type*} [MeasurableSpace Ω]

def InvariantEvent (ρ : Measure Ω) (g : J→Ω→Ω) (s : Set Ω) : Prop :=
  MeasurableSet s ∧ ∀ j,∀ᵐ z ∂ρ,g j z∈s ↔ z∈s

namespace InvariantEvent

variable {ρ : Measure Ω} {g : J→Ω→Ω} {s t : Set Ω}

theorem full : InvariantEvent ρ g Set.univ :=
  ⟨MeasurableSet.univ,fun _=>ae_of_all _ (fun _=>by simp)⟩

theorem diff (hs : InvariantEvent ρ g s) (ht : InvariantEvent ρ g t) :
    InvariantEvent ρ g (s\t) := by
  refine ⟨hs.1.diff ht.1,?_⟩
  intro j
  filter_upwards [hs.2 j,ht.2 j] with x hx hxx
  exact and_congr hx (not_congr hxx)

theorem iUnion [Countable L] (A : L→Set Ω) (hA : ∀ i,InvariantEvent ρ g (A i)) :
    InvariantEvent ρ g (⋃ i,A i) := by
  refine ⟨MeasurableSet.iUnion (fun i=>(hA i).1),?_⟩
  intro j
  filter_upwards [ae_all_iff.mpr (fun i=>(hA i).2 j)] with x hx
  simp only [Set.mem_iUnion]
  exact exists_congr hx

end InvariantEvent

structure InvariantPieces (ρ : Measure Ω) (g : J→Ω→Ω) (n : ℕ) where
  part : Fin n→Set Ω
  inv : ∀ i,InvariantEvent ρ g (part i)
  pos : ∀ i,0<ρ.real (part i)
  disj : Pairwise (Disjoint on part)

namespace InvariantPieces

variable {ρ : Measure Ω} {g : J→Ω→Ω} {n : ℕ}

def one [IsProbabilityMeasure ρ] : InvariantPieces ρ g 1 where
  part _ := Set.univ
  inv _ := InvariantEvent.full
  pos _ := by simp
  disj i j h := (h (Subsingleton.elim i j)).elim

def append (A : InvariantPieces ρ g n) (s : Set Ω) (hs : InvariantEvent ρ g s)
    (hp : 0<ρ.real s) (hd : ∀ i,Disjoint (A.part i) s) :
    InvariantPieces ρ g (n+1) where
  part := Fin.snoc A.part s
  inv := fun i=>Fin.lastCases (by simpa using hs) (fun j=>by simpa using A.inv j) i
  pos := fun i=>Fin.lastCases (by simpa using hp) (fun j=>by simpa using A.pos j) i
  disj := by
    intro i
    refine Fin.lastCases ?_ (fun i=>?_) i
    · intro j
      refine Fin.lastCases ?_ (fun j=>?_) j
      · exact fun h=>(h rfl).elim
      · intro _
        simpa only [onFun,Fin.snoc_last,Fin.snoc_castSucc] using (hd j).symm
    · intro j
      refine Fin.lastCases ?_ (fun j=>?_) j
      · intro _
        simpa only [onFun,Fin.snoc_last,Fin.snoc_castSucc] using hd i
      · intro e
        simpa only [onFun,Fin.snoc_castSucc] using A.disj (fun hij=>e (congrArg Fin.castSucc hij))

def trim (A : InvariantPieces ρ g n) (r : Fin n) (s : Set Ω) (hsub : s⊆A.part r)
    (hs : InvariantEvent ρ g s) (hp : 0<ρ.real s) : InvariantPieces ρ g n where
  part := Function.update A.part r s
  inv i := by
    by_cases h : i=r
    · simpa [h] using hs
    · simpa [Function.update_of_ne h] using A.inv i
  pos i := by
    by_cases h : i=r
    · simpa [h] using hp
    · simpa [Function.update_of_ne h] using A.pos i
  disj := by
    intro i j h
    have hsub' (i : Fin n) : Function.update A.part r s i⊆A.part i := by
      by_cases h : i=r
      · simpa [h] using hsub
      · simp [Function.update_of_ne h]
    exact (A.disj h).mono (hsub' i) (hsub' j)

def split (A : InvariantPieces ρ g n) (r : Fin n) (s : Set Ω) (hsub : s⊆A.part r)
    (hs : InvariantEvent ρ g s) (hp : 0<ρ.real s) (hp' : 0<ρ.real (A.part r\s)) :
    InvariantPieces ρ g (n+1) :=
  (A.trim r s hsub hs hp).append (A.part r\s) ((A.inv r).diff hs) hp' (fun i=>by
    by_cases hi : i=r
    · simpa [trim,hi] using (Set.disjoint_sdiff_right : Disjoint s (A.part r\s))
    · have H : Disjoint (A.part i) (A.part r\s) := (A.disj hi).mono_right Set.sdiff_subset
      simpa [trim,Function.update_of_ne hi] using H)

end InvariantPieces

theorem exists_maximal_invariant_pieces (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (g : J→Ω→Ω) (k : ℕ) (hk : 0<k)
    (hmin : ∀ s,InvariantEvent ρ g s→0<ρ.real s→(k:ℝ)⁻¹≤ρ.real s) :
    ∃ (n : ℕ),0<n ∧ n≤k ∧ ∃ A : InvariantPieces ρ g n,
      ρ.real ((⋃ i,A.part i)ᶜ)=0 ∧
      ∀ i s,s⊆A.part i→InvariantEvent ρ g s→ρ.real s=0 ∨ ρ.real (A.part i\s)=0 := by
  let good := fun m=>Nonempty (InvariantPieces ρ g m)
  have hgood (m) (hm : good m) : m≤k := by
    obtain ⟨B⟩ := hm
    have H : ∑ i : Fin m,(k:ℝ)⁻¹≤∑ i,ρ.real (B.part i) :=
      Finset.sum_le_sum (fun i _=>hmin _ (B.inv i) (B.pos i))
    rw [←measureReal_iUnion_fintype B.disj (fun i=>(B.inv i).1),Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    have hρ : ρ.real (⋃ i,B.part i)≤1 := by
      exact (measureReal_mono (μ:=ρ) (subset_univ (⋃ i,B.part i))).trans (by simp)
    have hk' : 0<(k:ℝ) := by exact_mod_cast hk
    have hmk := (div_le_iff₀ hk').mp (show (m:ℝ)/(k:ℝ)≤1 by
      simpa only [div_eq_mul_inv] using H.trans hρ)
    exact_mod_cast (by simpa using hmk : (m:ℝ)≤k)
  let n := Nat.findGreatest good k
  have h1 : good 1 := ⟨InvariantPieces.one⟩
  have hn1 : 0<n := Nat.le_findGreatest (P:=good) hk h1
  have hN : good n := Nat.findGreatest_spec (P:=good) hk h1
  have hnot : ¬good (n+1) := by
    intro h
    exact (Nat.not_succ_le_self n) (Nat.le_findGreatest (P:=good) (hgood _ h) h)
  obtain ⟨A⟩ := hN
  refine ⟨n,hn1,hgood n ⟨A⟩,A,?_,?_⟩
  · by_contra H
    have hi : InvariantEvent ρ g ((⋃ i,A.part i)ᶜ) :=
      by simpa only [←Set.compl_eq_univ_sdiff] using InvariantEvent.full.diff (InvariantEvent.iUnion A.part A.inv)
    have hd (i : Fin n) : Disjoint (A.part i) ((⋃ j,A.part j)ᶜ) :=
      Set.disjoint_compl_right_iff_subset.mpr (Set.subset_iUnion A.part i)
    exact hnot ⟨A.append _ hi (lt_of_le_of_ne measureReal_nonneg (Ne.symm H)) hd⟩
  · intro i s hsub hs
    by_contra! h
    exact hnot ⟨A.split i s hsub hs (lt_of_le_of_ne measureReal_nonneg h.1.symm)
      (lt_of_le_of_ne measureReal_nonneg h.2.symm)⟩

end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.exists_maximal_invariant_pieces

open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal RealInnerProductSpace Topology
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap

open DyadicSpectralGap (finiteUniform)
variable {X K E : Type*} [MeasurableSpace X] [Fintype K] [Nonempty K]
  [MeasurableSpace K] [MeasurableSingletonClass K]

local instance euclideanFiberMS (K : Type*) [Fintype K] : MeasurableSpace (EuclideanSpace ℝ K) := borel _
local instance euclideanFiberBorel (K : Type*) [Fintype K] : BorelSpace (EuclideanSpace ℝ K) := ⟨rfl⟩

def fiberRoot (K : Type*) [Fintype K] : ℝ := Real.sqrt (Fintype.card K:ℝ)

omit [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem fiberRoot_pos : 0<fiberRoot K := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)

def normalizedFiber (f : X×K→ℝ) (x : X) : EuclideanSpace ℝ K :=
  WithLp.toLp 2 (fun i=>f (x,i)/fiberRoot K)

def unnormalizedFiber (F : X→EuclideanSpace ℝ K) (z : X×K) : ℝ :=
  fiberRoot K*F z.1 z.2

omit [MeasurableSpace X] [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem normalizedFiber_unnormalizedFiber (F : X→EuclideanSpace ℝ K) (x : X) :
    normalizedFiber (unnormalizedFiber F) x=F x := by
  ext i
  change (fiberRoot K*F x i)/fiberRoot K=F x i
  field_simp [(fiberRoot_pos (K:=K)).ne']

omit [MeasurableSpace X] [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem normalizedFiber_sub (f g : X×K→ℝ) (x : X) :
    normalizedFiber (f-g) x=normalizedFiber f x-normalizedFiber g x := by
  ext i
  exact sub_div _ _ _

omit [Nonempty K] [MeasurableSingletonClass K] in
theorem normalizedFiber_measurable {f : X×K→ℝ} (hf : Measurable f) :
    Measurable (normalizedFiber f) := by
  apply (PiLp.continuous_toLp 2 (fun _ : K=>ℝ)).measurable.comp
  exact Measurable.of_eval (fun i=>(hf.comp (measurable_id.prodMk measurable_const)).div_const _)

omit [Nonempty K] in
theorem unnormalizedFiber_measurable {F : X→EuclideanSpace ℝ K} (hF : Measurable F) :
    Measurable (unnormalizedFiber F) := by
  apply measurable_const.mul
  have ev : Measurable fun z : (EuclideanSpace ℝ K)×K=>z.1 z.2 := by
    intro S hS
    have eq : (fun z : (EuclideanSpace ℝ K)×K=>z.1 z.2) ⁻¹' S=
        ⋃ i : K,((fun v : EuclideanSpace ℝ K=>v i) ⁻¹' S) ×ˢ ({i}:Set K) := by
      ext ⟨v,i⟩
      simp
    rw [eq]
    exact MeasurableSet.iUnion (fun i=>(((continuous_apply i).comp
      (PiLp.continuous_ofLp 2 (fun _ : K=>ℝ))).measurable hS).prod (measurableSet_singleton _))
  exact ev.comp ((hF.comp measurable_fst).prodMk measurable_snd)

omit [MeasurableSpace X] [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem normalizedFiber_inner_point (f g : X×K→ℝ) (x : X) :
    ⟪normalizedFiber f x,normalizedFiber g x⟫=
      (Fintype.card K:ℝ)⁻¹*∑ i,f (x,i)*g (x,i) := by
  rw [PiLp.inner_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply',RCLike.conj_to_real]
  change f (x,i)/fiberRoot K*(g (x,i)/fiberRoot K)=_
  rw [←mul_div_mul_comm,←pow_two,show (fiberRoot K)^2=(Fintype.card K:ℝ) from Real.sq_sqrt (by positivity)]
  ring

theorem normalizedFiber_integral_inner (μ : Measure X) [IsProbabilityMeasure μ]
    (f g : X×K→ℝ) (h : Integrable (fun z=>f z*g z) (μ.prod (finiteUniform K))) :
    (∫ x,⟪normalizedFiber f x,normalizedFiber g x⟫ ∂μ)=
      ∫ z,f z*g z ∂μ.prod (finiteUniform K) := by
  rw [integral_prod _ h]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>(normalizedFiber_inner_point f g x).trans (finiteUniform_integral _).symm)

theorem normalizedFiber_memLp_two (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X×K→ℝ} (hf : Measurable f) (h : MemLp f 2 (μ.prod (finiteUniform K))) :
    MemLp (normalizedFiber f) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (normalizedFiber_measurable hf).aestronglyMeasurable]
  have hF := (h.integrable_sq).integral_prod_left
  have hE : ∀ x,‖normalizedFiber f x‖^2=∫ i,f (x,i)^2 ∂finiteUniform K := by
    intro x
    rw [←real_inner_self_eq_norm_sq,normalizedFiber_inner_point,finiteUniform_integral]
    simp only [pow_two]
  simp only [hE]
  exact hF

theorem normalizedFiber_integral_norm_sq (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X×K→ℝ) (h : MemLp f 2 (μ.prod (finiteUniform K))) :
    (∫ x,‖normalizedFiber f x‖^2 ∂μ)=∫ z,(f z)^2 ∂μ.prod (finiteUniform K) := by
  simpa only [real_inner_self_eq_norm_sq,pow_two] using
    normalizedFiber_integral_inner μ f f (by simpa only [pow_two] using h.integrable_sq)

def fiberPerm (p : Equiv.Perm K) : EuclideanSpace ℝ K≃ₗᵢ[ℝ]EuclideanSpace ℝ K :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p.symm

omit [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem fiberPerm_eval (p : Equiv.Perm K) (v : EuclideanSpace ℝ K) (i : K) :
    fiberPerm p v i=v (p i) := rfl

omit [Nonempty K] in
theorem normalizedFiber_skew (f : X×K→ℝ) (e : X≃ᵐX) (c : X→Equiv.Perm K)
    [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)] (hc : Measurable c)
    (x : X) :
    normalizedFiber (f ∘ finiteSkewEquiv e c hc) x=
      fiberPerm (c x) (normalizedFiber f (e x)) := by
  ext i
  rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def unitize (one : E) (v : E) : E := if v=0 then one else ‖v‖⁻¹ • v

theorem measurable_unitize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (one : E) :
    Measurable (unitize one) := by
  exact measurable_const.ite (measurableSet_singleton 0) (measurable_norm.inv.smul measurable_id)

theorem unitize_norm (one : E) (ho : ‖one‖=1) (v : E) : ‖unitize one v‖=1 := by
  by_cases hv : v=0
  · simp [unitize,hv,ho]
  · have hp := norm_pos_iff.mpr hv
    rw [unitize,ite_eq_right hv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne']

theorem unitize_error (one : E) (ho : ‖one‖=1) (v : E) :
    ‖unitize one v-v‖=|‖v‖-1| := by
  by_cases hv : v=0
  · simp [unitize,hv,ho]
  · have hp := norm_pos_iff.mpr hv
    rw [unitize,ite_eq_right hv,show (‖v‖⁻¹ • v-v)=(‖v‖⁻¹-1) • v from by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
    calc
      _=|(‖v‖⁻¹-1)*‖v‖| := by rw [abs_mul,abs_of_nonneg hp.le]
      _=_ := by rw [sub_mul,inv_mul_cancel₀ hp.ne',one_mul,abs_sub_comm]

end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.normalizedFiber_memLp_two
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.unitize_error


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal RealInnerProductSpace Topology
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap

open DyadicSpectralGap (finiteUniform)
variable {X K : Type*} [MeasurableSpace X] [Fintype K] [Nonempty K]
  [MeasurableSpace K] [MeasurableSingletonClass K]

local instance (K : Type*) [Fintype K] : MeasurableSpace (EuclideanSpace ℝ K) := euclideanFiberMS K
local instance (K : Type*) [Fintype K] : BorelSpace (EuclideanSpace ℝ K) := euclideanFiberBorel K

theorem integral_real_centered (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X→ℝ) (hf : MemLp f 2 μ) (a : ℝ) :
    (∫ x,(f x-a)^2 ∂μ)=(∫ x,(f x)^2 ∂μ)-2*a*(∫ x,f x ∂μ)+a^2 := by
  have hi := hf.integrable one_le_two
  have h₂ := hf.integrable_sq
  simp_rw [show ∀ x,(f x-a)^2=(f x)^2-(2*a)*f x+a^2 from fun x=>by ring]
  change (∫ x,((fun y=>f y^2)-(fun y=>2*a*f y)) x+a^2 ∂μ)=_
  rw [integral_add (h₂.sub (hi.const_mul _)) (integrable_const _)]
  simp only [Pi.sub_apply]
  rw [integral_sub h₂ (hi.const_mul _),integral_const_mul,integral_const]
  simp

theorem normalized_radius_error (μ : Measure X) [IsProbabilityMeasure μ] (r : X→ℝ)
    (h₂ : MemLp r 2 μ) (hpos : ∀ x,0≤r x) (hunit : (∫ x,(r x)^2 ∂μ)=1) :
    (∫ x,(r x-1)^2 ∂μ)≤2*(∫ x,(r x-(∫ y,r y ∂μ))^2 ∂μ) := by
  let m := ∫ x,r x ∂μ
  have hm0 : 0≤m := integral_nonneg hpos
  have hvar : 0≤∫ x,(r x-m)^2 ∂μ := integral_nonneg (fun _=>sq_nonneg _)
  rw [integral_real_centered μ r h₂ m,hunit] at hvar
  change 0≤1-2*m*m+m^2 at hvar
  have hm1 : m≤1 := by nlinarith
  rw [integral_real_centered μ r h₂ 1,integral_real_centered μ r h₂ m,hunit]
  change 1-2*1*m+1^2≤2*(1-2*m*m+m^2)
  nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hm1)]

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}

def lpRep (u : Lp ℝ 2 ρ) : Ω→ℝ := (Lp.aestronglyMeasurable u).mk u

theorem lpRep_measurable (u : Lp ℝ 2 ρ) : Measurable (lpRep u) :=
  (Lp.aestronglyMeasurable u).measurable_mk

theorem lpRep_ae (u : Lp ℝ 2 ρ) : (⇑u)=ᵐ[ρ] lpRep u := (Lp.aestronglyMeasurable u).ae_eq_mk

theorem lpRep_memLp (u : Lp ℝ 2 ρ) : MemLp (lpRep u) 2 ρ :=
  (memLp_congr_ae (lpRep_ae u)).mp (Lp.memLp u)

theorem lpRep_inner (u v : Lp ℝ 2 ρ) : ⟪u,v⟫=∫ z,lpRep u z*lpRep v z ∂ρ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lpRep_ae u,lpRep_ae v] with z hz hw
  rw [hz,hw,RCLike.inner_apply',RCLike.conj_to_real]

theorem lpRep_norm_sq (u : Lp ℝ 2 ρ) : ‖u‖^2=∫ z,(lpRep u z)^2 ∂ρ := by
  simpa only [real_inner_self_eq_norm_sq,pow_two] using lpRep_inner u u

theorem lpRep_sub_ae (u v : Lp ℝ 2 ρ) : lpRep (u-v)=ᵐ[ρ] lpRep u-lpRep v := by
  filter_upwards [lpRep_ae (u-v),Lp.coeFn_sub u v,lpRep_ae u,lpRep_ae v] with z a b c d
  simp only [Pi.sub_apply] at b ⊢
  rw [←a,b,c,d]
    
theorem lpRep_koopman_ae (E : Ω≃ᵐΩ) (hE : MeasurePreserving E ρ ρ) (u : Lp ℝ 2 ρ) :
    lpRep (koopmanEquiv ρ E hE u)=ᵐ[ρ] lpRep u ∘ E := by
  exact (lpRep_ae _).symm.trans ((koopmanEquiv_ae ρ E hE u).trans
    (hE.quasiMeasurePreserving.ae_eq_comp (lpRep_ae u)))

theorem lpRep_toLp_ae {f : Ω→ℝ} (h : MemLp f 2 ρ) : lpRep (h.toLp f)=ᵐ[ρ] f :=
  (lpRep_ae _).symm.trans (h.coeFn_toLp)

theorem lp_norm_sub_of_reps (u v : Lp ℝ 2 ρ) : ‖u-v‖^2=∫ z,(lpRep u z-lpRep v z)^2 ∂ρ := by
  rw [lpRep_norm_sq]
  exact integral_congr_ae ((lpRep_sub_ae u v).mono (fun z hz=>congrArg (fun r : ℝ=>r^2) hz))

theorem unit_fiber_representative_memLp (μ : Measure X) [IsProbabilityMeasure μ]
    {F : X→EuclideanSpace ℝ K} (hf : Measurable F) (hn : ∀ x,‖F x‖=1) :
    MemLp (unnormalizedFiber F) 2 (μ.prod (finiteUniform K)) := by
  apply MemLp.of_bound (unnormalizedFiber_measurable hf).aestronglyMeasurable (fiberRoot K)
  apply ae_of_all
  intro z
  unfold unnormalizedFiber
  rw [norm_mul,Real.norm_eq_abs (fiberRoot K),abs_of_nonneg (fiberRoot_pos (K:=K)).le]
  apply mul_le_of_le_one_right (fiberRoot_pos (K:=K)).le
  have hx : ‖F z.1 z.2‖^2≤∑ i,‖F z.1 i‖^2 := by
    exact Finset.single_le_sum (f:=fun i=>‖F z.1 i‖^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ z.2)
  rw [←EuclideanSpace.norm_sq_eq,hn z.1,one_pow] at hx
  nlinarith [norm_nonneg (F z.1 z.2)]

theorem normalizedFiber_lp_norm (μ : Measure X) [IsProbabilityMeasure μ]
    (u : Lp ℝ 2 (μ.prod (finiteUniform K))) :
    (∫ x,‖normalizedFiber (lpRep u) x‖^2 ∂μ)=‖u‖^2 :=
  (normalizedFiber_integral_norm_sq μ _ (lpRep_memLp u)).trans (lpRep_norm_sq u).symm

theorem normalizedFiber_lp_inner (μ : Measure X) [IsProbabilityMeasure μ]
    (u v : Lp ℝ 2 (μ.prod (finiteUniform K))) :
    (∫ x,⟪normalizedFiber (lpRep u) x,normalizedFiber (lpRep v) x⟫ ∂μ)=⟪u,v⟫ := by
  refine (normalizedFiber_integral_inner μ _ _ ?_).trans (lpRep_inner u v).symm
  have h := MeasureTheory.L2.integrable_inner (𝕜:=ℝ) u v
  apply h.congr (EventuallyEq.symm ?_)
  filter_upwards [lpRep_ae u,lpRep_ae v] with z hz hw
  simp [hz,hw,mul_comm]

theorem normalizedFiber_lp_sub (μ : Measure X) [IsProbabilityMeasure μ]
    (u v : Lp ℝ 2 (μ.prod (finiteUniform K))) :
    (∫ x,‖normalizedFiber (lpRep u) x-normalizedFiber (lpRep v) x‖^2 ∂μ)=‖u-v‖^2 := by
  rw [lp_norm_sub_of_reps]
  simp_rw [←normalizedFiber_sub]
  exact normalizedFiber_integral_norm_sq μ _ ((lpRep_memLp u).sub (lpRep_memLp v))

omit [Nonempty K] in
theorem normalizedFiber_lpRep_comp (μ : Measure X) [IsProbabilityMeasure μ]
    (e : X≃ᵐX) (he : MeasurePreserving e μ μ) (c : X→Equiv.Perm K)
    [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)] (hc : Measurable c)
    (u : Lp ℝ 2 (μ.prod (finiteUniform K))) :
    normalizedFiber (lpRep (koopmanEquiv _ (finiteSkewEquiv e c hc)
        (finiteSkewEquiv_preserving μ e he c hc) u))=ᵐ[μ]
      (fun x=>fiberPerm (c x) (normalizedFiber (lpRep u) (e x))) := by
  have h := lpRep_koopman_ae (finiteSkewEquiv e c hc) (finiteSkewEquiv_preserving μ e he c hc) u
  have hm : MeasurableSet {z | lpRep (koopmanEquiv _ (finiteSkewEquiv e c hc)
      (finiteSkewEquiv_preserving μ e he c hc) u) z=(lpRep u ∘ finiteSkewEquiv e c hc) z} :=
    measurableSet_eq_fun (lpRep_measurable _) ((lpRep_measurable _).comp (finiteSkewEquiv e c hc).measurable)
  filter_upwards [(finiteProduct_ae_iff_all hm).mp h] with x hx
  rw [←normalizedFiber_skew (lpRep u) e c hc x]
  ext i
  exact congrArg (fun r : ℝ=>r/fiberRoot K) (hx i)

end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.normalized_radius_error
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.normalizedFiber_lpRep_comp


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal RealInnerProductSpace Topology
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap

open DyadicSpectralGap (finiteUniform)
variable {X K J : Type*} [MeasurableSpace X] [Fintype K] [Nonempty K]
  [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype J]
  [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)]

local instance (K : Type*) [Fintype K] : MeasurableSpace (EuclideanSpace ℝ K) := euclideanFiberMS K
local instance (K : Type*) [Fintype K] : BorelSpace (EuclideanSpace ℝ K) := euclideanFiberBorel K

structure PhysicalLiftFamily (μ : Measure X) (K J : Type*) [MeasurableSpace K]
    [MeasurableSpace (Equiv.Perm K)] [Fintype J] where
  e : J→X≃ᵐX
  ePres : ∀ j,MeasurePreserving (e j) μ μ
  c : J→X→Equiv.Perm K
  cMeas : ∀ j,Measurable (c j)
  baseConstant : ℝ
  basePositive : 0<baseConstant
  baseGap : IndexedScalarGap μ (fun j=>e j) baseConstant

namespace PhysicalLiftFamily

variable (μ : Measure X) [IsProbabilityMeasure μ] (T : PhysicalLiftFamily μ K J)

abbrev LiftLp := Lp ℝ 2 (μ.prod (finiteUniform K))

def op (j : J) : LiftLp (K:=K) μ≃ₗᵢ[ℝ]LiftLp (K:=K) μ :=
  koopmanEquiv _ (finiteSkewEquiv (T.e j) (T.c j) (T.cMeas j))
    (finiteSkewEquiv_preserving μ (T.e j) (T.ePres j) (T.c j) (T.cMeas j))

abbrev row (f : LiftLp (K:=K) μ) := normalizedFiber (lpRep f)

def baseUnit : EuclideanSpace ℝ K := EuclideanSpace.single (Classical.choice inferInstance) 1

omit [MeasurableSpace K] [MeasurableSingletonClass K] [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)] in
theorem baseUnit_norm : ‖(baseUnit : EuclideanSpace ℝ K)‖=1 := by simp [baseUnit]

def unitRow (f : LiftLp (K:=K) μ) : X→EuclideanSpace ℝ K :=
  fun x=>unitize baseUnit (row μ f x)

omit [MeasurableSingletonClass K] [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)] [IsProbabilityMeasure μ] in
theorem unitRow_measurable (f : LiftLp (K:=K) μ) : Measurable (unitRow μ f) :=
  (measurable_unitize _).comp (normalizedFiber_measurable (lpRep_measurable f))

omit [MeasurableSingletonClass K] [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)] [IsProbabilityMeasure μ] in
theorem unitRow_norm (f : LiftLp (K:=K) μ) (x : X) : ‖unitRow μ f x‖=1 :=
  unitize_norm _ baseUnit_norm _

def unitVector (f : LiftLp (K:=K) μ) : LiftLp (K:=K) μ :=
  (unit_fiber_representative_memLp μ (unitRow_measurable μ f) (unitRow_norm μ f)).toLp
    (unnormalizedFiber (unitRow μ f))

omit [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)] in
theorem unitVector_row (f : LiftLp (K:=K) μ) :
    row μ (unitVector μ f)=ᵐ[μ] unitRow μ f := by
  have h := lpRep_toLp_ae (unit_fiber_representative_memLp μ (unitRow_measurable μ f) (unitRow_norm μ f))
  have hm := measurableSet_eq_fun (lpRep_measurable (unitVector μ f))
    (unnormalizedFiber_measurable (unitRow_measurable μ f))
  filter_upwards [(finiteProduct_ae_iff_all hm).mp h] with x hx
  have hr : row μ (unitVector μ f) x=normalizedFiber (unnormalizedFiber (unitRow μ f)) x := by
    ext i
    exact congrArg (fun r : ℝ=>r/fiberRoot K) (hx i)
  exact hr.trans (normalizedFiber_unnormalizedFiber _ _)

omit [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)] in
theorem unitVector_norm (f : LiftLp (K:=K) μ) : ‖unitVector μ f‖=1 := by
  have hw := normalizedFiber_lp_norm μ (unitVector μ f)
  have h : (∫ x,‖row μ (unitVector μ f) x‖^2 ∂μ)=1 := by
    rw [←show (∫ _x : X,(1:ℝ) ∂μ)=1 by simp]
    apply integral_congr_ae
    filter_upwards [unitVector_row μ f] with x hx
    rw [hx,unitRow_norm,one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow,←hw]; exact h)

omit [Nonempty K] in
theorem op_row (j : J) (f : LiftLp (K:=K) μ) :
    row μ (T.op μ j f)=ᵐ[μ] (fun x=>fiberPerm (T.c j x) (row μ f (T.e j x))) :=
  normalizedFiber_lpRep_comp μ (T.e j) (T.ePres j) (T.c j) (T.cMeas j) f

def radius (f : LiftLp (K:=K) μ) (x : X) : ℝ := ‖row μ f x‖

omit [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)] in
theorem radius_memLp (f : LiftLp (K:=K) μ) : MemLp (radius μ f) 2 μ :=
  (normalizedFiber_memLp_two μ (lpRep_measurable f) (lpRep_memLp f)).norm

theorem radius_move_bound (f : LiftLp (K:=K) μ) (j : J) :
    (∫ x,(radius μ f (T.e j x)-radius μ f x)^2 ∂μ)≤‖T.op μ j f-f‖^2 := by
  rw [←normalizedFiber_lp_sub μ (T.op μ j f) f]
  have h := radius_memLp μ f
  apply integral_mono_ae (((h.comp_measurePreserving (T.ePres j)).sub h).integrable_sq)
    (((normalizedFiber_memLp_two μ (lpRep_measurable _) (lpRep_memLp (T.op μ j f))).sub
      (normalizedFiber_memLp_two μ (lpRep_measurable _) (lpRep_memLp f))).norm.integrable_sq)
  filter_upwards [T.op_row μ j f] with x hx
  change (‖row μ f (T.e j x)‖-‖row μ f x‖)^2≤‖row μ (T.op μ j f) x-row μ f x‖^2
  rw [hx,←(fiberPerm (T.c j x)).norm_map (row μ f (T.e j x))]
  simpa only [sq_abs] using
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr
      (abs_norm_sub_norm_le (fiberPerm (T.c j x) (row μ f (T.e j x))) (row μ f x))

theorem unitVector_error (f : LiftLp (K:=K) μ) (hf : ‖f‖=1) :
    ‖unitVector μ f-f‖^2≤2*T.baseConstant*∑ j,‖T.op μ j f-f‖^2 := by
  rw [←normalizedFiber_lp_sub]
  have H : (∫ x,‖row μ (unitVector μ f) x-row μ f x‖^2 ∂μ)=∫ x,(radius μ f x-1)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [unitVector_row μ f] with x hx
    rw [hx,unitRow,unitize_error _ baseUnit_norm,sq_abs]
    rfl
  have hr : (∫ x,(radius μ f x)^2 ∂μ)=1 := by
    change (∫ x,‖normalizedFiber (lpRep f) x‖^2 ∂μ)=1
    rw [normalizedFiber_lp_norm,hf,one_pow]
  rw [H]
  calc
    _ ≤ 2*(∫ x,(radius μ f x-(∫ y,radius μ f y ∂μ))^2 ∂μ) :=
      normalized_radius_error μ _ (radius_memLp μ f) (fun _=>norm_nonneg _) hr
    _ ≤ 2*(T.baseConstant*∑ j,∫ x,(radius μ f (T.e j x)-radius μ f x)^2 ∂μ) :=
      mul_le_mul_of_nonneg_left (T.baseGap _ (radius_memLp μ f)) (by positivity)
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun j _=>T.radius_move_bound μ f j))
        (mul_nonneg (show (0:ℝ)≤2 by norm_num) T.basePositive.le)

theorem unit_move_error (f : LiftLp (K:=K) μ) (j : J) :
    ‖T.op μ j (unitVector μ f)-unitVector μ f‖^2≤
      3*(2*‖unitVector μ f-f‖^2+‖T.op μ j f-f‖^2) := by
  have he : T.op μ j (unitVector μ f)-unitVector μ f=
      T.op μ j (unitVector μ f-f)+(T.op μ j f-f)+(f-unitVector μ f) := by
    rw [map_sub]
    abel
  have htriangle :
      ‖T.op μ j (unitVector μ f)-unitVector μ f‖≤
        ‖unitVector μ f-f‖+‖T.op μ j f-f‖+‖unitVector μ f-f‖ := by
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (le_refl _)).trans ?_)
    rw [(T.op μ j).norm_map,norm_sub_rev f]
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htriangle
  nlinarith [sq_nonneg (‖unitVector μ f-f‖-‖T.op μ j f-f‖)]

end PhysicalLiftFamily
end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.PhysicalLiftFamily.unitVector_error
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.PhysicalLiftFamily.unit_move_error


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal RealInnerProductSpace Topology
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap

open DyadicSpectralGap (finiteUniform)
variable {X K J : Type*} [MeasurableSpace X] [Fintype K] [Nonempty K]
  [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype J]
  [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)]

local instance (K : Type*) [Fintype K] : MeasurableSpace (EuclideanSpace ℝ K) := euclideanFiberMS K
local instance (K : Type*) [Fintype K] : BorelSpace (EuclideanSpace ℝ K) := euclideanFiberBorel K

theorem finiteLift_inner_diff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c d : H) (hb : ‖b‖=1) (hc : ‖c‖=1) :
    |⟪a,b⟫-⟪c,d⟫|≤‖a-c‖+‖b-d‖ := by
  rw [show ⟪a,b⟫-⟪c,d⟫=⟪a-c,b⟫+⟪c,b-d⟫ from by rw [inner_sub_left,inner_sub_right]; ring]
  exact (abs_add_le _ _).trans (by
    simpa only [hb,hc,mul_one,one_mul] using
      add_le_add (abs_real_inner_le_norm (a-c) b) (abs_real_inner_le_norm c (b-d)))

namespace PhysicalLiftFamily

variable (μ : Measure X) [IsProbabilityMeasure μ] (T : PhysicalLiftFamily μ K J)

def unitPair (f g : LiftLp (K:=K) μ) (x : X) : ℝ := ⟪unitRow μ f x,unitRow μ g x⟫

omit [MeasurableSingletonClass K] [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)] [IsProbabilityMeasure μ] in
theorem unitPair_measurable (f g : LiftLp (K:=K) μ) : Measurable (unitPair μ f g) :=
  continuous_inner.measurable.comp ((unitRow_measurable μ f).prodMk (unitRow_measurable μ g))

omit [MeasurableSingletonClass K] [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)] in
theorem unitPair_memLp (f g : LiftLp (K:=K) μ) : MemLp (unitPair μ f g) 2 μ := by
  refine MemLp.of_bound (unitPair_measurable μ f g).aestronglyMeasurable 1 (ae_of_all _ (fun x=>?_))
  simpa only [unitPair,Real.norm_eq_abs,unitRow_norm,one_mul] using
    abs_real_inner_le_norm (unitRow μ f x) (unitRow μ g x)

omit [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)] in
theorem unitPair_mean (f g : LiftLp (K:=K) μ) :
    (∫ x,unitPair μ f g x ∂μ)=⟪unitVector μ f,unitVector μ g⟫ := by
  rw [←normalizedFiber_lp_inner μ (unitVector μ f) (unitVector μ g)]
  apply integral_congr_ae
  filter_upwards [unitVector_row μ f,unitVector_row μ g] with x hx hy
  change _=⟪row μ (unitVector μ f) x,row μ (unitVector μ g) x⟫
  rw [hx,hy]
  rfl

theorem unitPair_energy (f g : LiftLp (K:=K) μ) (j : J) :
    (∫ x,(unitPair μ f g (T.e j x)-unitPair μ f g x)^2 ∂μ)≤
      2*(‖T.op μ j (unitVector μ f)-unitVector μ f‖^2+
         ‖T.op μ j (unitVector μ g)-unitVector μ g‖^2) := by
  rw [←normalizedFiber_lp_sub μ (T.op μ j (unitVector μ f)) (unitVector μ f),
    ←normalizedFiber_lp_sub μ (T.op μ j (unitVector μ g)) (unitVector μ g)]
  let a := fun x=>‖row μ (T.op μ j (unitVector μ f)) x-row μ (unitVector μ f) x‖
  let d := fun x=>‖row μ (T.op μ j (unitVector μ g)) x-row μ (unitVector μ g) x‖
  have hR (u v : LiftLp (K:=K) μ) : Integrable (fun x=>‖row μ u x-row μ v x‖^2) μ :=
    (((normalizedFiber_memLp_two μ (lpRep_measurable _) (lpRep_memLp u)).sub
      (normalizedFiber_memLp_two μ (lpRep_measurable _) (lpRep_memLp v))).norm.integrable_sq)
  have ha : Integrable (fun x=>(a x)^2) μ := hR _ _
  have hd : Integrable (fun x=>(d x)^2) μ := hR _ _
  have hb := unitPair_memLp μ f g
  change (∫ x,(unitPair μ f g (T.e j x)-unitPair μ f g x)^2 ∂μ)≤
    2*((∫ x,(a x)^2 ∂μ)+(∫ x,(d x)^2 ∂μ))
  have hsum : (∫ x,2*((a x)^2+(d x)^2) ∂μ)=2*((∫ x,(a x)^2 ∂μ)+(∫ x,(d x)^2 ∂μ)) := by
    rw [integral_const_mul,integral_add ha hd]
  rw [←hsum]
  apply integral_mono_ae (((hb.comp_measurePreserving (T.ePres j)).sub hb).integrable_sq)
    ((ha.add hd).const_mul 2)
  have hF (u : LiftLp (K:=K) μ) := (T.ePres j).quasiMeasurePreserving.ae_eq_comp (unitVector_row μ u)
  filter_upwards [T.op_row μ j (unitVector μ f),T.op_row μ j (unitVector μ g),hF f,hF g,
    unitVector_row μ f,unitVector_row μ g] with x hxf hxg hmf hmg hf hg
  change _≤2*(‖row μ (T.op μ j (unitVector μ f)) x-row μ (unitVector μ f) x‖^2+
    ‖row μ (T.op μ j (unitVector μ g)) x-row μ (unitVector μ g) x‖^2)
  rw [hxf,hxg,show row μ (unitVector μ f) (T.e j x)=unitRow μ f (T.e j x) from hmf,
    show row μ (unitVector μ g) (T.e j x)=unitRow μ g (T.e j x) from hmg,hf,hg]
  let e' := fiberPerm (T.c j x)
  let A := e' (unitRow μ f (T.e j x))
  let B := e' (unitRow μ g (T.e j x))
  let C := unitRow μ f x
  let D := unitRow μ g x
  have hQ : unitPair μ f g (T.e j x)=⟪A,B⟫ := (e'.inner_map_map _ _).symm
  have hQ' : unitPair μ f g x=⟪C,D⟫ := rfl
  have hB : ‖B‖=1 := (e'.norm_map _).trans (unitRow_norm μ g _)
  have hC : ‖C‖=1 := unitRow_norm μ f _
  change (unitPair μ f g (T.e j x)-unitPair μ f g x)^2≤2*(‖A-C‖^2+‖B-D‖^2)
  rw [hQ,hQ']
  have hs := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (finiteLift_inner_diff A B C D hB hC)
  rw [sq_abs] at hs
  nlinarith [sq_nonneg (‖A-C‖-‖B-D‖)]

theorem unitPair_of_small_bank (ε : ℝ) (hε : 0<ε)
    (f g : LiftLp (K:=K) μ) (hf : ‖f‖=1) (hg : ‖g‖=1)
    (hfg : |⟪f,g⟫|≤ε)
    (hfE : ∀ j,‖T.op μ j f-f‖≤ε) (hgE : ∀ j,‖T.op μ j g-g‖≤ε) :
    (∫ x,(unitPair μ f g x)^2 ∂μ)≤
    (12*T.baseConstant*(Fintype.card J:ℝ)*(4*T.baseConstant*(Fintype.card J:ℝ)+1)+
      (1+2*Real.sqrt (2*T.baseConstant*(Fintype.card J:ℝ)))^2)*ε^2 := by
  let A := 2*T.baseConstant*(Fintype.card J:ℝ)
  have hA : 0≤A := mul_nonneg (mul_nonneg (by norm_num) T.basePositive.le) (Nat.cast_nonneg _)
  have hC := T.basePositive.le
  have huE (u : LiftLp (K:=K) μ) (hu : ‖u‖=1) (hE : ∀ j,‖T.op μ j u-u‖≤ε) :
      ‖unitVector μ u-u‖^2≤A*ε^2 := by
    refine (T.unitVector_error μ u hu).trans ?_
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>
      (sq_le_sq₀ (norm_nonneg _) hε.le).mpr (hE j))
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    simpa only [A,mul_assoc] using mul_le_mul_of_nonneg_left h (mul_nonneg (show (0:ℝ)≤2 by norm_num) hC)
  have hnorm (u : LiftLp (K:=K) μ) (hu : ‖u‖=1) (hE : ∀ j,‖T.op μ j u-u‖≤ε) :
      ‖unitVector μ u-u‖≤Real.sqrt A*ε := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg A) hε.le)).mp
    rw [mul_pow,Real.sq_sqrt hA]
    exact huE u hu hE
  have hm : |∫ x,unitPair μ f g x ∂μ|≤(1+2*Real.sqrt A)*ε := by
    rw [unitPair_mean]
    calc
      _ ≤ |⟪unitVector μ f,unitVector μ g⟫-⟪f,g⟫|+|⟪f,g⟫| := by
        simpa only [sub_add_cancel] using abs_add_le (⟪unitVector μ f,unitVector μ g⟫-⟪f,g⟫) ⟪f,g⟫
      _ ≤ ‖unitVector μ f-f‖+‖unitVector μ g-g‖+ε :=
        add_le_add (finiteLift_inner_diff _ _ _ _ (unitVector_norm μ g) hf) hfg
      _ ≤ _ := by linarith [hnorm f hf hfE,hnorm g hg hgE]
  have hE (u : LiftLp (K:=K) μ) (hu : ‖u‖=1)
      (hE : ∀ j,‖T.op μ j u-u‖≤ε) (j : J) :
      ‖T.op μ j (unitVector μ u)-unitVector μ u‖^2≤3*(2*A+1)*ε^2 := by
    have h₁ := (sq_le_sq₀ (norm_nonneg _) hε.le).mpr (hE j)
    have h₂ := huE u hu hE
    exact (T.unit_move_error μ u j).trans (by linarith)
  have hE' (j : J) : (∫ x,(unitPair μ f g (T.e j x)-unitPair μ f g x)^2 ∂μ)≤12*(2*A+1)*ε^2 :=
    (T.unitPair_energy μ f g j).trans (by linarith [hE f hf hfE j,hE g hg hgE j])
  let r := unitPair μ f g
  let m := ∫ x,r x ∂μ
  have hS : (∫ x,(r x-m)^2 ∂μ)≤T.baseConstant*(Fintype.card J:ℝ)*(12*(2*A+1)*ε^2) := by
    have h₄ := T.baseGap r (unitPair_memLp μ f g)
    have h₅ := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hE' j)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h₅
    simpa only [mul_assoc] using h₄.trans (mul_le_mul_of_nonneg_left h₅ hC)
  have hM : m^2≤((1+2*Real.sqrt A)*ε)^2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by positivity) hε.le)).mpr hm
  rw [integral_real_centered μ r (unitPair_memLp μ f g) m] at hS
  change (∫ x,(r x)^2 ∂μ)-2*m*m+m^2≤_ at hS
  change (∫ x,(r x)^2 ∂μ)≤_
  rw [show 4*T.baseConstant*(Fintype.card J:ℝ)=2*A from by dsimp [A]; ring]
  change _≤(12*T.baseConstant*(Fintype.card J:ℝ)*(2*A+1)+(1+2*Real.sqrt A)^2)*ε^2
  nlinarith

end PhysicalLiftFamily
end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.PhysicalLiftFamily.unitPair_of_small_bank


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal RealInnerProductSpace Topology
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap
namespace PhysicalLiftFamily

open DyadicSpectralGap (finiteUniform)
variable {X K J : Type*} [MeasurableSpace X] [Fintype K] [Nonempty K]
  [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype J]
  [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)]
variable (μ : Measure X) [IsProbabilityMeasure μ] (T : PhysicalLiftFamily μ K J)

theorem physical_finite_extension_relative_gap : ∃ C : ℝ,0<C ∧ RelativeLinearGap (T.op μ) C := by
  by_contra hh
  let L := Fin (Fintype.card K+1)
  let N := (Fintype.card L:ℝ)
  have hN : 0<N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  let M := 12*T.baseConstant*(Fintype.card J:ℝ)*(4*T.baseConstant*(Fintype.card J:ℝ)+1)+
    (1+2*Real.sqrt (2*T.baseConstant*(Fintype.card J:ℝ)))^2
  have hM : 0≤M := add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) T.basePositive.le) (Nat.cast_nonneg _))
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) T.basePositive.le) (Nat.cast_nonneg _)) zero_le_one))
    (sq_nonneg _)
  let B := N*N*M
  have hB : 0≤B := mul_nonneg (mul_nonneg hN.le hN.le) hM
  let t := (2*N)⁻¹
  have ht : 0<t := inv_pos.mpr (mul_pos (by norm_num) hN)
  let ε := min (1:ℝ) (t^2/(B+1))
  have hε : 0<ε := lt_min_iff.mpr ⟨zero_lt_one,div_pos (sq_pos_of_pos ht) (add_pos_of_nonneg_of_pos hB zero_lt_one)⟩
  have hTiny : B*ε^2<t^2 := by
    have h1 : ε≤1 := min_le_left _ _
    have h2 := (le_div_iff₀ (add_pos_of_nonneg_of_pos hB zero_lt_one)).mp (min_le_right (1:ℝ) (t^2/(B+1)))
    have h3 : ε^2≤ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr h1)]
    calc
      _ ≤ B*ε := mul_le_mul_of_nonneg_left h3 hB
      _ < ε*(B+1) := by nlinarith
      _ ≤ _ := h2
  obtain ⟨u,hu,huE,huIP⟩ := no_relative_gap_bank (T.op μ) hh ε hε (Fintype.card K+1)
  let F : L→L→X→ℝ := fun i j x=>if i=j then 0 else (unitPair μ (u i) (u j) x)^2
  let Q : X→ℝ := fun x=>∑ i : L,∑ j : L,F i j x
  have hF (i j : L) : Integrable (F i j) μ := by
    by_cases h : i=j
    · simp [F,h]
    · simpa [F,h] using (unitPair_memLp μ (u i) (u j)).integrable_sq
  have hFM (i j : L) : (∫ x,F i j x ∂μ)≤M*ε^2 := by
    by_cases h : i=j
    · simpa [F,h] using (mul_nonneg hM (sq_nonneg ε))
    · simpa [F,h,M] using T.unitPair_of_small_bank μ ε hε (u i) (u j) (hu i) (hu j)
        (le_of_lt (huIP i j h)) (fun l=>(huE i l).le) (fun l=>(huE j l).le)
  have hQi : Integrable Q μ := integrable_finsetSum _ (fun i _=>
    integrable_finsetSum _ (fun j _=>hF i j))
  have hQi' : (∫ x,Q x ∂μ)=∑ i : L,∑ j : L,∫ x,F i j x ∂μ := by
    unfold Q
    rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hF i j))]
    exact Finset.sum_congr rfl (fun i _=>integral_finsetSum _ (fun j _=>hF i j))
  have hSmall : (∫ x,Q x ∂μ)<t^2 := by
    rw [hQi']
    refine (Finset.sum_le_sum (g:=fun _ : L=>∑ _j : L,M*ε^2)
      (fun i _=>Finset.sum_le_sum (fun j _=>hFM i j))).trans_lt ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change N*(N*(M*ε^2))<t^2
    simpa only [B,mul_assoc] using hTiny
  obtain ⟨x,hx⟩ : ∃ x,Q x<t^2 := by
    by_contra! h
    have hle := integral_mono (integrable_const (t^2)) hQi h
    exact not_le_of_gt hSmall (by simpa using hle)
  let U : L→K→ℝ := fun i=>unitRow μ (u i) x
  have e (i j : L) : rowDot (U i) (U j)=unitPair μ (u i) (u j) x := by
    simp only [rowDot,unitPair,PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real]
    rfl
  have hDiag (i) : rowDot (U i) (U i)=1 := by
    rw [e,unitPair,real_inner_self_eq_norm_sq,unitRow_norm,one_pow]
  have hF0 (i j : L) : 0≤F i j x := by unfold F; split <;> positivity
  have hOff (i j : L) (h : i≠j) : |rowDot (U i) (U j)|≤t := by
    have hle : F i j x≤Q x :=
      (Finset.single_le_sum (f:=fun j=>F i j x) (fun j _=>hF0 i j) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f:=fun i=>∑ j : L,F i j x)
          (fun i _=>Finset.sum_nonneg (fun j _=>hF0 i j)) (Finset.mem_univ i))
    have hh' := hle.trans hx.le
    simp only [F,ite_eq_right h] at hh'
    rw [e]
    exact (sq_le_sq₀ (abs_nonneg _) ht.le).mp (by simpa only [sq_abs] using hh')
  exact almost_diagonal_rows_impossible U (by simp [L]) hDiag hOff

end PhysicalLiftFamily
end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.PhysicalLiftFamily.physical_finite_extension_relative_gap


open Set Filter MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap

open DyadicSpectralGap (finiteUniform)
universe ux uv
variable {X : Type ux} {V : Type uv} {K J : Type*} [MeasurableSpace X] [Fintype V] [Nonempty V]
  [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype K] [Nonempty K]
  [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype J]

abbrev DistinctPairs (V : Type*) := {p : V×V // p.1≠p.2}

def moveDistinctPair (p : Equiv.Perm V) (a : DistinctPairs V) : DistinctPairs V :=
  ⟨(p a.1.1,p a.1.2),p.injective.ne_iff.mpr a.2⟩

def moveOnDirection (e : X→X) (p : X→Equiv.Perm V) (z : X×V) : X×V :=
  (e z.1,p z.1 z.2)

def moveOnDirectionPair (e : X→X) (p : X→Equiv.Perm V)
    (z : X×DistinctPairs V) : X×DistinctPairs V :=
  (e z.1,moveDistinctPair (p z.1) z.2)

def moveOnDirectionLift (e : X→X) (p : X→Equiv.Perm V) (c : X→Equiv.Perm K)
    (z : (X×V)×K) : (X×V)×K :=
  (moveOnDirection e p z.1,c z.1.1 z.2)

def eventRow (S : Set ((X×V)×K)) (x : X) (v : V) (i : K) : ℝ :=
  if ((x,v),i)∈S then 1 else 0

theorem direction_label_does_not_depend_on_direction (μ : Measure X) [IsProbabilityMeasure μ]
    (e : J→X→X) (p : J→X→Equiv.Perm V) (c : J→X→Equiv.Perm K)
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)]
    (he : ∀ j,Measurable (e j)) (hp : ∀ j,Measurable (p j)) (hc : ∀ j,Measurable (c j))
    {C₁ C₂ : ℝ}
    (h₁ : IndexedScalarGap (μ.prod (finiteUniform V)) (fun j=>moveOnDirection (e j) (p j)) C₁)
    (h₂ : IndexedScalarGap (μ.prod (finiteUniform (DistinctPairs V)))
      (fun j=>moveOnDirectionPair (e j) (p j)) C₂)
    (hVK : Fintype.card K<Fintype.card V)
    (S : Set ((X×V)×K))
    (hS : InvariantEvent ((μ.prod (finiteUniform V)).prod (finiteUniform K))
      (fun j=>moveOnDirectionLift (e j) (p j) (c j)) S) :
    ∃ T : Set (X×K),MeasurableSet T ∧ ∀ᵐ x ∂μ,∀ v i,(((x,v),i)∈S ↔ (x,i)∈T) := by
  let ν := finiteUniform V
  let ν₂ := finiteUniform (DistinctPairs V)
  let v₀ : V := Classical.choice inferInstance
  have hMV (j : J) : Measurable (moveOnDirection (e j) (p j)) := by
    exact ((he j).comp measurable_fst).prodMk
      ((measurable_of_countable (fun a : Equiv.Perm V×V=>a.1 a.2)).comp
        (((hp j).comp measurable_fst).prodMk measurable_snd))
  have hMP (j : J) : Measurable (moveOnDirectionPair (e j) (p j)) := by
    exact ((he j).comp measurable_fst).prodMk
      ((measurable_of_countable (fun a : Equiv.Perm V×DistinctPairs V=>moveDistinctPair a.1 a.2)).comp
        (((hp j).comp measurable_fst).prodMk measurable_snd))
  have hML (j : J) : Measurable (moveOnDirectionLift (e j) (p j) (c j)) := by
    exact ((hMV j).comp measurable_fst).prodMk
      ((measurable_of_countable (fun a : Equiv.Perm K×K=>a.1 a.2)).comp
        (((hc j).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
  have hInv (j : J) : ∀ᵐ x ∂μ,∀ v i,
      eventRow S (e j x) (p j x v) (c j x i)=eventRow S x v i := by
    have hM : MeasurableSet {z : (X×V)×K | moveOnDirectionLift (e j) (p j) (c j) z∈S ↔ z∈S} :=
      ((hML j) hS.1).iff hS.1
    have hR := (finiteProduct_ae_iff_all hM).mp (hS.2 j)
    have hM' : MeasurableSet {z : X×V | ∀ i,moveOnDirectionLift (e j) (p j) (c j) (z,i)∈S ↔ (z,i)∈S} := by
      have eSet : {z : X×V | ∀ i,moveOnDirectionLift (e j) (p j) (c j) (z,i)∈S ↔ (z,i)∈S}=
          ⋂ i : K,{z : X×V | moveOnDirectionLift (e j) (p j) (c j) (z,i)∈S ↔ (z,i)∈S} := by
        ext z
        simp
      rw [eSet]
      exact MeasurableSet.iInter (fun i=>(measurable_id.prodMk measurable_const) hM)
    filter_upwards [(finiteProduct_ae_iff_all hM').mp hR] with x hx
    intro v i
    exact if_congr (hx v i) rfl rfl
  let D : X×V→ℝ := fun z=>rowDot (eventRow S z.1 z.2) (eventRow S z.1 z.2)
  let G : X×DistinctPairs V→ℝ :=
    fun z=>rowDot (eventRow S z.1 z.2.1.1) (eventRow S z.1 z.2.1.2)
  have hRow {Y : Type (max ux uv)} [MeasurableSpace Y] {a : Y→X} {b : Y→V}
      (ma : Measurable a) (mb : Measurable b) (i : K) :
      Measurable (fun z=>eventRow S (a z) (b z) i) :=
    measurable_const.ite (((ma.prodMk mb).prodMk measurable_const) hS.1) measurable_const
  have hD : Measurable D := Finset.measurable_sum _ (fun i _=>
    (hRow measurable_fst measurable_snd i).mul (hRow measurable_fst measurable_snd i))
  have hG : Measurable G := Finset.measurable_sum _ (fun i _=>
    (hRow measurable_fst (measurable_fst.comp (measurable_subtype_coe.comp measurable_snd)) i).mul
      (hRow measurable_fst (measurable_snd.comp (measurable_subtype_coe.comp measurable_snd)) i))
  have hp0 (x : X) (v w : V) : 0≤rowDot (eventRow S x v) (eventRow S x w) := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (by unfold eventRow; split <;> positivity) (by unfold eventRow; split <;> positivity)
  have hp1 (x : X) (v w : V) : rowDot (eventRow S x v) (eventRow S x w)≤(Fintype.card K:ℝ) := by
    calc
      _ ≤ ∑ _i : K,(1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        unfold eventRow
        split <;> split <;> norm_num
      _ = _ := by simp
  have hW (j) (x) (hx : ∀ v i,eventRow S (e j x) (p j x v) (c j x i)=eventRow S x v i) (v w : V) :
      rowDot (eventRow S (e j x) (p j x v)) (eventRow S (e j x) (p j x w))=
        rowDot (eventRow S x v) (eventRow S x w) := by
    unfold rowDot
    have hh := Fintype.sum_equiv (c j x)
      (fun i=>eventRow S (e j x) (p j x v) (c j x i)*eventRow S (e j x) (p j x w) (c j x i))
      (fun i=>eventRow S (e j x) (p j x v) i*eventRow S (e j x) (p j x w) i) (fun _=>rfl)
    rw [←hh]
    exact Finset.sum_congr rfl (fun i _=>by rw [hx v i,hx w i])
  have hDV (j : J) : (fun z=>D (moveOnDirection (e j) (p j) z))=ᵐ[μ.prod ν] D := by
    apply (finiteProduct_ae_iff_all (measurableSet_eq_fun (hD.comp (hMV j)) hD)).mpr
    exact (hInv j).mono (fun x hx v=>hW j x hx v v)
  have hGV (j : J) : (fun z=>G (moveOnDirectionPair (e j) (p j) z))=ᵐ[μ.prod ν₂] G := by
    apply (finiteProduct_ae_iff_all (measurableSet_eq_fun (hG.comp (hMP j)) hG)).mpr
    exact (hInv j).mono (fun x hx v=>hW j x hx v.1.1 v.1.2)
  have hv2 : Nonempty (DistinctPairs V) := by
    have hV : 1<Fintype.card V := lt_of_le_of_lt (Nat.succ_le_of_lt (Fintype.card_pos : 0<Fintype.card K)) hVK
    have hNon : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
    let _ := hNon
    obtain ⟨v,w,hvw⟩ := exists_pair_ne V
    exact ⟨⟨(v,w),hvw⟩⟩
  let _ := hv2
  have hDL : MemLp D 2 (μ.prod ν) := MemLp.of_bound hD.aestronglyMeasurable _
    (ae_of_all _ (fun x=>by
      simpa only [D,Real.norm_eq_abs,abs_of_nonneg (hp0 x.1 x.2 x.2)] using hp1 x.1 x.2 x.2))
  have hGL : MemLp G 2 (μ.prod ν₂) := MemLp.of_bound hG.aestronglyMeasurable _
    (ae_of_all _ (fun x=>by
      simpa only [G,Real.norm_eq_abs,abs_of_nonneg (hp0 x.1 x.2.1.1 x.2.1.2)] using hp1 x.1 x.2.1.1 x.2.1.2))
  let a := ∫ x,D x ∂μ.prod ν
  let b := ∫ x,G x ∂μ.prod ν₂
  have hb : 0≤b := integral_nonneg (fun x=>hp0 x.1 x.2.1.1 x.2.1.2)
  have hDE := (finiteProduct_ae_iff_all (measurableSet_eq_fun hD (measurable_const (a:=a)))).mp
    (ae_const_of_indexed_gap (μ.prod ν) h₁ D hDL hDV)
  have hGE := (finiteProduct_ae_iff_all (measurableSet_eq_fun hG (measurable_const (a:=b)))).mp
    (ae_const_of_indexed_gap (μ.prod ν₂) h₂ G hGL hGV)
  let T : Set (X×K) := (fun z=>((z.1,v₀),z.2)) ⁻¹' S
  refine ⟨T,((measurable_fst.prodMk measurable_const).prodMk measurable_snd) hS.1,?_⟩
  filter_upwards [hDE,hGE] with x hdx hgx
  intro v i
  have hd (w : V) : rowDot (eventRow S x w) (eventRow S x w)=a := hdx w
  have hg (w w' : V) (hw : w≠w') : rowDot (eventRow S x w) (eventRow S x w')=b :=
    hgx (⟨(w,w'),hw⟩ : DistinctPairs V)
  have hq := congrFun (constant_gram_rows_equal (eventRow S x) a b hb hVK hd hg v v₀) i
  change ((x,v),i)∈S ↔ ((x,v₀),i)∈S
  unfold eventRow at hq
  split at hq <;> split at hq <;> simp_all

end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.direction_label_does_not_depend_on_direction

open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal RealInnerProductSpace Topology
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap

variable {Ω J : Type*} [MeasurableSpace Ω]

def InvariantAtom (ρ : Measure Ω) (E : J→Ω→Ω) (A : Set Ω) : Prop :=
  ∀ s,s⊆A→InvariantEvent ρ E s→ρ.real s=0 ∨ ρ.real (A\s)=0

theorem invariantReal_constant_on_atom (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (E : J→Ω→Ω) {A : Set Ω} (hA : InvariantEvent ρ E A) (hpos : 0<ρ.real A)
    (hAtom : InvariantAtom ρ E A) (f : Ω→ℝ) (hf : Measurable f)
    (hInv : ∀ j,(fun x=>f (E j x))=ᵐ[ρ] f) :
    ∃ a : ℝ,f=ᵐ[ρ.restrict A] fun _=>a := by
  let ν := ρ.restrict A
  let _ : NeZero ν := ⟨fun ee=>by
    have h : ν univ=ρ A := by simp [ν,Measure.restrict_apply MeasurableSet.univ]
    rw [ee] at h
    have h0 : ρ A=0 := by simpa using h.symm
    exact hpos.ne' (by simp [measureReal_def,h0])⟩
  have hq (q : ℚ) : ∃ p : Prop,∀ᵐ x ∂ν,((q:ℝ)<f x)↔p := by
    let s := A∩{x | (q:ℝ)<f x}
    have hS : InvariantEvent ρ E s := by
      refine ⟨hA.1.inter (measurableSet_lt measurable_const hf),?_⟩
      intro j
      filter_upwards [hA.2 j,hInv j] with x hx hy
      exact and_congr hx (by simp [hy])
    have hh := hAtom s inter_subset_left hS
    rcases hh with hz|hz
    · refine ⟨False,?_⟩
      have hr : ν {x | (q:ℝ)<f x}=0 := by
        rw [Measure.restrict_apply (measurableSet_lt measurable_const hf),inter_comm]
        exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
      have hcut : ∀ᵐ x ∂ν,¬ (q:ℝ)<f x := ae_iff.mpr (by simpa only [not_not] using hr)
      exact hcut.mono (fun _ hx=>iff_false_intro hx)
    · refine ⟨True,?_⟩
      have he : (({x | (q:ℝ)<f x}:Set Ω)ᶜ∩A)=A\s := by ext x; simp [s]; tauto
      have hr : ν {x | ¬ (q:ℝ)<f x}=0 := by
        change ν (({x | (q:ℝ)<f x}:Set Ω)ᶜ)=0
        rw [Measure.restrict_apply (measurableSet_lt measurable_const hf).compl,he]
        exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
      have hcut : ∀ᵐ x ∂ν,(q:ℝ)<f x := ae_iff.mpr hr
      exact hcut.mono (fun _ hx=>iff_true_intro hx)
  choose p hp using hq
  have h := ae_all_iff.mpr hp
  obtain ⟨x,hx⟩ := h.exists
  refine ⟨f x,?_⟩
  filter_upwards [h] with y hy
  have hr (q : ℚ) : ((q:ℝ)<f y)↔(q:ℝ)<f x := (hy q).trans (hx q).symm
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨q,h1,h2⟩ := exists_rat_btwn hlt
    exact h1.not_ge ((hr q).1 h2).le
  · by_contra! hlt
    obtain ⟨q,h1,h2⟩ := exists_rat_btwn hlt
    exact h1.not_ge ((hr q).2 h2).le

def normalizedRestriction (ρ : Measure Ω) (A : Set Ω) : Measure Ω := (ρ A)⁻¹ • ρ.restrict A

theorem normalizedRestriction_isProbability (ρ : Measure Ω) [IsFiniteMeasure ρ]
    {A : Set Ω} (hp : 0<ρ.real A) : IsProbabilityMeasure (normalizedRestriction ρ A) := by
  constructor
  rw [normalizedRestriction,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,smul_eq_mul,ENNReal.inv_mul_cancel (ne_of_gt ((ENNReal.toReal_pos_iff.mp hp).1))]
  exact measure_ne_top _ _

theorem lpRep_toLp_inner (ρ : Measure Ω) (w : Lp ℝ 2 ρ) {g : Ω→ℝ} (hg : MemLp g 2 ρ) :
    ⟪w,hg.toLp g⟫=∫ z,lpRep w z*g z ∂ρ := by
  rw [lpRep_inner]
  exact integral_congr_ae ((lpRep_toLp_ae hg).mono (fun _ h=>congrArg _ h))

theorem moveEnergy_toLp (ρ : Measure Ω) (E : Ω≃ᵐΩ) (he : MeasurePreserving E ρ ρ)
    {g : Ω→ℝ} (hg : MemLp g 2 ρ) :
    ‖koopmanEquiv ρ E he (hg.toLp g)-hg.toLp g‖^2=∫ z,(g (E z)-g z)^2 ∂ρ := by
  rw [lp_norm_sub_of_reps]
  have heq := lpRep_koopman_ae E he (hg.toLp g)
  apply integral_congr_ae
  filter_upwards [heq,lpRep_toLp_ae hg,he.quasiMeasurePreserving.ae_eq_comp (lpRep_toLp_ae hg)]
    with z hz hw ht
  exact congrArg₂ (fun a b : ℝ=>(a-b)^2) (hz.trans ht) hw

theorem relative_gap_on_normalized_invariant_atom [Fintype J] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (E : J→Ω≃ᵐΩ) (hE : ∀ j,MeasurePreserving (E j) ρ ρ)
    (C : ℝ) (hGap : RelativeLinearGap (fun j=>koopmanEquiv ρ (E j) (hE j)) C)
    {A : Set Ω} (hA : InvariantEvent ρ (fun j=>E j) A) (hp : 0<ρ.real A)
    (hAtom : InvariantAtom ρ (fun j=>E j) A) :
    IndexedScalarGap (normalizedRestriction ρ A) (fun j=>E j) C := by
  intro f hf
  let ν := ρ.restrict A
  let m := (∫ x,f x ∂ν)/ρ.real A
  let g := A.indicator (fun x=>f x-m)
  have hρ : ρ A≠0 := (ENNReal.toReal_pos_iff.mp hp).1.ne'
  have hF : MemLp f 2 ν := by
    have H := hf.smul_measure (c:=ρ A) (measure_ne_top _ _)
    simpa only [normalizedRestriction,smul_smul,ENNReal.mul_inv_cancel hρ (measure_ne_top _ _),one_smul] using H
  have hg : MemLp g 2 ρ := (memLp_indicator_iff_restrict hA.1.nullMeasurableSet).mpr
    (hF.sub (memLp_const m))
  let u := hg.toLp g
  have hg0 : (∫ x,g x ∂ρ)=0 := by
    dsimp [g]
    rw [integral_indicator hA.1,integral_sub (hF.integrable one_le_two) (integrable_const _),integral_const]
    have hme : ν.real univ=ρ.real A := by simp [ν,measureReal_def,Measure.restrict_apply MeasurableSet.univ]
    change (∫ x,f x ∂ν)-(ν.real univ)*m=0
    rw [hme]
    dsimp [m]
    field_simp [hp.ne']
    ring
  have hu : ∀ w,(∀ j,koopmanEquiv ρ (E j) (hE j) w=w)→⟪w,u⟫=0 := by
    intro w hw
    have hwInv (j : J) : (fun x=>lpRep w (E j x))=ᵐ[ρ] lpRep w := by
      have h := lpRep_koopman_ae (E j) (hE j) w
      rw [hw j] at h
      exact h.symm
    obtain ⟨a,ha⟩ := invariantReal_constant_on_atom ρ (fun j=>E j) hA hp hAtom
      (lpRep w) (lpRep_measurable w) hwInv
    rw [lpRep_toLp_inner ρ w hg]
    have heq (x : Ω) : lpRep w x*g x=A.indicator (fun y=>lpRep w y*(f y-m)) x := by
      by_cases hx : x∈A <;> simp [g,hx]
    simp_rw [heq]
    rw [integral_indicator hA.1]
    have hm : (∫ x,lpRep w x*(f x-m) ∂ν)=a*(∫ x,(f x-m) ∂ν) := by
      rw [←integral_const_mul]
      exact integral_congr_ae (ha.mono (fun x hx=>congrArg (fun v : ℝ=>v*(f x-m)) hx))
    have gg := hg0
    rw [show g=A.indicator (fun x=>f x-m) from rfl,integral_indicator hA.1] at gg
    rw [hm,gg,mul_zero]
  have hv : ‖u‖^2=∫ x,(f x-m)^2 ∂ν := by
    rw [lpRep_norm_sq]
    have heq (x : Ω) : (g x)^2=A.indicator (fun y=>(f y-m)^2) x := by
      by_cases hx : x∈A <;> simp [g,hx]
    calc
      _ = ∫ x,(g x)^2 ∂ρ := integral_congr_ae ((lpRep_toLp_ae hg).mono (fun _ hx=>congrArg (fun z : ℝ=>z^2) hx))
      _ = _ := by simp_rw [heq]; exact integral_indicator hA.1
  have eEnergy (j : J) : ‖koopmanEquiv ρ (E j) (hE j) u-u‖^2=
      ∫ x,(f (E j x)-f x)^2 ∂ν := by
    rw [moveEnergy_toLp ρ (E j) (hE j) hg]
    rw [←integral_indicator hA.1]
    apply integral_congr_ae
    filter_upwards [hA.2 j] with x hx
    by_cases hz : x∈A
    · simp [g,hz,hx.mpr hz]
    · have hzz : E j x∉A := fun K=>hz (hx.mp K)
      simp [g,hz,hzz]
  have H := hGap u hu
  rw [hv] at H
  simp_rw [eEnergy] at H
  have mean : (∫ x,f x ∂normalizedRestriction ρ A)=m := by
    rw [normalizedRestriction,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
    exact (div_eq_inv_mul _ _).symm
  rw [mean]
  simp only [normalizedRestriction,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,←Finset.mul_sum,←mul_assoc]
  rw [mul_comm C ((ρ A).toReal⁻¹),mul_assoc]
  exact mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (ENNReal.toReal_nonneg))

end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.relative_gap_on_normalized_invariant_atom

open Set Function MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap

open DyadicSpectralGap
open InvariantsUniversality.JPCube (Cantor)

theorem finiteUniform_map_equiv {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (e : Y≃Z) : (finiteUniform Y).map e=finiteUniform Z := by
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton _)]
  have he : e ⁻¹' {z}={e.symm z} := by ext y; simp [Equiv.eq_symm_apply]
  rw [he,finiteUniform_singleton,finiteUniform_singleton,Fintype.card_congr e]

theorem finiteUniform_prod {Y Z : Type*} [Fintype Y] [Fintype Z]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z] [MeasurableSingletonClass Z] :
    (finiteUniform Y).prod (finiteUniform Z)=finiteUniform (Y×Z) := by
  apply Measure.ext_of_singleton
  intro ⟨y,z⟩
  rw [←Set.singleton_prod_singleton,Measure.prod_prod,finiteUniform_singleton,finiteUniform_singleton,
    Set.singleton_prod_singleton,finiteUniform_singleton,Fintype.card_prod,Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]

theorem indexedGap_transport {Y Z J : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [Fintype J]
    {μ : Measure Y} {ν : Measure Z} (φ : Y≃ᵐZ) (hφ : MeasurePreserving φ μ ν)
    {E : J→Y→Y} {F : J→Z→Z} (hEF : ∀ j y, φ (E j y)=F j (φ y))
    {C : ℝ} (hG : IndexedScalarGap ν F C) : IndexedScalarGap μ E C := by
  intro f hf
  let g := f ∘ φ.symm
  have hg : MemLp g 2 ν := hf.comp_measurePreserving (hφ.symm φ)
  have H := hG g hg
  have hMean : (∫ z,g z ∂ν)=(∫ y,f y ∂μ) := (hφ.symm φ).integral_comp' f
  have hVar : (∫ z,(g z-(∫ w,g w ∂ν))^2 ∂ν)=(∫ y,(f y-(∫ w,f w ∂μ))^2 ∂μ) := by
    rw [hMean]
    exact (hφ.symm φ).integral_comp' (fun y=>(f y-(∫ w,f w ∂μ))^2)
  have hEnergy (j : J) : (∫ z,(g (F j z)-g z)^2 ∂ν)=(∫ y,(f (E j y)-f y)^2 ∂μ) := by
    have hp (z) : g (F j z)=f (E j (φ.symm z)) := by
      rw [show F j z=φ (E j (φ.symm z)) by rw [hEF,MeasurableEquiv.apply_symm_apply]]
      simp [g]
    simp_rw [hp]
    exact (hφ.symm φ).integral_comp' (fun y=>(f (E j y)-f y)^2)
  rw [hVar] at H
  simp_rw [hEnergy] at H
  exact H

def dyadicTagSwap (B T D : Type*) [MeasurableSpace B] [MeasurableSpace T] [MeasurableSpace D] :
    (B×D)×T≃ᵐ(B×T)×D :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl B).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

theorem dyadicTagSwap_preserving {B T D : Type*} [MeasurableSpace B] [MeasurableSpace T] [MeasurableSpace D]
    (b : Measure B) (t : Measure T) (d : Measure D) [SFinite b] [SFinite t] [SFinite d] :
    MeasurePreserving (dyadicTagSwap B T D) ((b.prod d).prod t) ((b.prod t).prod d) := by
  have h₁ := measurePreserving_prodAssoc b d t
  have h₂ : MeasurePreserving (MeasurableEquiv.prodComm : D×T≃ᵐT×D) (d.prod t) (t.prod d) :=
    Measure.measurePreserving_swap
  have h₃ := (measurePreserving_prodAssoc b t d).symm MeasurableEquiv.prodAssoc
  exact h₃.comp (((MeasurePreserving.id b).prod h₂).comp h₁)

variable {B I P : Type*} [Fintype I] [Fintype B] [Nonempty B] [Fintype P]
  [MeasurableSpace B] [MeasurableSingletonClass B]

abbrev DyadicInput (B I : Type*) := B×(I→Cantor)

def prefixIndex (p : P→B≃B) : DyadicMoveIndex I P→B≃B
  | .inl j => p j
  | .inr _ => Equiv.refl _

def directionIndex : DyadicMoveIndex I P→Equiv.Perm (NonzeroBinaryVector I)
  | .inr (.inr (⟨_,hij⟩,_)) => binaryNonzeroShear hij
  | _ => Equiv.refl _

def dyadicInputMove (p : P→B≃B) (j : DyadicMoveIndex I P) : DyadicInput B I≃ᵐDyadicInput B I :=
  dyadicFieldMove (prefixIndex p j) (compatibleDyadicQuotient j)

omit [Fintype P] in
theorem dyadicInputMove_preserving (p : P→B≃B) (j : DyadicMoveIndex I P) :
    MeasurePreserving (dyadicInputMove p j) (dyadicOuterLaw B I) (dyadicOuterLaw B I) :=
  dyadicFieldMove_preserving (prefixIndex p j) (compatibleDyadicQuotient j)

def pairDirectionEquiv :
    DistinctPairs (NonzeroBinaryVector I)≃ᵐDistinctNonzeroTags I where
  toEquiv :=
    { toFun := fun z=>⟨(z.1.1.1,z.1.2.1),z.1.1.2,z.1.2.2,
        fun h=>z.2 (Subtype.ext h)⟩
      invFun := fun z=>⟨(⟨z.1.1,z.2.1⟩,⟨z.1.2,z.2.2.1⟩),
        fun h=>z.2.2.2 (congrArg Subtype.val h)⟩
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

def attachSingleDirection :
    DyadicInput B I×NonzeroBinaryVector I≃ᵐActualDyadicSpace B I :=
  dyadicTagSwap B (NonzeroBinaryVector I) (I→Cantor)

def attachPairDirection :
    DyadicInput B I×DistinctPairs (NonzeroBinaryVector I)≃ᵐActualDyadicPairSpace B I :=
  ((MeasurableEquiv.refl (DyadicInput B I)).prodCongr (pairDirectionEquiv (I:=I))).trans
    (dyadicTagSwap B (DistinctNonzeroTags I) (I→Cantor))

omit [Nonempty B] in
theorem attachSingleDirection_preserving :
    MeasurePreserving (attachSingleDirection (B:=B) (I:=I))
      ((dyadicOuterLaw B I).prod (finiteUniform (NonzeroBinaryVector I)))
      (dyadicOuterLaw (B×NonzeroBinaryVector I) I) := by
  unfold dyadicOuterLaw
  rw [←finiteUniform_prod]
  exact (dyadicTagSwap_preserving (finiteUniform B) (finiteUniform (NonzeroBinaryVector I))
    (dyadicVectorHaar I))

omit [Nonempty B] in
theorem attachPairDirection_preserving :
    MeasurePreserving (attachPairDirection (B:=B) (I:=I))
      ((dyadicOuterLaw B I).prod (finiteUniform (DistinctPairs (NonzeroBinaryVector I))))
      (dyadicOuterLaw (B×DistinctNonzeroTags I) I) := by
  unfold dyadicOuterLaw
  rw [←finiteUniform_prod]
  have hP : MeasurePreserving (pairDirectionEquiv (I:=I))
      (finiteUniform (DistinctPairs (NonzeroBinaryVector I))) (finiteUniform (DistinctNonzeroTags I)) :=
    ⟨pairDirectionEquiv.measurable,finiteUniform_map_equiv pairDirectionEquiv.toEquiv⟩
  exact (dyadicTagSwap_preserving (finiteUniform B) (finiteUniform (DistinctNonzeroTags I))
    (dyadicVectorHaar I)).comp ((MeasurePreserving.id ((finiteUniform B).prod (dyadicVectorHaar I))).prod hP)

omit [Nonempty B] [Fintype P] in
theorem attachSingleDirection_move (p : P→B≃B) (j : DyadicMoveIndex I P)
    (z : DyadicInput B I×NonzeroBinaryVector I) :
    attachSingleDirection (moveOnDirection (dyadicInputMove p j) (fun _=>directionIndex j) z)=
      actualDyadicMove p j (attachSingleDirection z) := by
  rcases j with j|j|⟨⟨ij,hij⟩,b⟩ <;> rfl

omit [Nonempty B] [Fintype P] in
theorem attachPairDirection_move (p : P→B≃B) (j : DyadicMoveIndex I P)
    (z : DyadicInput B I×DistinctPairs (NonzeroBinaryVector I)) :
    attachPairDirection (moveOnDirectionPair (dyadicInputMove p j) (fun _=>directionIndex j) z)=
      pairedDyadicMove p j (attachPairDirection z) := by
  rcases j with j|j|⟨⟨ij,hij⟩,b⟩ <;> rfl

theorem dyadic_direction_gaps [Nontrivial I] (p : P→B≃B) (hp : ∀ b b',∃ j,p j b=b') :
    (∃ C : ℝ,0<C ∧ IndexedScalarGap
      ((dyadicOuterLaw B I).prod (finiteUniform (NonzeroBinaryVector I)))
      (fun j=>moveOnDirection (dyadicInputMove p j) (fun _=>directionIndex j)) C) ∧
    (∃ C : ℝ,0<C ∧ IndexedScalarGap
      ((dyadicOuterLaw B I).prod (finiteUniform (DistinctPairs (NonzeroBinaryVector I))))
      (fun j=>moveOnDirectionPair (dyadicInputMove p j) (fun _=>directionIndex j)) C) := by
  obtain ⟨C,hC,H⟩ := actual_dyadic_gap_indexed (I:=I) p hp
  obtain ⟨C',hC',H'⟩ := actual_dyadic_ordered_pair_gap (I:=I) p hp
  exact ⟨⟨C,hC,indexedGap_transport attachSingleDirection attachSingleDirection_preserving
    (attachSingleDirection_move p) H⟩,
    ⟨C',hC',indexedGap_transport attachPairDirection attachPairDirection_preserving
      (attachPairDirection_move p) H'⟩⟩

end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.dyadic_direction_gaps

open Set Filter Function MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteLiftGap

open DyadicSpectralGap
open SpectralStraightening (ScalarSpectralGap)
open InvariantsUniversality.JPCube (Cantor)

theorem indexedGap_finset {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] (ρ : Measure Ω)
    (E : J→Ω→Ω) {C : ℝ} (hc : 0<C) (h : IndexedScalarGap ρ E C) :
    ScalarSpectralGap ρ (Finset.univ.image E) (C*(1+Fintype.card J)) := by
  intro f hf
  refine (h f hf).trans ?_
  let a := fun (g : Ω→Ω)=>∫ x,(f (g x)-f x)^2 ∂ρ
  change C*(∑ j,a (E j))≤(C*(1+Fintype.card J))*∑ g∈Finset.univ.image E,a g
  have ha (g) : 0≤a g := integral_nonneg (fun _=>sq_nonneg _)
  have hp (j : J) : a (E j)≤∑ g∈Finset.univ.image E,a g :=
    Finset.single_le_sum (fun g _=>ha g) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  calc
    _ ≤ C*(∑ _j : J,∑ g∈Finset.univ.image E,a g) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _=>hp j)) hc.le
    _ = C*(Fintype.card J*∑ g∈Finset.univ.image E,a g) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
        (Finset.sum_nonneg (fun g _=>ha g))) hc.le

theorem normalizedRestriction_preserving {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (E : Ω≃ᵐΩ) (hE : MeasurePreserving E ρ ρ) {A : Set Ω}
    (hA : MeasurableSet A) (hInv : ∀ᵐ x ∂ρ,E x∈A↔x∈A) :
    MeasurePreserving E (normalizedRestriction ρ A) (normalizedRestriction ρ A) := by
  have hR : MeasurePreserving E (ρ.restrict A) (ρ.restrict A) := by
    refine ⟨E.measurable,?_⟩
    ext s hs
    rw [Measure.map_apply E.measurable hs,Measure.restrict_apply (E.measurable hs),
      Measure.restrict_apply hs]
    have hEq : (E ⁻¹' s)∩A=ᵐ[ρ] E ⁻¹' (s∩A) := by
      filter_upwards [hInv] with x hx
      exact propext (and_congr Iff.rfl hx.symm)
    rw [measure_congr hEq,←Measure.map_apply E.measurable (hs.inter hA),hE.map_eq]
  refine ⟨E.measurable,?_⟩
  rw [normalizedRestriction,Measure.map_smul,hR.map_eq]
  exact E.measurable.aemeasurable

variable {B I P K : Type*} [Fintype I] [Nontrivial I] [Fintype B] [Nonempty B] [Fintype P]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype K] [Nonempty K]
  [MeasurableSpace K] [MeasurableSingletonClass K]
  [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)]

abbrev DirectionInput (B I : Type*) := DyadicInput B I×NonzeroBinaryVector I

def dyadicDirectionEquiv (p : P→B≃B) (j : DyadicMoveIndex I P) :
    DirectionInput B I≃ᵐDirectionInput B I :=
  attachSingleDirection.trans ((actualDyadicMove p j).trans attachSingleDirection.symm)

omit [Nontrivial I] [Nonempty B] [Fintype P] in
theorem dyadicDirectionEquiv_apply (p : P→B≃B) (j : DyadicMoveIndex I P)
    (x : DirectionInput B I) :
    dyadicDirectionEquiv p j x=moveOnDirection (dyadicInputMove p j) (fun _=>directionIndex j) x := by
  apply (attachSingleDirection (B:=B) (I:=I)).injective
  rw [attachSingleDirection_move]
  change attachSingleDirection (attachSingleDirection.symm (actualDyadicMove p j (attachSingleDirection x)))=_
  rw [MeasurableEquiv.apply_symm_apply]

omit [Fintype P] in
theorem dyadicDirectionEquiv_preserving (p : P→B≃B) (j : DyadicMoveIndex I P) :
    MeasurePreserving (dyadicDirectionEquiv p j)
      ((dyadicOuterLaw B I).prod (finiteUniform (NonzeroBinaryVector I)))
      ((dyadicOuterLaw B I).prod (finiteUniform (NonzeroBinaryVector I))) :=
  (attachSingleDirection_preserving.symm attachSingleDirection).comp
    ((actualDyadicMove_preserving p j).comp attachSingleDirection_preserving)

def liftedDirectionMove (p : P→B≃B) (c : DyadicMoveIndex I P→DyadicInput B I→Equiv.Perm K)
    (hc : ∀ j,Measurable (c j)) (j : DyadicMoveIndex I P) :
    DirectionInput B I×K≃ᵐDirectionInput B I×K :=
  finiteSkewEquiv (dyadicDirectionEquiv p j) (c j ∘ Prod.fst) ((hc j).comp measurable_fst)

omit [Nontrivial I] [Nonempty B] [Fintype P] [Nonempty K] in
theorem liftedDirectionMove_apply (p : P→B≃B) (c : DyadicMoveIndex I P→DyadicInput B I→Equiv.Perm K)
    (hc : ∀ j,Measurable (c j)) (j : DyadicMoveIndex I P) (x : DirectionInput B I×K) :
    liftedDirectionMove p c hc j x=
      moveOnDirectionLift (dyadicInputMove p j) (fun _=>directionIndex j) (c j) x :=
  Prod.ext (dyadicDirectionEquiv_apply p j x.1) rfl

omit [Nontrivial I] in
theorem nonzeroBinaryVector_card :
    Fintype.card (NonzeroBinaryVector I)=2^Fintype.card I-1 := by
  let he : {x : I→ZMod 2 // x=0}≃Unit :=
    { toFun := fun _=>()
      invFun := fun _=>⟨0,rfl⟩
      left_inv := fun x=>Subtype.ext x.2.symm
      right_inv := fun _=>rfl }
  change Fintype.card {x : I→ZMod 2 // ¬x=0}=_
  rw [Fintype.card_subtype_compl, Fintype.card_congr he,Fintype.card_unit,Fintype.card_fun,ZMod.card]

abbrev LiftedDyadicLaw (B I K : Type*) [Fintype B] [MeasurableSpace B] [Fintype I]
    [Fintype K] [MeasurableSpace K] : Measure (DirectionInput B I×K) :=
  ((dyadicOuterLaw B I).prod (finiteUniform (NonzeroBinaryVector I))).prod (finiteUniform K)

theorem printed_dyadic_finite_lift_spectral_gap_10_A_4
    (p : P→B≃B) (hp : ∀ b b',∃ j,p j b=b')
    (c : DyadicMoveIndex I P→DyadicInput B I→Equiv.Perm K) (hc : ∀ j,Measurable (c j)) :
    ∃ (n : ℕ),0<n ∧ n≤Fintype.card K ∧
      ∃ A : InvariantPieces (LiftedDyadicLaw B I K) (fun j=>liftedDirectionMove p c hc j) n,
        (LiftedDyadicLaw B I K).real ((⋃ i,A.part i)ᶜ)=0 ∧
        (∀ i,InvariantAtom (LiftedDyadicLaw B I K) (fun j=>liftedDirectionMove p c hc j) (A.part i)) ∧
        (∃ C : ℝ,0<C ∧ ∀ i,
          IsProbabilityMeasure (normalizedRestriction (LiftedDyadicLaw B I K) (A.part i)) ∧
          (∀ j,MeasurePreserving (liftedDirectionMove p c hc j)
            (normalizedRestriction (LiftedDyadicLaw B I K) (A.part i))
            (normalizedRestriction (LiftedDyadicLaw B I K) (A.part i))) ∧
          ScalarSpectralGap (normalizedRestriction (LiftedDyadicLaw B I K) (A.part i))
            (Finset.univ.image (fun j=>⇑(liftedDirectionMove p c hc j))) C) ∧
        (Fintype.card K<2^Fintype.card I-2 →
          ∃ (lab : DyadicInput B I×K→Fin n→Bool),Measurable lab ∧
            ∃ D : Set (DyadicInput B I),MeasurableSet D ∧ dyadicOuterLaw B I Dᶜ=0 ∧
              ∀ x∈D,∀ v k i,lab (x,k) i=true ↔ ((x,v),k)∈A.part i) := by
  let _ := nonemptyNonzeroBinaryVector I
  let μ := dyadicOuterLaw B I
  let ν := μ.prod (finiteUniform (NonzeroBinaryVector I))
  let ρ := ν.prod (finiteUniform K)
  let E := liftedDirectionMove p c hc
  obtain ⟨⟨C₀,hC₀,H₀⟩,⟨C₂,hC₂,H₂⟩⟩ := dyadic_direction_gaps (I:=I) p hp
  have hG : IndexedScalarGap ν (fun j : DyadicMoveIndex I P=>dyadicDirectionEquiv p j) C₀ := by
    have eq : (fun j : DyadicMoveIndex I P=>⇑(dyadicDirectionEquiv p j))=
        (fun j=>moveOnDirection (dyadicInputMove p j) (fun _=>directionIndex j)) :=
      funext (fun j=>funext (dyadicDirectionEquiv_apply p j))
    rw [eq]
    exact H₀
  let T : PhysicalLiftFamily ν K (DyadicMoveIndex I P) :=
    ⟨dyadicDirectionEquiv p,dyadicDirectionEquiv_preserving p,
      (fun j=>c j ∘ Prod.fst),(fun j=>(hc j).comp measurable_fst),C₀,hC₀,hG⟩
  obtain ⟨C,hC,hRel⟩ := T.physical_finite_extension_relative_gap ν
  have hME (j : DyadicMoveIndex I P) : MeasurePreserving (E j) ρ ρ :=
    finiteSkewEquiv_preserving ν (T.e j) (T.ePres j) (T.c j) (T.cMeas j)
  obtain ⟨n,hn,hNk,A,hFull,hAtom⟩ := exists_maximal_invariant_pieces ρ (fun j=>E j)
    (Fintype.card K) Fintype.card_pos
    (fun s hs hM=>invariant_event_minimal_mass ν T.e T.c T.cMeas T.baseGap hs.1 hs.2 hM)
  refine ⟨n,hn,hNk,A,hFull,hAtom,?_ ,?_⟩
  · refine ⟨C*(1+Fintype.card (DyadicMoveIndex I P)),mul_pos hC (by positivity),?_⟩
    intro i
    have h := relative_gap_on_normalized_invariant_atom ρ E hME C hRel (A.inv i) (A.pos i) (hAtom i)
    exact ⟨normalizedRestriction_isProbability ρ (A.pos i),
      (fun j=>normalizedRestriction_preserving ρ (E j) (hME j) (A.inv i).1 ((A.inv i).2 j)),
      indexedGap_finset _ _ hC h⟩
  · intro hsize
    have hsize' : Fintype.card K<Fintype.card (NonzeroBinaryVector I) := by
      rw [nonzeroBinaryVector_card]; omega
    let _ : MeasurableSpace (Equiv.Perm (NonzeroBinaryVector I)) := ⊤
    let _ : MeasurableSingletonClass (Equiv.Perm (NonzeroBinaryVector I)) := ⟨fun _=>trivial⟩
    have hInv (i : Fin n) : InvariantEvent ρ
        (fun j=>moveOnDirectionLift (dyadicInputMove p j) (fun _=>directionIndex j) (c j)) (A.part i) := by
      have eq : (fun j=>⇑(E j))=
          (fun j=>moveOnDirectionLift (dyadicInputMove p j) (fun _=>directionIndex j) (c j)) :=
        funext (fun j=>funext (liftedDirectionMove_apply p c hc j))
      rw [←eq]
      exact A.inv i
    choose S hS hCoverage using fun i=>direction_label_does_not_depend_on_direction μ
      (fun j=>dyadicInputMove p j) (fun j _=>directionIndex j) c
      (fun j=>(dyadicInputMove p j).measurable) (fun _=>measurable_const) hc H₀ (by
        convert H₂ using 1
        congr 3
        apply Subsingleton.elim) hsize' (A.part i) (hInv i)
    let lab : DyadicInput B I×K→Fin n→Bool := fun z i=>if z∈S i then true else false
    have hLab : Measurable lab := Measurable.of_eval (fun i=>measurable_const.ite (hS i) measurable_const)
    let D := {x : DyadicInput B I | ∀ i v k,(((x,v),k)∈A.part i ↔ (x,k)∈S i)}
    have hDE : D=⋂ i : Fin n,⋂ v : NonzeroBinaryVector I,⋂ k : K,
        {x | (((x,v),k)∈A.part i ↔ (x,k)∈S i)} := by ext x; simp [D]
    have hD : MeasurableSet D := by
      rw [hDE]
      exact MeasurableSet.iInter (fun i=>MeasurableSet.iInter (fun _v=>MeasurableSet.iInter (fun _k=>
        ((((measurable_id.prodMk measurable_const).prodMk measurable_const) (A.inv i).1)).iff
          ((measurable_id.prodMk measurable_const) (hS i)))))
    have hA : ∀ᵐ x ∂μ,x∈D := ae_all_iff.mpr hCoverage
    refine ⟨lab,hLab,D,hD,ae_iff.mp hA,?_⟩
    intro x hx v k i
    have heq := (show ∀ i v k,(((x,v),k)∈A.part i ↔ (x,k)∈S i) from hx) i v k
    by_cases hz : (x,k)∈S i <;> simp [lab,hz,heq]

end InvariantsUniversality.InvariantChoice.FiniteLiftGap
#print axioms InvariantsUniversality.InvariantChoice.FiniteLiftGap.printed_dyadic_finite_lift_spectral_gap_10_A_4



open Set Filter MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {Ω : Type*}

/-- The actual nonnegative mass paid strictly before step n. -/
def runningMass (a : ℕ→Ω→ℝ≥0∞) (n : ℕ) (x : Ω) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n,a i x

def massGate (a : ℕ→Ω→ℝ≥0∞) (k n : ℕ) : Set Ω :=
  {x | runningMass a n x≤(k:ℝ≥0∞)}

def stoppedMass (a b : ℕ→Ω→ℝ≥0∞) (k n : ℕ) : Ω→ℝ≥0∞ :=
  (massGate a k n).indicator (b n)

theorem stoppedMass_total_le (a : ℕ→Ω→ℝ≥0∞) (B : ℝ≥0∞) (k : ℕ) (x : Ω)
    (ha : ∀ n,a n x≤B) : (∑' n,stoppedMass a a k n x)≤(k:ℝ≥0∞)+B := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases hn : x∈massGate a k n
    · rw [stoppedMass,indicator_of_mem hn]
      apply add_le_add _ (ha n)
      refine (Finset.sum_le_sum (fun i _=>?_)).trans hn
      exact indicator_le_self' (fun _ _=>zero_le) x
    · rw [stoppedMass,indicator_of_notMem hn,add_zero]
      exact ih

variable [MeasurableSpace Ω]

theorem finite_path_mass_of_balanced_stops (μ : Measure Ω) [IsFiniteMeasure μ]
    (a b : ℕ→Ω→ℝ≥0∞) (B : ℝ≥0∞) (hB : B<∞)
    (ha : ∀ᵐ x ∂μ,∀ n,a n x≤B)
    (ma : ∀ n,Measurable (a n)) (mb : ∀ n,Measurable (b n))
    (hb : ∀ k n,(∫⁻ x,stoppedMass a a k n x ∂μ)=∫⁻ x,stoppedMass a b k n x ∂μ) :
    ∀ᵐ x ∂μ,(∑' n,a n x)<∞→(∑' n,b n x)<∞ := by
  have hs (k n : ℕ) : MeasurableSet (massGate a k n) :=
    measurableSet_le (Finset.measurable_sum _ (fun i _=>ma i)) measurable_const
  have hStop (k : ℕ) : ∀ᵐ x ∂μ,(∑' n,stoppedMass a b k n x)<∞ := by
    apply ae_lt_top
    · exact Measurable.tsum (fun n=>(mb n).indicator (hs k n))
    · have hI : (∫⁻ x,∑' n,stoppedMass a b k n x ∂μ)≤((k:ℝ≥0∞)+B)*μ univ := by
        calc
          _ = ∑' n,∫⁻ x,stoppedMass a b k n x ∂μ :=
            lintegral_tsum (fun n=>((mb n).indicator (hs k n)).aemeasurable)
          _ = ∑' n,∫⁻ x,stoppedMass a a k n x ∂μ := by simp only [hb]
          _ = (∫⁻ x,∑' n,stoppedMass a a k n x ∂μ) :=
            (lintegral_tsum (fun n=>((ma n).indicator (hs k n)).aemeasurable)).symm
          _ ≤ _ := by
            rw [←lintegral_const]
            exact lintegral_mono_ae (ha.mono (fun x hx=>stoppedMass_total_le a B k x hx))
      exact ((lt_of_le_of_lt hI (ENNReal.mul_lt_top (ENNReal.add_lt_top.2
        ⟨ENNReal.natCast_lt_top _,hB⟩) (measure_lt_top _ _)))).ne
  filter_upwards [ae_all_iff.mpr hStop] with x hx
  intro hf
  obtain ⟨k,hk⟩ := exists_nat_gt (∑' n,a n x).toReal
  have hk' : (∑' n,a n x)≤(k:ℝ≥0∞) := by
    apply (ENNReal.toReal_le_toReal (ne_of_lt hf) (ENNReal.natCast_ne_top _)).mp
    simpa only [ENNReal.toReal_natCast] using hk.le
  have hEq (n : ℕ) : stoppedMass a b k n x=b n x := by
    apply indicator_of_mem
    exact (ENNReal.sum_le_tsum _).trans hk'
  simpa only [hEq] using hx k

section Filtration
variable {Ω : Type*} (m₀ : MeasurableSpace Ω) {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem stopped_conditional_expectation_balance
    (F : Filtration ℕ m₀) (h : ℕ→Ω→ℝ)
    (hi : ∀ n,Integrable (h n) μ) (hp : ∀ n,0≤ᵐ[μ] h n)
    (a : ℕ→Ω→ℝ≥0∞) (ha : ∀ k n,MeasurableSet[F n] (massGate a k n)) :
    ∀ k n,(∫⁻ x,stoppedMass a (fun i x=>ENNReal.ofReal (h i x)) k n x ∂μ)=
      ∫⁻ x,stoppedMass a (fun i x=>ENNReal.ofReal ((μ[h i | F i]) x)) k n x ∂μ := by
  intro k n
  let G := massGate a k n
  have hGM : MeasurableSet G := F.le n _ (ha k n)
  change (∫⁻ x,G.indicator (fun x=>ENNReal.ofReal (h n x)) x ∂μ)=
    ∫⁻ x,G.indicator (fun x=>ENNReal.ofReal ((μ[h n | F n]) x)) x ∂μ
  rw [lintegral_indicator hGM,lintegral_indicator hGM]
  rw [←ofReal_integral_eq_lintegral_ofReal (hi n).integrableOn
      ((hp n).filter_mono (ae_mono Measure.restrict_le_self)),
    ←ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      ((condExp_nonneg (m:=F n) (hp n)).filter_mono (ae_mono Measure.restrict_le_self))]
  rw [setIntegral_condExp (F.le n) (hi n) (ha k n)]

theorem massGate_of_adapted (F : Filtration ℕ m₀) (h : ℕ→Ω→ℝ)
    (hm : ∀ n,Measurable[F (n+1)] (h n)) :
    ∀ k n,MeasurableSet[F n] (massGate (fun i x=>ENNReal.ofReal (h i x)) k n) := by
  intro k n
  have hh (i : ℕ) (hI : i ∈ Finset.range n) : Measurable[F n] (h i) :=
    (hm i).mono (F.mono (Finset.mem_range.mp hI)) le_rfl
  exact measurableSet_le (Finset.measurable_sum _ (fun i hI=>(hh i hI).ennreal_ofReal)) measurable_const

/-- The predictable-sum equivalence for the actual bounded next-step payoffs,
on a single conull set. This is the stopped-sum step in the finite-slice proof. -/
theorem finite_slice_predictable_sum_iff (F : Filtration ℕ m₀) (h : ℕ→Ω→ℝ)
    (hm : ∀ n,Measurable[F (n+1)] (h n)) (M : ℝ)
    (hb : ∀ n,∀ᵐ x ∂μ,h n x∈Icc 0 M) :
    ∀ᵐ x ∂μ,(∑' n,ENNReal.ofReal (h n x))<∞↔
      (∑' n,ENNReal.ofReal ((μ[h n | F n]) x))<∞ := by
  let g := fun n=>μ[h n | F n]
  let a := fun n x=>ENNReal.ofReal (h n x)
  let b := fun n x=>ENNReal.ofReal (g n x)
  have ha (n) : Measurable (h n) := (hm n).mono (F.le _) le_rfl
  have hg (n) : Measurable[F n] (g n) := stronglyMeasurable_condExp.measurable
  have hgm (n) : Measurable (g n) := (hg n).mono (F.le _) le_rfl
  have hi (n) : Integrable (h n) μ := by
    apply (MemLp.of_bound (p:=1) (ha n).aestronglyMeasurable M ?_).integrable le_rfl
    filter_upwards [hb n] with x hx
    exact (Real.norm_of_nonneg hx.1).trans_le hx.2
  have hp (n) : 0≤ᵐ[μ] h n := (hb n).mono (fun _ hx=>hx.1)
  have hgb (n) : g n≤ᵐ[μ] fun _=>M := by
    have H := condExp_mono (m:=F n) (hi n) (integrable_const M) ((hb n).mono fun _ hx=>hx.2)
    simpa only [g,condExp_const (F.le n) M] using H
  have hab : ∀ᵐ x ∂μ,∀ n,a n x≤ENNReal.ofReal M :=
    ae_all_iff.mpr (fun n=>(hb n).mono (fun _ hx=>ENNReal.ofReal_le_ofReal hx.2))
  have hbb : ∀ᵐ x ∂μ,∀ n,b n x≤ENNReal.ofReal M :=
    ae_all_iff.mpr (fun n=>(hgb n).mono (fun _ hx=>ENNReal.ofReal_le_ofReal hx))
  have hB : ENNReal.ofReal M<∞ := ENNReal.ofReal_lt_top
  have hAB := finite_path_mass_of_balanced_stops μ a b _ hB hab
    (fun n=>(ha n).ennreal_ofReal) (fun n=>(hgm n).ennreal_ofReal)
    (stopped_conditional_expectation_balance m₀ F h hi hp a (massGate_of_adapted m₀ F h hm))
  have hBA := finite_path_mass_of_balanced_stops μ b a _ hB hbb
    (fun n=>(hgm n).ennreal_ofReal) (fun n=>(ha n).ennreal_ofReal)
    (fun k n=>(stopped_conditional_expectation_balance m₀ F h hi hp b
      (massGate_of_adapted m₀ F g (fun n=>(hg n).mono (F.mono (Nat.le_succ n)) le_rfl)) k n).symm)
  exact hAB.and hBA |>.mono (fun _ hx=>⟨hx.1,hx.2⟩)

end Filtration
end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_slice_predictable_sum_iff


open Set Filter MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.PredictionChange
  (eventMark eventMark_bounds eventMark_memLp condExp_eventMark_bounds integrable_mul_of_memLp_two)

variable {Ω V : Type*} {m₀ : MeasurableSpace Ω} [Fintype V] [MeasurableSpace V]
  [MeasurableSingletonClass V] {μ : Measure Ω} [IsProbabilityMeasure μ]

def digitEvent (X : Ω→V) (i : V) : Set Ω := {x | X x=i}

def digitPosterior (μ : Measure Ω) (m : MeasurableSpace Ω) (X : Ω→V) (i : V) : Ω→ℝ :=
  μ[eventMark (digitEvent X i) | m]

def omittedDigitWeight (X : Ω→V) (w : V→Ω→ℝ) : Ω→ℝ :=
  ∑ i,w i*(1-eventMark (digitEvent X i))

def digitPredictablePenalty (μ : Measure Ω) (m : MeasurableSpace Ω)
    (X : Ω→V) (w : V→Ω→ℝ) : Ω→ℝ :=
  ∑ i,w i*(1-digitPosterior μ m X i)

theorem condExp_omittedDigitWeight {m : MeasurableSpace Ω} (hm : m≤m₀)
    {X : Ω→V} (hX : @Measurable Ω V m₀ _ X) (w : V→Ω→ℝ)
    (hwm : ∀ i,StronglyMeasurable[m] (w i)) (hw : ∀ i,MemLp (w i) 2 μ) :
    μ[omittedDigitWeight X w | m]=ᵐ[μ] digitPredictablePenalty μ m X w := by
  have hI (i : V) : @MeasurableSet Ω m₀ (digitEvent X i) := hX (measurableSet_singleton i)
  have hj (i : V) : MemLp (1-eventMark (digitEvent X i)) 2 μ :=
    (memLp_const (1:ℝ)).sub (eventMark_memLp (μ:=μ) (hI i))
  have hP (i : V) : Integrable (w i*(1-eventMark (digitEvent X i))) μ :=
    integrable_mul_of_memLp_two (hw i) (hj i)
  have hQ (i : V) : μ[w i*(1-eventMark (digitEvent X i)) | m]=ᵐ[μ]
      w i*(1-digitPosterior μ m X i) := by
    refine (condExp_mul_of_stronglyMeasurable_left (hwm i) (hP i) ((hj i).integrable one_le_two)).trans ?_
    have he := condExp_sub (m:=m) (integrable_const (1:ℝ)) ((eventMark_memLp (μ:=μ) (hI i)).integrable one_le_two)
    rw [condExp_const hm] at he
    exact EventuallyEq.rfl.mul he
  exact (condExp_finsetSum (fun i (_ : i ∈ Finset.univ)=>hP i) m).trans
    (eventuallyEq_sum (fun i _=>hQ i))

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem shift_sum_omits_actual_digit [AddGroup V] (X : Ω→V) (w : V→Ω→ℝ) (x : Ω) :
    (∑ v ∈ Finset.univ.erase (0:V),w (X x+v) x)=omittedDigitWeight X w x := by
  change (∑ v ∈ Finset.univ.erase (0:V),w (X x+v) x)=
    (∑ i,w i*(1-eventMark (digitEvent X i))) x
  have hfull : (∑ v,w (X x+v) x)=(∑ i,w i x) :=
    Fintype.sum_equiv (Equiv.addLeft (X x)) _ _ (fun _=>rfl)
  have hleft := Finset.sum_erase_add (Finset.univ : Finset V) (fun v=>w (X x+v) x) (Finset.mem_univ (0:V))
  rw [add_zero,hfull] at hleft
  have hright := Finset.sum_erase_add (Finset.univ : Finset V)
    (fun i=>w i x*(1-eventMark (digitEvent X i) x)) (Finset.mem_univ (X x))
  have hself : eventMark (digitEvent X (X x)) x=1 := by simp [eventMark,digitEvent]
  rw [hself,sub_self,mul_zero,add_zero] at hright
  simp only [Finset.sum_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
  rw [←hright]
  have heq : (∑ i∈Finset.univ.erase (X x),w i x*(1-eventMark (digitEvent X i) x))=
      ∑ i∈Finset.univ.erase (X x),w i x := by
    apply Finset.sum_congr rfl
    intro i hi
    have hxi : ¬X x=i := (Finset.ne_of_mem_erase hi).symm
    simp [eventMark,digitEvent,hxi]
  rw [heq]
  linarith [Finset.sum_erase_add (Finset.univ : Finset V) (fun i=>w i x) (Finset.mem_univ (X x))]

variable (F : Filtration ℕ m₀) (X : ℕ→Ω→V) (t : ℕ→Ω→ℝ)

def digitSquaredWeight (μ : Measure Ω) (n : ℕ) (i : V) (x : Ω) : ℝ :=
  (digitPosterior μ (F n) (X n) i x-t n x)^2

theorem finite_slice_actual_penalty_transfer [AddGroup V]
    (hX : ∀ n,Measurable[F (n+1)] (X n)) (ht : ∀ n,Measurable[F n] (t n))
    (hb : ∀ n,∀ᵐ x ∂μ,t n x∈Icc 0 1)
    (hOff : ∀ᵐ x ∂μ,(∑' n,ENNReal.ofReal (∑ v∈Finset.univ.erase (0:V),
      (digitPosterior μ (F n) (X n) (X n x+v) x-t n x)^2))<∞) :
    ∀ᵐ x ∂μ,(∑' n,ENNReal.ofReal (∑ i,
      (1-digitPosterior μ (F n) (X n) i x)*(digitPosterior μ (F n) (X n) i x-t n x)^2))<∞ := by
  let w := digitSquaredWeight F X t μ
  let h := fun n=>omittedDigitWeight (X n) (w n)
  have hx (n) : Measurable (X n) := (hX n).mono (F.le _) le_rfl
  have hwm (n i) : Measurable[F n] (w n i) :=
    ((stronglyMeasurable_condExp.measurable.sub (ht n))).pow_const 2
  have hWB (n i) : ∀ᵐ x ∂μ,w n i x∈Icc 0 1 := by
    have hm : MeasurableSet (digitEvent (X n) i) := hx n (measurableSet_singleton i)
    filter_upwards [condExp_eventMark_bounds (μ:=μ) (F.le n) hm,hb n] with x hq ht'
    exact ⟨sq_nonneg _,by
      change (digitPosterior μ (F n) (X n) i x-t n x)^2≤1
      change digitPosterior μ (F n) (X n) i x∈Icc 0 1 at hq
      have H : |digitPosterior μ (F n) (X n) i x-t n x|≤1 := abs_le.mpr
        ⟨by linarith [hq.1,ht'.2],by linarith [hq.2,ht'.1]⟩
      simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr H⟩
  have hW (n i) : MemLp (w n i) 2 μ := by
    apply MemLp.of_bound ((hwm n i).mono (F.le n) le_rfl).aestronglyMeasurable 1
    exact (hWB n i).mono (fun x hx=>by rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  have hm (n) : Measurable[F (n+1)] (h n) := by
    have e : h n=(fun x=>∑ i,w n i x*(1-eventMark (digitEvent (X n) i) x)) := by
      funext x
      simp only [h,omittedDigitWeight,Finset.sum_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
    rw [e]
    apply Finset.measurable_sum
    intro i _
    exact ((hwm n i).mono (F.mono (Nat.le_succ n)) le_rfl).mul
      (measurable_const.sub (measurable_const.indicator ((hX n) (measurableSet_singleton i))))
  have hHB (n) : ∀ᵐ x ∂μ,h n x∈Icc 0 (Fintype.card V:ℝ) := by
    filter_upwards [ae_all_iff.mpr (hWB n)] with x hx
    have he (i : V) : (w n i*(1-eventMark (digitEvent (X n) i))) x∈Icc 0 1 := by
      have hz := eventMark_bounds (digitEvent (X n) i) x
      simp only [Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
      exact ⟨mul_nonneg (hx i).1 (sub_nonneg.mpr hz.2),
        (mul_le_mul (hx i).2 (by linarith [hz.1]) (sub_nonneg.mpr hz.2) zero_le_one).trans_eq (one_mul 1)⟩
    change (∑ i,w n i*(1-eventMark (digitEvent (X n) i))) x ∈ Icc 0 (Fintype.card V:ℝ)
    rw [Finset.sum_apply]
    refine ⟨Finset.sum_nonneg (fun i _=>(he i).1),?_⟩
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(he i).2))
  have hE (n) : μ[h n | F n]=ᵐ[μ] digitPredictablePenalty μ (F n) (X n) (w n) :=
    condExp_omittedDigitWeight (F.le n) (hx n) (w n) (fun i=>(hwm n i).stronglyMeasurable) (hW n)
  have hTrans := finite_slice_predictable_sum_iff m₀ F h hm (Fintype.card V:ℝ) hHB
  have hOff' : ∀ᵐ x ∂μ,(∑' n,ENNReal.ofReal (h n x))<∞ := by
    filter_upwards [hOff] with x hx
    have eq (n : ℕ) : h n x=∑ v∈Finset.univ.erase (0:V),w n (X n x+v) x :=
      (shift_sum_omits_actual_digit (X n) (w n) x).symm
    simpa only [eq,w,digitSquaredWeight] using hx
  filter_upwards [hTrans,hOff',ae_all_iff.mpr hE] with x ht ho he
  have eq (n : ℕ) : (μ[h n | F n]) x=
      ∑ i,(1-digitPosterior μ (F n) (X n) i x)*(digitPosterior μ (F n) (X n) i x-t n x)^2 := by
    rw [he n]
    unfold digitPredictablePenalty
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,w,digitSquaredWeight,mul_comm]
  simpa only [eq] using ht.mp ho

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_slice_actual_penalty_transfer

open Set Filter MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {V : Type*} [Fintype V] [Nonempty V]

def revealThreshold (V : Type*) [Fintype V] : ℝ := (2*(Fintype.card V:ℝ))⁻¹

def digitPenalty (q : V→ℝ) (t : ℝ) : ℝ :=
  ∑ i,(1-q i)*(q i-t)^2

def uniformSquare (q : V→ℝ) : ℝ := ∑ i,(q i-(Fintype.card V:ℝ)⁻¹)^2

theorem cardPos_real : 0<(Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos

theorem revealThreshold_pos : 0<revealThreshold V := by
  exact inv_pos.mpr (mul_pos (by norm_num) (cardPos_real (V:=V)))

theorem revealThreshold_le_half : revealThreshold V≤1/2 := by
  have h : (1:ℝ)≤Fintype.card V := by exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α:=V)))
  rw [one_div]
  unfold revealThreshold
  exact (inv_le_inv₀ (mul_pos (by norm_num) (cardPos_real (V:=V))) (by norm_num)).2 (by linarith)

omit [Nonempty V] in
theorem digitPenalty_nonneg (q : V→ℝ) (t : ℝ) (hq : ∀ i,q i≤1) :
    0≤digitPenalty q t := Finset.sum_nonneg (fun i _=>mul_nonneg (sub_nonneg.mpr (hq i)) (sq_nonneg _))

omit [Nonempty V] in
theorem digitPenalty_single (q : V→ℝ) (t : ℝ) (hq : ∀ i,q i≤1) (i : V) :
    (1-q i)*(q i-t)^2≤digitPenalty q t :=
  Finset.single_le_sum (f:=fun j=>(1-q j)*(q j-t)^2)
    (fun j _=>mul_nonneg (sub_nonneg.mpr (hq j)) (sq_nonneg _)) (Finset.mem_univ _)

theorem revealed_penalty_bound (q : V→ℝ) (t : ℝ) (hq : ∀ i,q i≤1)
    (hs : (∑ i,q i)=1) (a : V) (ha : ∀ i,q i≤q a) (ht : t<revealThreshold V) :
    1-q a≤((revealThreshold V)^2)⁻¹*digitPenalty q t := by
  have hN := cardPos_real (V:=V)
  have hmax : (Fintype.card V:ℝ)⁻¹≤q a := by
    have H := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>ha i)
    rw [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] at H
    simpa only [one_div] using (div_le_iff₀ hN).mpr H
  have he : (Fintype.card V:ℝ)⁻¹=2*revealThreshold V := by
    unfold revealThreshold
    field_simp
  have hp := revealThreshold_pos (V:=V)
  have hh : revealThreshold V≤q a-t := by linarith
  have hsquare := (sq_le_sq₀ hp.le (hp.le.trans hh)).2 hh
  have H := (mul_le_mul_of_nonneg_left hsquare (sub_nonneg.mpr (hq a))).trans (digitPenalty_single q t hq a)
  simpa only [div_eq_inv_mul, mul_comm] using (le_div_iff₀ (sq_pos_of_pos hp)).2 H

theorem uniformSquare_min (q : V→ℝ) (t : ℝ) (hs : (∑ i,q i)=1) :
    uniformSquare q≤∑ i,(q i-t)^2 := by
  let u := (Fintype.card V:ℝ)⁻¹
  have hN := cardPos_real (V:=V)
  have hzero : (∑ i,(q i-u))=0 := by
    simp only [Finset.sum_sub_distrib,hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    dsimp [u]
    rw [mul_inv_cancel₀ hN.ne',sub_self]
  have hEq (i : V) : (q i-t)^2=(q i-u)^2+2*(u-t)*(q i-u)+(u-t)^2 := by ring
  change (∑ i,(q i-u)^2)≤_
  simp_rw [hEq,Finset.sum_add_distrib]
  rw [←Finset.mul_sum,hzero,mul_zero,add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _=>sq_nonneg _))

def freeTolerance (V : Type*) [Fintype V] : ℝ := revealThreshold V/2

def freePenaltyConstant (V : Type*) [Fintype V] : ℝ :=
  (freeTolerance V)⁻¹+2*(Fintype.card V:ℝ)*((freeTolerance V)^2)⁻¹

theorem freeTolerance_pos : 0<freeTolerance V := half_pos (revealThreshold_pos (V:=V))

theorem freeTolerance_le_half : freeTolerance V≤1/2 := by
  unfold freeTolerance
  linarith [revealThreshold_le_half (V:=V)]

theorem freePenaltyConstant_nonneg : 0≤freePenaltyConstant V := by
  unfold freePenaltyConstant
  exact add_nonneg (inv_nonneg.mpr (freeTolerance_pos (V:=V)).le)
    (mul_nonneg (by positivity) (inv_nonneg.mpr (sq_nonneg _)))

omit [Nonempty V] in
theorem digit_le_of_other (q : V→ℝ) (hs : (∑ i,q i)=1) (hq : ∀ i,0≤q i)
    {i j : V} (hij : i≠j) : q j≤1-q i := by
  have H := Finset.sum_erase_add (Finset.univ : Finset V) q (Finset.mem_univ i)
  rw [hs] at H
  have h := Finset.single_le_sum (fun k _=>hq k)
    (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩)
  linarith

theorem free_penalty_bound [Nontrivial V] (q : V→ℝ) (t : ℝ) (hq : ∀ i,q i∈Icc 0 1)
    (hs : (∑ i,q i)=1) (ht : revealThreshold V≤t) :
    uniformSquare q≤freePenaltyConstant V*digitPenalty q t := by
  let η := freeTolerance V
  let D := digitPenalty q t
  have hη : 0<η := freeTolerance_pos (V:=V)
  have hD : 0≤D := digitPenalty_nonneg q t (fun i=>(hq i).2)
  have hη' : η≤1/2 := freeTolerance_le_half (V:=V)
  by_cases h : ∀ i,q i≤1-η
  · have H : η*uniformSquare q≤D := calc
      _ ≤ η*∑ i,(q i-t)^2 :=
        mul_le_mul_of_nonneg_left (uniformSquare_min q t hs) hη.le
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (by linarith [h i]) (sq_nonneg _))
    have H' : uniformSquare q≤η⁻¹*D := by
      rw [←div_eq_inv_mul]
      exact (le_div_iff₀ hη).2 (by simpa only [mul_comm] using H)
    refine H'.trans (mul_le_mul_of_nonneg_right ?_ hD)
    change η⁻¹≤η⁻¹+2*(Fintype.card V:ℝ)*(η^2)⁻¹
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (inv_nonneg.mpr (sq_nonneg _)))
  · obtain ⟨i,hi⟩ := not_forall.mp h
    obtain ⟨j,hij⟩ := exists_ne i
    have hj : q j≤1-q i := digit_le_of_other q hs (fun k=>(hq k).1) hij.symm
    have hjη : q j<η := lt_of_le_of_lt hj (by linarith [lt_of_not_ge hi])
    have htη : η≤t-q j := by
      have hh : 2*η=revealThreshold V := by dsimp [η,freeTolerance]; ring
      linarith
    have hS : η^2≤(q j-t)^2 := by
      have T := (sq_le_sq₀ hη.le (hη.le.trans htη)).mpr htη
      nlinarith
    have hsmall : (1/2:ℝ)*η^2≤D := calc
      _ ≤ (1-q j)*(q j-t)^2 := mul_le_mul (by linarith) hS (sq_nonneg _) (by linarith)
      _ ≤ _ := digitPenalty_single q t (fun i=>(hq i).2) j
    have hη2 := sq_pos_of_pos hη
    have hcard : uniformSquare q≤(Fintype.card V:ℝ) := by
      calc
        _ ≤ ∑ _i : V,(1:ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          have hinv : (Fintype.card V:ℝ)⁻¹≤1 := (inv_le_one₀ (cardPos_real (V:=V))).2
            (by exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α:=V))))
          have h0 : 0≤(Fintype.card V:ℝ)⁻¹ := inv_nonneg.mpr (cardPos_real (V:=V)).le
          have hh : |q j-(Fintype.card V:ℝ)⁻¹|≤1 := abs_le.mpr
            ⟨by linarith [(hq j).1],by linarith [(hq j).2]⟩
          simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 hh
        _ = _ := by simp
    have hD' : 1≤2*(η^2)⁻¹*D := by
      have h1 : η^2≤2*D := by linarith
      have H := (le_div_iff₀ hη2).mpr (by simpa using h1 : 1*η^2≤2*D)
      convert H using 1
      rw [div_eq_mul_inv]
      ring
    refine hcard.trans ?_
    calc
      _ = (Fintype.card V:ℝ)*1 := (mul_one _).symm
      _ ≤ (Fintype.card V:ℝ)*(2*(η^2)⁻¹*D) := mul_le_mul_of_nonneg_left hD' (cardPos_real (V:=V)).le
      _ = (2*(Fintype.card V:ℝ)*(η^2)⁻¹)*D := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hD
        change _≤η⁻¹+_
        exact le_add_of_nonneg_left (inv_nonneg.mpr hη.le)

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.revealed_penalty_bound
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.free_penalty_bound

open Set Filter MeasureTheory MeasurableSpace
open scoped Classical ENNReal NNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.PredictionChange
  (eventMark eventMark_bounds eventMark_memLp condExp_eventMark_bounds)

variable {Ω V : Type*} {m₀ : MeasurableSpace Ω} [Fintype V] [Nonempty V]
  [MeasurableSpace V] [MeasurableSingletonClass V] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Nonempty V] in
theorem digitPosterior_sum {m : MeasurableSpace Ω} (hm : m≤m₀)
    {X : Ω→V} (hX : @Measurable Ω V m₀ _ X) :
    (∑ i,digitPosterior μ m X i)=ᵐ[μ] (1:Ω→ℝ) := by
  have hsum : (∑ i,eventMark (digitEvent X i))=(1:Ω→ℝ) := by
    funext x
    simp only [Finset.sum_apply,Pi.one_apply]
    rw [Finset.sum_eq_single (X x)]
    · simp [eventMark,digitEvent]
    · intro i _ hi
      simp [eventMark,digitEvent,hi.symm]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have H := condExp_finsetSum (μ:=μ) (s:=Finset.univ) (f:=fun i=>eventMark (digitEvent X i))
    (fun i _=>(eventMark_memLp (μ:=μ) (hX (measurableSet_singleton i))).integrable one_le_two) m
  rw [hsum] at H
  change μ[(fun _ : Ω=>(1:ℝ)) | m]=ᵐ[μ] _ at H
  rw [condExp_const hm] at H
  exact H.symm

omit [MeasurableSingletonClass V] in
theorem exists_measurable_digit_maximizer (m : MeasurableSpace Ω) (q : V→Ω→ℝ)
    (hq : ∀ i,Measurable[m] (q i)) :
    ∃ p : Ω→V,Measurable[m] p ∧ ∀ x i,q i x≤q (p x) x := by
  obtain ⟨f,hf⟩ := exists_surjective_nat V
  let P (x : Ω) (n : ℕ) : Prop := ∀ i,q i x≤q (f n) x
  have hP (x : Ω) : ∃ n,P x n := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun i=>q i x) Finset.univ_nonempty
    obtain ⟨n,rfl⟩ := hf i
    exact ⟨n,fun j=>hi j (Finset.mem_univ _)⟩
  have hPM (n : ℕ) : MeasurableSet[m] {x | P x n} := by
    have e : {x | P x n}=⋂ i : V,{x | q i x≤q (f n) x} := by ext x; simp [P]
    rw [e]
    exact MeasurableSet.iInter (fun i=>measurableSet_le (hq i) (hq (f n)))
  exact ⟨fun x=>f (Nat.find (hP x)),(measurable_of_countable f).comp (measurable_find hP hPM),
    fun x=>Nat.find_spec (hP x)⟩

theorem finite_of_indicator_sum_lt_top (p : ℕ→Prop)
    (h : (∑' n,if p n then (1:ℝ≥0∞) else 0)<∞) : {n | p n}.Finite := by
  by_contra H
  have hInf : {n | p n}.Infinite := H
  obtain ⟨k,hk⟩ := exists_nat_gt (∑' n,if p n then (1:ℝ≥0∞) else 0).toReal
  obtain ⟨u,hu,huCard⟩ := hInf.exists_subset_card_eq k
  have he (n : ℕ) (hn : n∈u) : (if p n then (1:ℝ≥0∞) else 0)=1 := ite_eq_left (hu hn)
  have hle := ENNReal.sum_le_tsum (f:=fun n=>if p n then (1:ℝ≥0∞) else 0) u
  rw [Finset.sum_congr rfl he,Finset.sum_const,huCard,nsmul_one] at hle
  have H' := (ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top k) h.ne).2 hle
  exact (not_le_of_gt hk) (by simpa only [ENNReal.toReal_natCast] using H')

theorem tsum_ofReal_le_scaled {a b : ℕ→ℝ} {C : ℝ} (hC : 0≤C)
    (h : ∀ n,a n≤C*b n) :
    (∑' n,ENNReal.ofReal (a n))≤ENNReal.ofReal C*(∑' n,ENNReal.ofReal (b n)) := by
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [←ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h n)

theorem finite_slice_revealed_and_free [AddGroup V] [Nontrivial V]
    (F : Filtration ℕ m₀) (X : ℕ→Ω→V) (t : ℕ→Ω→ℝ)
    (hX : ∀ n,Measurable[F (n+1)] (X n)) (ht : ∀ n,Measurable[F n] (t n))
    (hb : ∀ n,∀ᵐ x ∂μ,t n x∈Icc 0 1)
    (hOff : ∀ᵐ x ∂μ,(∑' n,ENNReal.ofReal (∑ v∈Finset.univ.erase (0:V),
      (digitPosterior μ (F n) (X n) (X n x+v) x-t n x)^2))<∞) :
    ∃ p : ℕ→Ω→V,(∀ n,Measurable[F n] (p n)) ∧
      (∀ n x i,digitPosterior μ (F n) (X n) i x≤digitPosterior μ (F n) (X n) (p n x) x) ∧
      ∀ᵐ x ∂μ,
        {n | t n x<revealThreshold V ∧ X n x≠p n x}.Finite ∧
        (∑' n,ENNReal.ofReal (if t n x<revealThreshold V then
          1-digitPosterior μ (F n) (X n) (p n x) x else 0))<∞ ∧
        (∑' n,ENNReal.ofReal (if t n x<revealThreshold V then 0 else
          uniformSquare (fun i=>digitPosterior μ (F n) (X n) i x)))<∞ := by
  let q := fun n=>digitPosterior μ (F n) (X n)
  let D := fun n x=>digitPenalty (fun i=>q n i x) (t n x)
  have hx (n : ℕ) : Measurable (X n) := (hX n).mono (F.le _) le_rfl
  have hqb (n : ℕ) : ∀ᵐ x ∂μ,∀ i,q n i x∈Icc 0 1 :=
    ae_all_iff.mpr (fun i=>condExp_eventMark_bounds (μ:=μ) (F.le n) (hx n (measurableSet_singleton i)))
  have hqs (n : ℕ) : ∀ᵐ x ∂μ,(∑ i,q n i x)=1 := by
    filter_upwards [digitPosterior_sum (μ:=μ) (F.le n) (hx n)] with x h
    simpa only [q,Finset.sum_apply,Pi.one_apply] using h
  choose p hp hmax using fun n=>exists_measurable_digit_maximizer (F n) (q n)
    (fun _=>stronglyMeasurable_condExp.measurable)
  refine ⟨p,hp,hmax,?_⟩
  have hD : ∀ᵐ x ∂μ,(∑' n,ENNReal.ofReal (D n x))<∞ :=
    finite_slice_actual_penalty_transfer F X t hX ht hb hOff
  let R (n : ℕ) (x : Ω) := t n x<revealThreshold V
  let r (n : ℕ) (x : Ω) := if R n x then 1-q n (p n x) x else 0
  let f (n : ℕ) (x : Ω) := if R n x then 0 else uniformSquare (fun i=>q n i x)
  have hBounds : ∀ᵐ x ∂μ,
      (∑' n,ENNReal.ofReal (r n x))<∞ ∧ (∑' n,ENNReal.ofReal (f n x))<∞ := by
    filter_upwards [hD,ae_all_iff.mpr hqb,ae_all_iff.mpr hqs] with x hD' hqb' hqs'
    constructor
    · refine lt_of_le_of_lt (tsum_ofReal_le_scaled
        (inv_nonneg.mpr (sq_nonneg (revealThreshold V))) (fun n=>?_))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD')
      by_cases H : R n x
      · exact (ite_eq_left H).trans_le (revealed_penalty_bound (fun i=>q n i x) (t n x)
          (fun i=>(hqb' n i).2) (hqs' n) (p n x) (hmax n x) H)
      · simp only [r,ite_eq_right H]
        exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (digitPenalty_nonneg _ _ (fun i=>(hqb' n i).2))
    · refine lt_of_le_of_lt (tsum_ofReal_le_scaled
        (freePenaltyConstant_nonneg (V:=V)) (fun n=>?_)) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD')
      by_cases H : R n x
      · simp only [f,ite_eq_left H]
        exact mul_nonneg (freePenaltyConstant_nonneg (V:=V)) (digitPenalty_nonneg _ _ (fun i=>(hqb' n i).2))
      · exact (ite_eq_right H).trans_le (free_penalty_bound (fun i=>q n i x) (t n x)
          (hqb' n) (hqs' n) (le_of_not_gt H))
  let A (n : ℕ) (i : V) := {x | R n x ∧ p n x=i}
  let w (n : ℕ) (i : V) := eventMark (A n i)
  let H := fun n=>omittedDigitWeight (X n) (w n)
  have hA (n i) : MeasurableSet[F n] (A n i) :=
    (measurableSet_lt (ht n) measurable_const).inter (hp n (measurableSet_singleton _))
  have hwM (n i) : Measurable[F n] (w n i) := measurable_const.indicator (hA n i)
  have hw (n i) : MemLp (w n i) 2 μ := eventMark_memLp ((F.le n) _ (hA n i))
  have hSelect (x : Ω) (n : ℕ) (u : V→ℝ) :
      (∑ i,u i*w n i x)=if R n x then u (p n x) else 0 := by
    by_cases hr : R n x
    · rw [ite_eq_left hr,Finset.sum_eq_single (p n x)]
      · simp [w,eventMark,A,hr]
      · intro i _ hi
        simp [w,eventMark,A,hr,hi.symm]
      · intro hi
        exact (hi (Finset.mem_univ _)).elim
    · simp [w,eventMark,A,hr]
  have hH (n x) : H n x=if R n x ∧ X n x≠p n x then 1 else 0 := by
    have H' := hSelect x n (fun i=>1-eventMark (digitEvent (X n) i) x)
    change (∑ i,w n i*(1-eventMark (digitEvent (X n) i))) x=_
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
    simp_rw [mul_comm (w n _ x)]
    rw [H']
    by_cases a : R n x <;> by_cases b : X n x=p n x <;> simp [a,b,eventMark,digitEvent]
  have hHM (n) : Measurable[F (n+1)] (H n) := by
    have e : H n=(fun x=>∑ i,w n i x*(1-eventMark (digitEvent (X n) i) x)) := by
      funext x
      simp only [H,omittedDigitWeight,Finset.sum_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
    rw [e]
    exact Finset.measurable_sum _ (fun i _=>((hwM n i).mono (F.mono (Nat.le_succ n)) le_rfl).mul
      (measurable_const.sub (measurable_const.indicator ((hX n) (measurableSet_singleton i)))))
  have hHB (n) : ∀ᵐ x ∂μ,H n x∈Icc 0 (1:ℝ) :=
    ae_of_all _ (fun x=>by rw [hH]; split <;> simp)
  have hHR (n) : μ[H n | F n]=ᵐ[μ] r n := by
    refine (condExp_omittedDigitWeight (F.le n) (hx n) (w n)
      (fun i=>(hwM n i).stronglyMeasurable) (hw n)).trans ?_
    apply ae_of_all
    intro x
    change (∑ i,w n i*(1-q n i)) x=r n x
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,r]
    simp_rw [mul_comm (w n _ x)]
    exact hSelect x n (fun i=>1-q n i x)
  have hST := finite_slice_predictable_sum_iff m₀ F H hHM 1 hHB
  filter_upwards [hBounds,hST,ae_all_iff.mpr hHR] with x hB ht' hx
  refine ⟨?_,hB.1,hB.2⟩
  apply finite_of_indicator_sum_lt_top
  have ih := ht'.mpr (by simpa only [hx] using hB.1)
  have ee (n : ℕ) : ENNReal.ofReal (H n x)=
      @ite ℝ≥0∞ (t n x<revealThreshold V ∧ X n x≠p n x) (Classical.propDecidable _) 1 0 := by
    rw [hH]
    by_cases hp : t n x<revealThreshold V ∧ X n x≠p n x <;> simp [R,hp]
  simpa only [ee] using ih

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_slice_revealed_and_free

open Set Filter MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.PredictionChange (eventMark graph_conditioning_bayes)

variable {Ω Y A B : Type*} {m₀ : MeasurableSpace Ω}
  [MeasurableSpace Y] [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The chain rule for the actual realized two-digit event, localized to the
first digit which was really read. This uses the original observation and
its exact one-step augmentation, without postulating conditional coupling. -/
theorem realized_digit_pair_chain {H : Ω→Y} {X : Ω→A} {Z : Ω→B}
    (hH : @Measurable Ω Y m₀ _ H) (hX : @Measurable Ω A m₀ _ X) (hZ : @Measurable Ω B m₀ _ Z) :
    let m := (inferInstance : MeasurableSpace Y).comap H
    let m' := (inferInstance : MeasurableSpace (Y×A)).comap (fun w=>(H w,X w))
    ∀ᵐ w ∂μ,
      digitPosterior μ m (fun x=>(X x,Z x)) (X w,Z w) w=
        digitPosterior μ m (X : Ω→A) (X w) w*digitPosterior μ m' Z (Z w) w := by
  dsimp only
  let m := (inferInstance : MeasurableSpace Y).comap H
  let m' := (inferInstance : MeasurableSpace (Y×A)).comap (fun w=>(H w,X w))
  have h (a : A) (b : B) :
      ∀ᵐ w ∂μ,X w=a→digitPosterior μ m (fun x=>(X x,Z x)) (a,b) w=
        digitPosterior μ m X a w*digitPosterior μ m' Z b w := by
    let E := digitEvent X a
    let I := digitEvent Z b
    let P := digitEvent (fun x=>(X x,Z x)) (a,b)
    have hI : @MeasurableSet Ω m₀ I := hZ (measurableSet_singleton b)
    have ht := graph_conditioning_bayes (μ:=μ) hH hX (measurable_const (a:=a)) hI
    have heq : eventMark I*eventMark E=eventMark P := by
      funext x
      by_cases hx : X x=a <;> by_cases hz : Z x=b <;>
        simp [I,E,P,digitEvent,eventMark,hx,hz]
    change ∀ᵐ w ∂μ,w∈E→μ[eventMark I*eventMark E | m] w=
      μ[eventMark I|m'] w * μ[eventMark E|m] w at ht
    rw [heq] at ht
    filter_upwards [ht] with w hw hw'
    exact (hw hw').trans (mul_comm _ _)
  filter_upwards [ae_all_iff.mpr (fun a=>ae_all_iff.mpr (h a))] with w hw
  exact hw (X w) (Z w) rfl

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.realized_digit_pair_chain


open Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

theorem tendsto_zero_of_nonnegative_mass_finite (a : ℕ→ℝ)
    (ha : ∀ n,0≤a n) (h : (∑' n,ENNReal.ofReal (a n))<∞) :
    Tendsto a atTop (𝓝 0) := by
  let f : ℕ→ℝ≥0 := fun n=>⟨a n,ha n⟩
  have hI (n : ℕ) : (f n:ℝ≥0∞)=ENNReal.ofReal (a n) := by
    change (f n:ℝ≥0∞)=ENNReal.ofReal (f n : ℝ)
    exact ENNReal.ofReal_coe_nnreal.symm
  have hs : Summable (fun n=>(f n:ℝ)) :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (by simpa only [hI] using h.ne)
  exact hs.tendsto_atTop_zero

def decodedProbability (u : ℝ) (r : Bool) : ℝ := if r then 1 else u

theorem decodedProbability_mem (u : ℝ) (hu : u∈Icc 0 1) (b : Bool) :
    decodedProbability u b∈Icc 0 1 := by cases b <;> simp [decodedProbability,hu]

theorem realized_probability_fits_phase {u : ℝ} (r : ℕ→Bool) (p : ℕ→ℝ)
    (hp : ∀ n,p n∈Icc 0 1)
    (hR : ℕ→ℝ) (hF : ℕ→ℝ)
    (hr : ∀ n,0≤hR n) (hf : ∀ n,0≤hF n)
    (hRS : (∑' n,ENNReal.ofReal (hR n))<∞) (hFS : (∑' n,ENNReal.ofReal (hF n))<∞)
    (hRfit : ∀ᶠ n in atTop,r n=true→1-p n≤hR n)
    (hFfit : ∀ n,r n=false→(p n-u)^2≤hF n) :
    Tendsto (fun n=>p n-decodedProbability u (r n)) atTop (𝓝 0) := by
  have h₁ := tendsto_zero_of_nonnegative_mass_finite hR hr hRS
  have h₂ := tendsto_zero_of_nonnegative_mass_finite hF hf hFS
  have he : ∀ᶠ n in atTop,‖p n-decodedProbability u (r n)‖≤hR n+Real.sqrt (hF n) := by
    filter_upwards [hRfit] with n hn
    cases er : r n
    · have hS : |p n-u|≤Real.sqrt (hF n) := by
        apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
        rw [sq_abs,Real.sq_sqrt (hf n)]
        exact hFfit n er
      simpa only [er,decodedProbability,Bool.false_eq_true,ite_false,Real.norm_eq_abs] using hS.trans (le_add_of_nonneg_left (hr n))
    · have hS : |p n-1|≤hR n := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hp n).2),neg_sub]
        exact hn er
      simpa only [er,decodedProbability,ite_true,Real.norm_eq_abs] using
        hS.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hT : Tendsto (fun n=>hR n+Real.sqrt (hF n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,add_zero,Function.comp_apply] using h₁.add (Real.continuous_sqrt.continuousAt.tendsto.comp h₂)
  exact squeeze_zero_norm' he hT

theorem multiply_unit_interval_error {a b c d : ℝ} (hb : b∈Icc 0 1) (hc : c∈Icc 0 1) :
    |a*b-c*d|≤|a-c|+|b-d| := by
  have he : a*b-c*d=(a-c)*b+c*(b-d) := by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg hb.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hb.2
  · rw [abs_mul,abs_of_nonneg hc.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hc.2

theorem pair_reads_force_matching {u : ℝ} (hu : u∈Ioo 0 1)
    (r s : ℕ→Bool) (p q : ℕ→ℝ) (j : ℕ→ℕ) (hj : ∀ n,n≤j n)
    (hp : ∀ n,p n∈Icc 0 1) (hq : ∀ n,q n=p (j n)*p (j n+1))
    (hf : Tendsto (fun n=>p n-decodedProbability u (r n)) atTop (𝓝 0))
    (hg : Tendsto (fun n=>q n-decodedProbability (u^2) (s n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,r (j n)=r (j n+1) := by
  let δ := min (1-u) (u-u^2)
  have hδ : 0<δ := lt_min_iff.mpr ⟨sub_pos.mpr hu.2,by nlinarith [mul_pos hu.1 (sub_pos.mpr hu.2)]⟩
  have δ₄ : 0<δ/4 := by positivity
  have hfp := (Metric.tendsto_nhds.mp hf) (δ/4) δ₄
  have hgp := (Metric.tendsto_nhds.mp hg) (δ/4) δ₄
  obtain ⟨N,hN⟩ := eventually_atTop.mp hfp
  filter_upwards [hgp,eventually_ge_atTop N] with n hn hnN
  have h1 : |p (j n)-decodedProbability u (r (j n))|<δ/4 := by
    simpa [Real.dist_eq] using hN (j n) (hnN.trans (hj n))
  have h2 : |p (j n+1)-decodedProbability u (r (j n+1))|<δ/4 := by
    simpa [Real.dist_eq] using hN (j n+1) (hnN.trans ((hj n).trans (Nat.le_succ _)))
  have h3 : |q n-decodedProbability (u^2) (s n)|<δ/4 := by simpa [Real.dist_eq] using hn
  by_contra hne
  have hProd : decodedProbability u (r (j n))*decodedProbability u (r (j n+1))=u := by
    cases h : r (j n) <;> cases h' : r (j n+1) <;> simp_all [decodedProbability]
  have h4 := multiply_unit_interval_error (a:=p (j n)) (b:=p (j n+1))
    (c:=decodedProbability u (r (j n))) (d:=decodedProbability u (r (j n+1)))
    (hp _) (decodedProbability_mem u ⟨hu.1.le,hu.2.le⟩ _)
  rw [hProd,←hq] at h4
  have h5 : |u-decodedProbability (u^2) (s n)|≤|q n-u|+|q n-decodedProbability (u^2) (s n)| := by
    rw [show u-decodedProbability (u^2) (s n)=-(q n-u)+(q n-decodedProbability (u^2) (s n)) by ring]
    simpa only [abs_neg] using abs_add_le (-(q n-u)) (q n-decodedProbability (u^2) (s n))
  have hδ' : δ≤|u-decodedProbability (u^2) (s n)| := by
    cases h : s n
    · change δ≤|u-u^2|
      exact (min_le_right _ _).trans (le_abs_self _)
    · change δ≤|u-1|
      rw [abs_sub_comm]
      exact (min_le_left _ _).trans (le_abs_self _)
  linarith

/-- Both printed staggerings are necessary: together they cover every adjacent pair. -/
theorem staggered_digit_reads_eventually_one_phase {u : ℝ} (hu : u∈Ioo 0 1)
    (r s₀ s₁ : ℕ→Bool) (p q₀ q₁ : ℕ→ℝ)
    (hp : ∀ n,p n∈Icc 0 1)
    (he : ∀ n,q₀ n=p (2*n)*p (2*n+1))
    (ho : ∀ n,q₁ n=p (2*n+1)*p (2*n+2))
    (hf : Tendsto (fun n=>p n-decodedProbability u (r n)) atTop (𝓝 0))
    (h₀ : Tendsto (fun n=>q₀ n-decodedProbability (u^2) (s₀ n)) atTop (𝓝 0))
    (h₁ : Tendsto (fun n=>q₁ n-decodedProbability (u^2) (s₁ n)) atTop (𝓝 0)) :
    ∃ N b,∀ n≥N,r n=b := by
  have H₀ := pair_reads_force_matching hu r s₀ p q₀ (fun n=>2*n) (fun n=>by omega) hp he hf h₀
  have H₁ := pair_reads_force_matching hu r s₁ p q₁ (fun n=>2*n+1) (fun n=>by omega) hp ho hf h₁
  obtain ⟨N,hN⟩ := eventually_atTop.mp (H₀.and H₁)
  have hc (j : ℕ) (hj : 2*N≤j) : r j=r (j+1) := by
    let k := j/2
    have hk : N≤k := by dsimp [k]; omega
    have h := hN k hk
    have hjk : j=2*k ∨ j=2*k+1 := by dsimp [k]; omega
    rcases hjk with e|e
    · rw [e]
      exact h.1
    · rw [e]
      exact h.2
  refine ⟨2*N,r (2*N),?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (hc k hk).symm.trans ih

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.staggered_digit_reads_eventually_one_phase

open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {Ω Y V : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace Y] [MeasurableSpace V]

def digitHistory (H : Ω→Y) (X : ℕ→Ω→V) (n : ℕ) (x : Ω) : Y×(Fin n→V) :=
  (H x,fun i=>X i.1 x)

@[instance_reducible] def digitHistorySpace (H : Ω→Y) (X : ℕ→Ω→V) (n : ℕ) : MeasurableSpace Ω :=
  (inferInstance : MeasurableSpace (Y×(Fin n→V))).comap (digitHistory H X n)

theorem digitHistory_measurable {H : Ω→Y} {X : ℕ→Ω→V} (hH : Measurable H)
    (hX : ∀ j,Measurable (X j)) (n : ℕ) : Measurable (digitHistory H X n) :=
  hH.prodMk (Measurable.of_eval (fun i=>hX i.1))

theorem digitHistorySpace_mono (H : Ω→Y) (X : ℕ→Ω→V) :
    Monotone (digitHistorySpace H X) := by
  intro a b hab
  let R : (Y×(Fin b→V))→Y×(Fin a→V) :=
    fun z=>(z.1,fun i=>z.2 (Fin.castLE hab i))
  have hR : Measurable R := measurable_fst.prodMk (Measurable.of_eval (fun _=>
    (measurable_pi_apply _).comp measurable_snd))
  exact (hR.comp (Measurable.of_comap_le (f:=digitHistory H X b) le_rfl)).comap_le

def finiteDigitFiltration (H : Ω→Y) (X : ℕ→Ω→V)
    (hH : @Measurable Ω Y m₀ _ H) (hX : ∀ n,@Measurable Ω V m₀ _ (X n)) :
    Filtration ℕ m₀ where
  seq := digitHistorySpace H X
  mono' := digitHistorySpace_mono H X
  le' n := (digitHistory_measurable hH hX n).comap_le

theorem digit_next_measurable (H : Ω→Y) (X : ℕ→Ω→V) (n : ℕ) :
    Measurable[digitHistorySpace H X (n+1)] (X n) :=
  ((measurable_pi_apply (Fin.last n)).comp measurable_snd).comp
    (Measurable.of_comap_le (f:=digitHistory H X (n+1)) le_rfl)

def historySnoc (Y V : Type*) [MeasurableSpace Y] [MeasurableSpace V] (n : ℕ) :
    ((Y×(Fin n→V))×V)≃ᵐ(Y×(Fin (n+1)→V)) where
  toEquiv :=
    { toFun := fun p=>(p.1.1,Fin.snoc p.1.2 p.2)
      invFun := fun p=>((p.1,Fin.init p.2),p.2 (Fin.last n))
      left_inv := by rintro ⟨⟨y,p⟩,v⟩; simp
      right_inv := by rintro ⟨y,p⟩; simp }
  measurable_toFun := by
    apply (measurable_fst.comp measurable_fst).prodMk
    apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [Fin.snoc_last] using
        (measurable_snd : Measurable (Prod.snd : ((Y×(Fin n→V))×V)→V))
    · simp only [Fin.snoc_castSucc]
      change Measurable ((fun z : Fin n→V=>z j) ∘
        (Prod.snd ∘ Prod.fst : ((Y×(Fin n→V))×V)→(Fin n→V)))
      exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
  measurable_invFun := by
    exact (measurable_fst.prodMk (Measurable.of_eval (fun i=>
      (measurable_pi_apply (Fin.castSucc i)).comp measurable_snd))).prodMk
      ((measurable_pi_apply (Fin.last n)).comp measurable_snd)

theorem historyAppended (H : Ω→Y) (X : ℕ→Ω→V) (n : ℕ) (x : Ω) :
    historySnoc Y V n (digitHistory H X n x,X n x)=digitHistory H X (n+1) x := by
  change (H x,Fin.snoc (α:=fun _=>V) (fun i : Fin n=>X i.1 x) (X n x))=(H x,fun i : Fin (n+1)=>X i.1 x)
  apply Prod.ext
  · rfl
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · change Fin.snoc (α:=fun _=>V) (fun i : Fin n=>X i.1 x) (X n x) (Fin.last n)=X n x
    exact Fin.snoc_last (α:=fun _=>V) _ _
  · change Fin.snoc (α:=fun _=>V) (fun i : Fin n=>X i.1 x) (X n x) (Fin.castSucc j)=X j.1 x
    exact Fin.snoc_castSucc (α:=fun _=>V) _ _ _

theorem digitHistorySpace_next (H : Ω→Y) (X : ℕ→Ω→V) (n : ℕ) :
    digitHistorySpace H X (n+1)=
      (inferInstance : MeasurableSpace ((Y×(Fin n→V))×V)).comap (fun w=>(digitHistory H X n w,X n w)) := by
  let A := fun w=>(digitHistory H X n w,X n w)
  let B := digitHistory H X (n+1)
  let E := historySnoc Y V n
  have he₁ : E ∘ A=B := funext (historyAppended H X n)
  have he₂ : E.symm ∘ B=A := funext (fun x=>
    (congrArg E.symm (historyAppended H X n x)).symm.trans (E.symm_apply_apply _))
  apply le_antisymm
  · have h := E.measurable.comp (Measurable.of_comap_le (f:=A) le_rfl)
    rw [he₁] at h
    exact h.comap_le
  · have h := E.symm.measurable.comp (Measurable.of_comap_le (f:=B) le_rfl)
    rw [he₂] at h
    exact h.comap_le

variable [Fintype V] [MeasurableSingletonClass V] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem history_realized_digit_chain
    {H : Ω→Y} {X : ℕ→Ω→V} (hH : @Measurable Ω Y m₀ _ H)
    (hX : ∀ n,@Measurable Ω V m₀ _ (X n)) :
    ∀ᵐ x ∂μ,∀ n,
      digitPosterior μ (digitHistorySpace H X n) (fun w=>(X n w,X (n+1) w))
        (X n x,X (n+1) x) x=
        digitPosterior μ (digitHistorySpace H X n) (X n) (X n x) x*
          digitPosterior μ (digitHistorySpace H X (n+1)) (X (n+1)) (X (n+1) x) x := by
  apply ae_all_iff.mpr
  intro n
  rw [digitHistorySpace_next H X n]
  exact realized_digit_pair_chain (digitHistory_measurable hH hX n) (hX n) (hX (n+1))

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.history_realized_digit_chain

open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.PredictionChange (condExp_eventMark_bounds)

variable {Ω Y V : Type*} {m₀ : MeasurableSpace Ω}
  [MeasurableSpace Y] [Fintype V] [Nontrivial V] [AddGroup V] [MeasurableSpace V]
  [MeasurableSingletonClass V] {μ : Measure Ω} [IsProbabilityMeasure μ]

def ObservedShiftBudget (μ : Measure Ω) (F : Filtration ℕ m₀)
    (X : ℕ→Ω→V) (t : ℕ→Ω→ℝ) : Prop :=
  ∀ᵐ x ∂μ,(∑' n,ENNReal.ofReal (∑ v∈Finset.univ.erase (0:V),
    (digitPosterior μ (F n) (X n) (X n x+v) x-t n x)^2))<∞

def actualDigitProbability (μ : Measure Ω) (F : Filtration ℕ m₀) (X : ℕ→Ω→V)
    (n : ℕ) (x : Ω) : ℝ := digitPosterior μ (F n) (X n) (X n x) x

def phaseBit (V : Type*) [Fintype V] (t : ℝ) : Bool := decide (t<revealThreshold V)

theorem realized_digit_probabilities_follow_phases
    (F : Filtration ℕ m₀) (X : ℕ→Ω→V) (t : ℕ→Ω→ℝ)
    (hX : ∀ n,Measurable[F (n+1)] (X n)) (ht : ∀ n,Measurable[F n] (t n))
    (hb : ∀ n,∀ᵐ x ∂μ,t n x∈Icc 0 1)
    (hOff : ObservedShiftBudget μ F X t) :
    ∃ p : ℕ→Ω→V,(∀ n,Measurable[F n] (p n)) ∧
      ∀ᵐ x ∂μ,
        (∀ n,actualDigitProbability μ F X n x∈Icc 0 1) ∧
        {n | t n x<revealThreshold V ∧ X n x≠p n x}.Finite ∧
        Tendsto (fun n=>actualDigitProbability μ F X n x-
          decodedProbability (Fintype.card V:ℝ)⁻¹ (phaseBit V (t n x))) atTop (𝓝 0) := by
  let q := fun n=>digitPosterior μ (F n) (X n)
  obtain ⟨p,hp,_,H⟩ := finite_slice_revealed_and_free F X t hX ht hb hOff
  have hQ (n) : ∀ᵐ x ∂μ,∀ i,q n i x∈Icc 0 1 := ae_all_iff.mpr (fun i=>
    condExp_eventMark_bounds (μ:=μ) (F.le n) (((hX n).mono (F.le _) le_rfl) (measurableSet_singleton i)))
  refine ⟨p,hp,?_⟩
  filter_upwards [H,ae_all_iff.mpr hQ] with x hx hq
  obtain ⟨hfin,hR,hF⟩ := hx
  refine ⟨fun n=>hq n (X n x),hfin,?_⟩
  let R := fun n=>if t n x<revealThreshold V then 1-q n (p n x) x else 0
  let Q := fun n=>if t n x<revealThreshold V then 0 else uniformSquare (fun i=>q n i x)
  have hR0 (n) : 0≤R n := by
    unfold R
    split
    · exact sub_nonneg.mpr (hq n (p n x)).2
    · exact le_rfl
  have hQ0 (n) : 0≤Q n := by
    unfold Q
    split
    · exact le_rfl
    · exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  refine realized_probability_fits_phase _ _ (fun n=>hq n (X n x)) R Q hR0 hQ0 hR hF ?_ ?_
  · obtain ⟨N,hN⟩ := hfin.bddAbove
    filter_upwards [eventually_ge_atTop (N+1)] with n hn ht'
    have hr : t n x<revealThreshold V := of_decide_eq_true ht'
    have hp' : X n x=p n x := by
      by_contra hne
      exact (Nat.not_succ_le_self N) (hn.trans (hN ⟨hr,hne⟩))
    change 1-q n (X n x) x≤R n
    simp [R,hr,hp']
  · intro n ht'
    have hr : ¬t n x<revealThreshold V := of_decide_eq_false ht'
    change (q n (X n x) x-(Fintype.card V:ℝ)⁻¹)^2≤Q n
    rw [show Q n=uniformSquare (fun i=>q n i x) from ite_eq_right hr]
    exact Finset.single_le_sum (f:=fun i=>(q n i x-(Fintype.card V:ℝ)⁻¹)^2)
      (fun _ _=>sq_nonneg _) (Finset.mem_univ (X n x))

def staggeredPair (X : ℕ→Ω→V) (o n : ℕ) (x : Ω) : V×V :=
  (X (2*n+o) x,X (2*n+o+1) x)

def staggeredFiltration (F : Filtration ℕ m₀) (o : ℕ) : Filtration ℕ m₀ where
  seq n := F (2*n+o)
  mono' a b hab := F.mono (by omega)
  le' n := F.le _

omit [Fintype V] [Nontrivial V] [AddGroup V] [MeasurableSingletonClass V] in
theorem staggeredPair_measurable (F : Filtration ℕ m₀) (X : ℕ→Ω→V)
    (hX : ∀ n,Measurable[F (n+1)] (X n)) (o n : ℕ) :
    Measurable[staggeredFiltration F o (n+1)] (staggeredPair X o n) :=
  ((hX (2*n+o)).mono (F.mono (by omega :
    2*n+o+1≤2*(n+1)+o)) le_rfl).prodMk
    ((hX (2*n+o+1)).mono (F.mono (by omega :
    2*n+o+1+1≤2*(n+1)+o)) le_rfl)

def labelRevealed (t : ℕ→Y→ℝ) : Set Y :=
  {y | ∃ N,∀ n≥N,t n y<revealThreshold V}

omit [Nontrivial V] [AddGroup V] [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem labelRevealed_measurable (t : ℕ→Y→ℝ) (ht : ∀ n,Measurable (t n)) :
    MeasurableSet (labelRevealed (V:=V) t) := by
  have he : labelRevealed (V:=V) t=⋃ N : ℕ,⋂ n : {n : ℕ // N≤n},
      {y | t n.1 y<revealThreshold V} := by ext y; simp [labelRevealed]
  rw [he]
  exact MeasurableSet.iUnion (fun _=>MeasurableSet.iInter (fun n=>measurableSet_lt (ht n.1) measurable_const))

theorem finite_slice_three_histories_one_phase
    (H : Ω→Y) (X : ℕ→Ω→V) (hH : @Measurable Ω Y m₀ _ H)
    (hX : ∀ n,@Measurable Ω V m₀ _ (X n)) (T₀ T₁ T₂ : ℕ→Y→ℝ)
    (hT₀ : ∀ n,Measurable (T₀ n)) (hT₁ : ∀ n,Measurable (T₁ n)) (hT₂ : ∀ n,Measurable (T₂ n))
    (hB₀ : ∀ n,∀ᵐ x ∂μ,T₀ n (H x)∈Icc 0 1)
    (hB₁ : ∀ n,∀ᵐ x ∂μ,T₁ n (H x)∈Icc 0 1)
    (hB₂ : ∀ n,∀ᵐ x ∂μ,T₂ n (H x)∈Icc 0 1)
    (hS₀ : ObservedShiftBudget μ (finiteDigitFiltration H X hH hX) X
      (fun n=>T₀ n ∘ H))
    (hS₁ : ObservedShiftBudget μ (staggeredFiltration (finiteDigitFiltration H X hH hX) 0)
      (staggeredPair X 0) (fun n=>T₁ n ∘ H))
    (hS₂ : ObservedShiftBudget μ (staggeredFiltration (finiteDigitFiltration H X hH hX) 1)
      (staggeredPair X 1) (fun n=>T₂ n ∘ H)) :
    MeasurableSet (labelRevealed (V:=V) T₀) ∧
      ∃ p : ℕ→Ω→V,(∀ n,Measurable[finiteDigitFiltration H X hH hX n] (p n)) ∧
        ∀ᵐ x ∂μ,(∀ᶠ n in atTop,T₀ n (H x)<revealThreshold V ↔ H x∈labelRevealed (V:=V) T₀) ∧
          (H x∈labelRevealed (V:=V) T₀→∀ᶠ n in atTop,X n x=p n x) := by
  let F := finiteDigitFiltration H X hH hX
  have hN (n : ℕ) : Measurable[F (n+1)] (X n) := digit_next_measurable H X n
  have hObs (n : ℕ) : Measurable[F n] H :=
    measurable_fst.comp (Measurable.of_comap_le (f:=digitHistory H X n) le_rfl)
  obtain ⟨p,hp,HP⟩ := realized_digit_probabilities_follow_phases (μ:=μ) F X (fun n=>T₀ n ∘ H)
    hN (fun n=>(hT₀ n).comp (hObs n)) hB₀ hS₀
  obtain ⟨_,_,HE⟩ := realized_digit_probabilities_follow_phases (μ:=μ) (staggeredFiltration F 0)
    (staggeredPair X 0) (fun n=>T₁ n ∘ H) (staggeredPair_measurable F X hN 0)
    (fun n=>(hT₁ n).comp (hObs (2*n+0))) hB₁ hS₁
  obtain ⟨_,_,HO⟩ := realized_digit_probabilities_follow_phases (μ:=μ) (staggeredFiltration F 1)
    (staggeredPair X 1) (fun n=>T₂ n ∘ H) (staggeredPair_measurable F X hN 1)
    (fun n=>(hT₂ n).comp (hObs (2*n+1))) hB₂ hS₂
  refine ⟨labelRevealed_measurable T₀ hT₀,p,hp,?_⟩
  filter_upwards [HP,HE,HO,history_realized_digit_chain (μ:=μ) hH hX] with x hx he ho hc
  let u := (Fintype.card V:ℝ)⁻¹
  have hu : u∈Ioo 0 1 := ⟨inv_pos.mpr cardPos_real,
    (inv_lt_one₀ cardPos_real).2 (by exact_mod_cast (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance))⟩
  have hCard : (Fintype.card (V×V):ℝ)⁻¹=u^2 := by
    rw [Fintype.card_prod,Nat.cast_mul]
    change ((Fintype.card V:ℝ)*(Fintype.card V:ℝ))⁻¹=((Fintype.card V:ℝ)⁻¹)^2
    simp [pow_two]
  have hC₀ (n : ℕ) :
      actualDigitProbability μ (staggeredFiltration F 0) (staggeredPair X 0) n x=
        actualDigitProbability μ F X (2*n) x*actualDigitProbability μ F X (2*n+1) x := by
    exact hc (2*n)
  have hC₁ (n : ℕ) :
      actualDigitProbability μ (staggeredFiltration F 1) (staggeredPair X 1) n x=
        actualDigitProbability μ F X (2*n+1) x*actualDigitProbability μ F X (2*n+2) x := hc (2*n+1)
  obtain ⟨N,b,hN⟩ := staggered_digit_reads_eventually_one_phase hu
    (fun n=>phaseBit V (T₀ n (H x))) (fun n=>phaseBit (V×V) (T₁ n (H x)))
    (fun n=>phaseBit (V×V) (T₂ n (H x))) (fun n=>actualDigitProbability μ F X n x)
    (fun n=>actualDigitProbability μ (staggeredFiltration F 0) (staggeredPair X 0) n x)
    (fun n=>actualDigitProbability μ (staggeredFiltration F 1) (staggeredPair X 1) n x)
    hx.1 hC₀ hC₁ hx.2.2 (by simpa only [hCard,Function.comp_apply] using he.2.2)
    (by simpa only [hCard,Function.comp_apply] using ho.2.2)
  have hLabel : H x∈labelRevealed (V:=V) T₀ ↔ b=true := by
    constructor
    · rintro ⟨k,hk⟩
      have e := hN (max k N) (le_max_right _ _)
      exact e.symm.trans (decide_eq_true (hk _ (le_max_left _ _)))
    · intro hb
      exact ⟨N,fun n hn=>of_decide_eq_true ((hN n hn).trans hb)⟩
  have hPh : ∀ᶠ n in atTop,T₀ n (H x)<revealThreshold V ↔ H x∈labelRevealed (V:=V) T₀ := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hLabel,←hN n hn]
    simp [phaseBit]
  refine ⟨hPh,fun h=>?_⟩
  obtain ⟨M,hM⟩ := hx.2.1.bddAbove
  filter_upwards [hPh,eventually_ge_atTop (M+1)] with n hn horder
  by_contra hne
  exact (Nat.not_succ_le_self M) (horder.trans (hM ⟨hn.mpr h,hne⟩))

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_slice_three_histories_one_phase

open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {Ω Y V : Type*} {m₀ : MeasurableSpace Ω}
  [MeasurableSpace Y] [MeasurableSpace V] [MeasurableSingletonClass V]

omit m₀ in
theorem history_predictor_respects_prefix {H : Ω→Y} {X : ℕ→Ω→V}
    {n : ℕ} {p : Ω→V} (hp : Measurable[digitHistorySpace H X n] p)
    {x y : Ω} (hH : H x=H y) (hX : ∀ i<n,X i x=X i y) :
    p x=p y := by
  have e : digitHistory H X n x=digitHistory H X n y :=
    Prod.ext hH (funext (fun i=>hX i.1 i.2))
  have hs := hp (measurableSet_singleton (p x))
  obtain ⟨A,_,hA⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hx : x∈(digitHistory H X n)⁻¹' A := by rw [hA]; simp
  have hy : y∈(digitHistory H X n)⁻¹' A := by
    change digitHistory H X n y∈A
    exact e ▸ hx
  rw [hA] at hy
  exact (Set.mem_singleton_iff.mp hy).symm

def EventuallyPredicted (X p : ℕ→Ω→V) : Set Ω :=
  {x | ∃ N,∀ n≥N,X n x=p n x}

variable [Countable V] {μ : Measure Ω}

theorem measurableSet_eventuallyPredicted {X p : ℕ→Ω→V}
    (hX : ∀ n,@Measurable Ω V m₀ _ (X n)) (hp : ∀ n,@Measurable Ω V m₀ _ (p n)) :
    MeasurableSet (EventuallyPredicted X p) := by
  have e : EventuallyPredicted X p=⋃ N : ℕ,⋂ n : {n : ℕ // N≤n},
      {x | X n.1 x=p n.1 x} := by ext x; simp [EventuallyPredicted]
  rw [e]
  exact MeasurableSet.iUnion (fun _=>MeasurableSet.iInter
    (fun n=>measurableSet_eq_fun (hX n.1) (hp n.1)))

theorem revealed_tail_countable_digit_records
    {H : Ω→Y} {X p : ℕ→Ω→V} (hp : ∀ n,Measurable[digitHistorySpace H X n] (p n))
    (y : Y) :
    (((fun x n=>X n x) : Ω→ℕ→V) '' (EventuallyPredicted X p ∩ H⁻¹' {y})).Countable := by
  let A : Set Ω := EventuallyPredicted X p ∩ H⁻¹' {y}
  have hgood (x : A) : ∃ N,∀ n≥N,X n x=p n x := x.2.1
  let code : A→Σ N : ℕ,Fin N→V := fun x=>
    ⟨Nat.find (hgood x),fun i=>X i.1 x⟩
  have same (x z : A) (h : code x=code z) : ∀ n,X n x=X n z := by
    have hn : Nat.find (hgood x)=Nat.find (hgood z) := congrArg Sigma.fst h
    have hH : H x=H z :=
      (Set.mem_singleton_iff.mp x.2.2).trans (Set.mem_singleton_iff.mp z.2.2).symm
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hlt : n<Nat.find (hgood x)
      · have e (c d : Σ N : ℕ,Fin N→V) (e : c=d) (i : ℕ) (hc : i<c.1)
          (hd : i<d.1) : c.2 ⟨i,hc⟩=d.2 ⟨i,hd⟩ := by subst d; rfl
        apply e _ _ h n hlt
        change n<Nat.find (hgood z)
        rw [←hn]
        exact hlt
      · rw [Nat.find_spec (hgood x) n (le_of_not_gt hlt),
            Nat.find_spec (hgood z) n (hn ▸ le_of_not_gt hlt)]
        exact history_predictor_respects_prefix (hp n) hH ih
  let q : A→ℕ→V := fun x n=>X n x
  let B : Set (Σ N : ℕ,Fin N→V) := range code
  let v : B→A := fun c=>Classical.choose c.2
  have hv (c : B) : code (v c)=c.1 := Classical.choose_spec c.2
  have e : (fun x n=>X n x) '' A = range (q ∘ v) := by
    ext p'
    constructor
    · rintro ⟨x,hx,rfl⟩
      let c : B := ⟨code ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩⟩
      exact ⟨c,funext (same (v c) ⟨x,hx⟩ (hv c))⟩
    · rintro ⟨c,rfl⟩
      exact ⟨v c,(v c).2,rfl⟩
  change ((fun x n=>X n x) '' A).Countable
  rw [e]
  exact Set.countable_range _

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.revealed_tail_countable_digit_records


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.PredictionChange (eventMark condExp_eventMark_bounds)

variable {Ω : Type*} {M m : MeasurableSpace Ω} {μ : @Measure Ω M} [IsProbabilityMeasure μ]

theorem restrict_trim_eq_withDensity_eventMark (hm : m≤M) {E : Set Ω}
    (hE : @MeasurableSet Ω M E) :
    (μ.restrict E).trim hm=(μ.trim hm).withDensity (fun x=>ENNReal.ofReal (μ[eventMark E|m] x)) := by
  let q := μ[eventMark E|m]
  have hq : Measurable[m] q := stronglyMeasurable_condExp.measurable
  have hqi : Integrable q μ := integrable_condExp
  have he : Integrable (eventMark E) μ := (integrable_const (1:ℝ)).indicator hE
  apply Measure.ext
  intro A hA
  rw [trim_measurableSet_eq hm hA,withDensity_apply _ hA,
    restrict_trim _ _ hA,lintegral_trim hm hq.ennreal_ofReal]
  rw [←ofReal_integral_eq_lintegral_ofReal hqi.integrableOn
    ((condExp_eventMark_bounds (μ:=μ) hm hE).mono (fun _ hx=>hx.1)
      |>.filter_mono (ae_mono Measure.restrict_le_self))]
  rw [setIntegral_condExp hm he hA]
  change μ.restrict E A = ENNReal.ofReal (∫ x in A,E.indicator (fun _=>1:Ω→ℝ) x ∂μ)
  rw [integral_indicator hE,Measure.restrict_restrict hE,integral_const,
    smul_eq_mul,mul_one,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    Measure.restrict_apply (hm _ hA),Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
    Set.inter_comm]

theorem setLIntegral_real_predictable_weight (hm : m≤M) {E : Set Ω}
    (hE : @MeasurableSet Ω M E) {r : Ω→ℝ} (hr : Measurable[m] r) (hr0 : ∀ x,0≤r x) :
    (∫⁻ x in E,ENNReal.ofReal (r x) ∂μ)=
      ∫⁻ x,ENNReal.ofReal ((μ[eventMark E|m] x)*r x) ∂μ := by
  let q := μ[eventMark E|m]
  have hq : Measurable[m] q := stronglyMeasurable_condExp.measurable
  rw [←lintegral_trim hm hr.ennreal_ofReal,restrict_trim_eq_withDensity_eventMark hm hE]
  rw [lintegral_withDensity_eq_lintegral_mul _ hq.ennreal_ofReal hr.ennreal_ofReal]
  rw [lintegral_trim hm (hq.ennreal_ofReal.mul hr.ennreal_ofReal)]
  apply lintegral_congr
  intro x
  exact (ENNReal.ofReal_mul' (hr0 x)).symm

theorem indicator_predictable_memLp_two (hm : m≤M) {E : Set Ω} (hE : @MeasurableSet Ω M E)
    (g : Ω→ℝ) (hg : Measurable[m] g) {C : ℝ}
    (hC : ∀ᵐ x ∂μ,(μ[eventMark E|m] x)*g x^2≤C) :
    MemLp (E.indicator g) 2 μ := by
  have hM : @Measurable Ω ℝ M _ (E.indicator g) := (hg.mono hm le_rfl).indicator hE
  apply (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).2
  refine ⟨(hM.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all μ (fun x=>sq_nonneg (E.indicator g x)))).2 ?_⟩
  have hsq : (fun x=>ENNReal.ofReal ((E.indicator g x)^2)) =
      E.indicator (fun x=>ENNReal.ofReal ((g x)^2)) := by
    ext x
    by_cases h : x∈E <;> simp [h]
  rw [hsq,lintegral_indicator hE,setLIntegral_real_predictable_weight hm hE (hg.pow_const 2)
    (fun _=>sq_nonneg _)]
  exact (lintegral_mono_ae (hC.mono (fun _ hx=>ENNReal.ofReal_le_ofReal hx))).trans_lt
    (by simp)

theorem condExp_weighted_indicator (_hm : m≤M) {E : Set Ω} (hE : @MeasurableSet Ω M E)
    {g : Ω→ℝ} (hg : Measurable[m] g) (hi : Integrable (E.indicator g) μ) :
    μ[E.indicator g | m]=ᵐ[μ] fun x=>g x*μ[eventMark E|m] x := by
  have e : E.indicator g=g*(eventMark E) := by
    funext x
    by_cases h : x∈E <;> simp [eventMark,h]
  rw [e] at hi ⊢
  exact condExp_mul_of_stronglyMeasurable_left hg.stronglyMeasurable hi
    ((integrable_const (1:ℝ)).indicator hE)

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.indicator_predictable_memLp_two
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.condExp_weighted_indicator


open Set
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

theorem log_quadratic_weighted (s : ℝ) (hs : 0≤s) :
    s*(Real.log s)^2≤4*(s-1)^2 := by
  rcases hs.eq_or_lt with rfl|hs
  · simp
  let t := √s
  have ht : 0<t := Real.sqrt_pos.2 hs
  have ht2 : t^2=s := Real.sq_sqrt hs.le
  have hl : Real.log s=2*Real.log t := by
    have h := Real.log_sqrt hs.le
    change Real.log t=Real.log s/2 at h
    linarith
  have hts : 0≤t:=ht.le
  by_cases h : 1≤t
  · have hls : 0≤Real.log t := Real.log_nonneg h
    have hLog : Real.log t≤t-1 := Real.log_le_sub_one_of_pos ht
    have hUpper : 0≤t*(Real.log t) ∧ t*(Real.log t)≤s-1 := by
      refine ⟨mul_nonneg hts hls,(mul_le_mul_of_nonneg_left hLog hts).trans ?_⟩
      nlinarith
    have hSq : (t*Real.log t)^2≤(s-1)^2 := by
      exact pow_le_pow_left₀ hUpper.1 hUpper.2 2
    rw [hl,←ht2]
    calc
      _ = 4*(t*Real.log t)^2 := by ring
      _ ≤ 4*(s-1)^2 := by linarith
      _ = _ := by rw [ht2]
  · have h' : t≤1 := le_of_not_ge h
    have hls : 0≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos hts h')
    have hLog : -Real.log t≤t⁻¹-1 := by
      rw [←Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    have hUpper : 0≤t*(-Real.log t) ∧ t*(-Real.log t)≤1-s := by
      refine ⟨mul_nonneg hts hls,(mul_le_mul_of_nonneg_left hLog hts).trans ?_⟩
      rw [mul_sub,mul_inv_cancel₀ ht.ne',mul_one]
      nlinarith [mul_nonneg hts (sub_nonneg.mpr h')]
    have hSq : (t*(-Real.log t))^2≤(1-s)^2 := by
      exact pow_le_pow_left₀ hUpper.1 hUpper.2 2
    rw [hl,←ht2]
    calc
      _ = 4*(t*(-Real.log t))^2 := by ring
      _ ≤ 4*(1-s)^2 := by linarith
      _ = _ := by rw [ht2]; ring

theorem finite_uniform_log_terms (m : ℝ) (hm : 0<m) (t : ℝ) (ht : 0≤t) :
    t-m⁻¹≤t*Real.log (m*t) ∧ t*Real.log (m*t)≤m*t^2-t ∧
      t*(Real.log (m*t))^2≤4*m*(t-m⁻¹)^2 := by
  refine ⟨?_,?_,?_⟩
  · rcases ht.eq_or_lt with rfl|ht
    · simpa using neg_nonpos.mpr (inv_nonneg.mpr hm.le)
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hm ht))
    rw [Real.log_inv] at h
    have hh := mul_le_mul_of_nonneg_left h ht.le
    rw [mul_sub,mul_inv_rev,←mul_assoc,mul_inv_cancel₀ ht.ne',one_mul,mul_one] at hh
    linarith
  · obtain rfl|htt := ht.eq_or_lt
    · simp
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (mul_pos hm htt)) ht
    nlinarith
  · apply (le_of_mul_le_mul_left ?_ hm)
    calc
      m*(t*(Real.log (m*t))^2) = (m*t)*(Real.log (m*t))^2 := by ring
      _ ≤ 4*(m*t-1)^2 := log_quadratic_weighted _ (mul_nonneg hm.le ht)
      _ = m*(4*m*(t-m⁻¹)^2) := by field_simp

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_uniform_log_terms


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.PredictionChange (eventMark condExp_eventMark_bounds)

variable {Ω V : Type*} {m₀ m : MeasurableSpace Ω} {μ : @Measure Ω m₀} [IsProbabilityMeasure μ]
  [Fintype V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]

def realizedDigitLog (μ : @Measure Ω m₀) (m : MeasurableSpace Ω) (X : Ω→V) (x : Ω) : ℝ :=
  Real.log ((Fintype.card V:ℝ)*digitPosterior μ m X (X x) x)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem uniform_log_row_bounds (q : V→ℝ) (hq : ∀ i,0≤q i) (hq1 : ∑ i,q i=1) :
    let k := (Fintype.card V:ℝ)
    (∑ i,q i*Real.log (k*q i))∈Icc 0 (k*uniformSquare q) ∧
      (∑ i,q i*(Real.log (k*q i))^2)≤4*k*uniformSquare q := by
  let k := (Fintype.card V:ℝ)
  have hk : 0<k := cardPos_real
  have ei : (∑ _i : V,k⁻¹)=1 := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ hk.ne'
  have hExp : k*uniformSquare q=∑ i,(k*q i^2-q i) := by
    unfold uniformSquare
    rw [Finset.mul_sum]
    change (∑ i,k*(q i-k⁻¹)^2)=_
    have h (i : V) : k*(q i-k⁻¹)^2=k*q i^2-q i + (k⁻¹-q i) := by
      field_simp
      ring
    simp_rw [h,Finset.sum_add_distrib]
    rw [Finset.sum_sub_distrib (f:=fun _ : V=>k⁻¹),ei,hq1,sub_self,add_zero]
  change (∑ i,q i*Real.log (k*q i))∈Icc 0 (k*uniformSquare q) ∧ _≤_
  have hlog (i : V) := finite_uniform_log_terms k hk (q i) (hq i)
  refine ⟨⟨?_,?_⟩,?_⟩
  · have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(hlog i).1)
    rwa [Finset.sum_sub_distrib,hq1,ei,sub_self] at h
  · rw [hExp]
    exact Finset.sum_le_sum (fun i _=>(hlog i).2.1)
  · rw [uniformSquare,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _=>(hlog i).2.2)

theorem realized_digit_log_conditional_moments (hm : m≤m₀) {X : Ω→V} (hX : @Measurable Ω V m₀ _ X) :
    MemLp (realizedDigitLog μ m X) 2 μ ∧
    (∀ᵐ x ∂μ, μ[realizedDigitLog μ m X | m] x ∈
      Icc 0 ((Fintype.card V:ℝ)*uniformSquare (fun i=>digitPosterior μ m X i x))) ∧
    (∀ᵐ x ∂μ, μ[fun w=>realizedDigitLog μ m X w^2 | m] x ≤
      4*(Fintype.card V:ℝ)*uniformSquare (fun i=>digitPosterior μ m X i x)) := by
  let k := (Fintype.card V:ℝ)
  let q := digitPosterior μ m X
  let g := fun i x=>Real.log (k*q i x)
  let E := digitEvent X
  let L := realizedDigitLog μ m X
  have hXm (i : V) : @MeasurableSet Ω m₀ (E i) := hX (measurableSet_singleton i)
  have hgm (i : V) : Measurable[m] (g i) :=
    (measurable_const.mul stronglyMeasurable_condExp.measurable).log
  have hqi : ∀ᵐ x ∂μ,∀ i,q i x∈Icc 0 1 := ae_all_iff.mpr (fun i=>
    condExp_eventMark_bounds (μ:=μ) hm (hXm i))
  have hL (i : V) : MemLp ((E i).indicator (g i)) 2 μ := by
    apply indicator_predictable_memLp_two hm (hXm i) _ (hgm i) (C:=4*k*(1+k⁻¹)^2)
    filter_upwards [hqi] with x hx
    have h' : 0≤k⁻¹ := inv_nonneg.mpr (cardPos_real (V:=V)).le
    have ht : |q i x-k⁻¹|≤1+k⁻¹ :=
      abs_le.mpr ⟨by linarith [(hx i).1],by linarith [(hx i).2]⟩
    have hsq : (q i x-k⁻¹)^2≤(1+k⁻¹)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
    exact (finite_uniform_log_terms k cardPos_real (q i x) (hx i).1).2.2.trans
      (mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) (cardPos_real (V:=V)).le))
  have hTerm (e : ℕ) (x : Ω) : L x^e=∑ i,(E i).indicator (fun y=>g i y^e) x := by
    rw [Finset.sum_eq_single (X x)]
    · simp [L,g,E,digitEvent,realizedDigitLog,q,k]
    · intro i _ hi
      exact indicator_of_notMem (fun h=>hi h.symm) _
    · simp
  have hOne : L=∑ i,(E i).indicator (g i) := by
    ext x
    simpa only [pow_one,Finset.sum_apply] using hTerm 1 x
  have hTwo : (fun x=>L x^2)=∑ i,(E i).indicator (fun y=>g i y^2) := by
    ext x
    simpa only [Finset.sum_apply] using hTerm 2 x
  have hs₂ (i : V) : Integrable ((E i).indicator (fun y=>g i y^2)) μ := by
    have e : (E i).indicator (fun y=>g i y^2)=fun x=>((E i).indicator (g i) x)^2 := by
      ext x
      by_cases h : x∈E i <;> simp [h]
    rw [e]
    exact (hL i).integrable_sq
  have hs₁ (i : V) : Integrable ((E i).indicator (g i)) μ := (hL i).integrable one_le_two
  refine ⟨?_,?_⟩
  · change MemLp L 2 μ
    rw [hOne]
    exact memLp_finsetSum' Finset.univ (fun i _=>hL i)
  have hce₁ : ∀ᵐ x ∂μ, μ[L|m] x=∑ i,q i x*g i x := by
    rw [hOne]
    have he := condExp_finsetSum (m:=m) (s:=Finset.univ) (fun i _=>hs₁ i)
    filter_upwards [he,ae_all_iff.mpr (fun i=>condExp_weighted_indicator hm (hXm i) (hgm i) (hs₁ i))]
      with x hx he'
    rw [hx,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _=>(he' i).trans (mul_comm _ _))
  have hce₂ : ∀ᵐ x ∂μ, μ[fun w=>L w^2 | m] x=∑ i,q i x*(g i x)^2 := by
    rw [hTwo]
    have he := condExp_finsetSum (m:=m) (s:=Finset.univ) (fun i _=>hs₂ i)
    filter_upwards [he,ae_all_iff.mpr (fun i=>
      condExp_weighted_indicator hm (hXm i) ((hgm i).pow_const 2) (hs₂ i))]
      with x hx he'
    rw [hx,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _=>(he' i).trans (mul_comm _ _))
  have hRow : ∀ᵐ x ∂μ,∑ i,q i x=1 := by
    filter_upwards [digitPosterior_sum (μ:=μ) hm hX] with x h
    simpa only [q,Finset.sum_apply,Pi.one_apply] using h
  have h := hqi.and hRow |>.mono (fun x hx=>uniform_log_row_bounds (fun i=>q i x)
    (fun i=>(hx.1 i).1) hx.2)
  constructor
  · filter_upwards [h,hce₁] with x hx hc
    rw [hc]
    exact hx.1
  · filter_upwards [h,hce₂] with x hx hc
    rw [hc]
    exact hx.2

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.realized_digit_log_conditional_moments


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

def realPartial (z : ℕ→Ω→ℝ) (n : ℕ) (x : Ω) : ℝ :=
  ∑ i∈Finset.range n,z i x

theorem realPartial_succ (z : ℕ→Ω→ℝ) (n : ℕ) :
    realPartial z (n+1)=realPartial z n+z n := by ext x; exact Finset.sum_range_succ _ _

theorem realPartial_adapted (F : Filtration ℕ m₀) (z : ℕ→Ω→ℝ)
    (hz : ∀ n,Measurable[F (n+1)] (z n)) :
    StronglyAdapted F (realPartial z) := by
  intro n
  exact (Finset.measurable_sum _ (fun j hj=>(hz j).mono
    (F.mono (Finset.mem_range.mp hj)) le_rfl)).stronglyMeasurable

omit [IsProbabilityMeasure μ] in
theorem realPartial_memLp (z : ℕ→Ω→ℝ) (hz : ∀ n,MemLp (z n) 2 μ) (n : ℕ) :
    MemLp (realPartial z n) 2 μ := by
  induction n with
  | zero =>
    rw [show realPartial z 0=(0:Ω→ℝ) by ext x; simp [realPartial]]
    exact MemLp.zero
  | succ n ih => rw [realPartial_succ]; exact ih.add (hz n)

theorem realPartial_martingale (F : Filtration ℕ m₀) (z : ℕ→Ω→ℝ)
    (hz : ∀ n,Measurable[F (n+1)] (z n)) (hL : ∀ n,MemLp (z n) 2 μ)
    (he : ∀ n,μ[z n | F n]=ᵐ[μ] 0) :
    Martingale (realPartial z) F μ := by
  have hA := realPartial_adapted F z hz
  have hi n := (realPartial_memLp z hL n).integrable one_le_two
  refine martingale_nat hA hi (fun n=>?_)
  rw [realPartial_succ]
  have hc := condExp_add (m:=F n) (hi n) ((hL n).integrable one_le_two)
  rw [condExp_of_stronglyMeasurable (F.le n) (hA n) (hi n)] at hc
  filter_upwards [hc,he n] with x hcx hex
  simpa only [Pi.add_apply,hex,Pi.zero_apply,add_zero] using hcx.symm

theorem realPartial_second_moment (F : Filtration ℕ m₀) (z : ℕ→Ω→ℝ)
    (hz : ∀ n,Measurable[F (n+1)] (z n)) (hL : ∀ n,MemLp (z n) 2 μ)
    (he : ∀ n,μ[z n | F n]=ᵐ[μ] 0) (n : ℕ) :
    (∫ x,realPartial z n x^2 ∂μ)=∑ i∈Finset.range n,∫ x,z i x^2 ∂μ := by
  have hA := realPartial_adapted F z hz
  have hp := realPartial_memLp z hL
  induction n with
  | zero => simp [realPartial]
  | succ n ih =>
    let f := realPartial z n
    let g := z n
    have hfg : Integrable (f*g) μ := (hp n).integrable_mul (hL n)
    have hefg : (∫ x,(f*g) x ∂μ)=0 := by
      rw [←integral_condExp (F.le n)]
      have h := condExp_mul_of_stronglyMeasurable_left (hA n) hfg ((hL n).integrable one_le_two)
      calc
        _ = ∫ x,(f*μ[g | F n]) x ∂μ := integral_congr_ae h
        _ = ∫ x,(0:Ω→ℝ) x ∂μ := integral_congr_ae ((he n).mono (fun x hx=>by
          change μ[g | F n] x=0 at hx
          simp [hx]))
        _ = 0 := integral_zero _ _
    rw [realPartial_succ,Finset.sum_range_succ,←ih]
    have e : (fun x=>(f+g) x^2)=(fun x=>f x^2 + 2*((f*g) x) + g x^2) := by
      ext x
      simp only [Pi.add_apply,Pi.mul_apply]
      ring
    change (∫ x,(f+g) x^2 ∂μ)=(∫ x,f x^2 ∂μ)+(∫ x,g x^2 ∂μ)
    rw [e]
    have hfs : Integrable (fun x=>f x^2) μ := (hp n).integrable_sq
    have hgs : Integrable (fun x=>g x^2) μ := (hL n).integrable_sq
    have hcross : Integrable (fun x=>2*((f*g) x)) μ := hfg.const_mul 2
    calc
      _ = (∫ x,f x^2 + 2 * (f*g) x ∂μ)+(∫ x,g x^2 ∂μ) :=
        integral_add (hfs.add hcross) hgs
      _ = ((∫ x,f x^2 ∂μ)+(∫ x,2*(f*g) x ∂μ))+(∫ x,g x^2 ∂μ) := by
        rw [show (∫ x,f x^2 + 2*(f*g) x ∂μ) =
          (∫ x,f x^2 ∂μ)+(∫ x,2*(f*g) x ∂μ) from integral_add hfs hcross]
      _ = _ := by rw [integral_const_mul,hefg,mul_zero,add_zero]

theorem realPartial_converges_of_uniform_second_moment
    (F : Filtration ℕ m₀) (z : ℕ→Ω→ℝ)
    (hz : ∀ n,Measurable[F (n+1)] (z n)) (hL : ∀ n,MemLp (z n) 2 μ)
    (he : ∀ n,μ[z n | F n]=ᵐ[μ] 0)
    (C : ℝ) (hC : ∀ n,∑ i∈Finset.range n,∫ x,z i x^2 ∂μ≤C) :
    ∀ᵐ x ∂μ,∃ a : ℝ,Tendsto (fun n=>realPartial z n x) atTop (𝓝 a) := by
  refine (realPartial_martingale F z hz hL he).submartingale.exists_ae_tendsto_of_bdd
    (R:=(1+C).toNNReal) (fun n=>?_)
  have hL' := realPartial_memLp z hL n
  have hi := hL'.integrable one_le_two
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable]
  rw [show (fun x=>‖realPartial z n x‖ₑ)=fun x=>ENNReal.ofReal |realPartial z n x| by
    ext x; rw [←ofReal_norm,Real.norm_eq_abs]]
  rw [←ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all μ (fun _=>abs_nonneg _))]
  change ENNReal.ofReal _≤ENNReal.ofReal (1+C)
  apply ENNReal.ofReal_le_ofReal
  have h1 : (∫ x,|realPartial z n x| ∂μ)≤∫ x,1+realPartial z n x^2 ∂μ := by
    apply integral_mono hi.abs ((integrable_const 1).add hL'.integrable_sq)
    intro x
    change |realPartial z n x|≤1+realPartial z n x^2
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (realPartial z n x-1/2),
      sq_nonneg (realPartial z n x+1/2)]
  rw [integral_add (integrable_const 1) hL'.integrable_sq,integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,realPartial_second_moment F z hz hL he n] at h1
  exact h1.trans (add_le_add_right (hC n) 1)

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.realPartial_converges_of_uniform_second_moment

open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

def inclusiveGate (s : ℕ→Ω→ℝ) (k n : ℕ) : Set Ω :=
  {x | realPartial s (n+1) x≤(k:ℝ)}

/- The gate includes the variance of the current step, which is already
predictable. This removes any need for a uniform upper bound per step. -/
theorem inclusive_variance_gate_bounded (s : ℕ→Ω→ℝ) (k n : ℕ) (x : Ω)
    (hs : ∀ i,0≤s i x) :
    (∑ i∈Finset.range n,(inclusiveGate s k i).indicator (s i) x)≤(k:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases hG : x∈inclusiveGate s k n
    · rw [indicator_of_mem hG]
      have hG' : (∑ i∈Finset.range n,s i x)+s n x≤(k:ℝ) := by
        simpa only [inclusiveGate,mem_ofPred_eq,realPartial,Finset.sum_range_succ] using hG
      exact (add_le_add (Finset.sum_le_sum (fun i _=>
        indicator_le_self' (fun _ _=>hs i) x)) (le_refl (s n x))).trans hG'
    · rw [indicator_of_notMem hG,add_zero]
      exact ih

/-- Only the pathwise predictable variance on a path is required to be
finite. No global moment of its total, or uniform increment bound, is
required. -/
theorem finite_slice_converges_on_finite_predictable_variance
    (F : Filtration ℕ m₀) (d s : ℕ→Ω→ℝ)
    (hd : ∀ n,Measurable[F (n+1)] (d n)) (hL : ∀ n,MemLp (d n) 2 μ)
    (hzero : ∀ n,μ[d n | F n]=ᵐ[μ] 0)
    (hs : ∀ n,Measurable[F n] (s n)) (hn : ∀ n x,0≤s n x)
    (hvar : ∀ n,μ[fun x=>d n x^2 | F n]=ᵐ[μ] s n) :
    ∀ᵐ x ∂μ,(∑' n,ENNReal.ofReal (s n x))<∞→
      ∃ a : ℝ,Tendsto (fun n=>realPartial d n x) atTop (𝓝 a) := by
  let G := inclusiveGate s
  let z := fun k n=>(G k n).indicator (d n)
  have hG (k n : ℕ) : MeasurableSet[F n] (G k n) :=
    measurableSet_le (Finset.measurable_sum _ (fun i hi=>(hs i).mono
      (F.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) le_rfl)) measurable_const
  have hG₀ (k n : ℕ) : MeasurableSet (G k n) := F.le n _ (hG k n)
  have hz (k n : ℕ) : Measurable[F (n+1)] (z k n) :=
    (hd n).indicator (F.mono (Nat.le_succ n) _ (hG k n))
  have hzL (k n : ℕ) : MemLp (z k n) 2 μ := (hL n).indicator (hG₀ k n).nullMeasurableSet
  have hz0 (k n : ℕ) : μ[z k n | F n]=ᵐ[μ] 0 := by
    have e := condExp_indicator ((hL n).integrable one_le_two) (hG k n)
    exact e.trans ((hzero n).mono (fun x hx=>by
      by_cases h : x∈G k n
      · exact (indicator_of_mem h _).trans hx
      · rw [indicator_of_notMem h]; rfl))
  have hsz (k n : ℕ) : (∫ x,z k n x^2 ∂μ)=∫ x,(G k n).indicator (s n) x ∂μ := by
    have e : (fun x=>z k n x^2)=(G k n).indicator (fun x=>d n x^2) := by
      ext x
      by_cases h : x∈G k n <;> simp [z,h]
    rw [e,integral_indicator (hG₀ k n),integral_indicator (hG₀ k n),
      ←setIntegral_condExp (F.le n) (hL n).integrable_sq (hG k n)]
    exact integral_congr_ae ((hvar n).filter_mono (ae_mono Measure.restrict_le_self))
  have hUpper (k N : ℕ) : ∑ i∈Finset.range N,∫ x,z k i x^2 ∂μ≤(k:ℝ) := by
    simp_rw [hsz]
    have hi (i : ℕ) : Integrable ((G k i).indicator (s i)) μ :=
      (integrable_condExp.congr (hvar i)).indicator (hG₀ k i)
    rw [←integral_finsetSum _ (fun i _=>hi i)]
    have hb : (∫ x,∑ i∈Finset.range N,(G k i).indicator (s i) x ∂μ)≤∫ _x : Ω,(k:ℝ) ∂μ :=
      integral_mono (integrable_finsetSum _ (fun i _=>hi i)) (integrable_const _)
        (fun x=>inclusive_variance_gate_bounded s k N x (fun i=>hn i x))
    simpa [integral_const,measureReal_def] using hb
  have hA (k : ℕ) : ∀ᵐ x ∂μ,∃ a : ℝ,Tendsto (fun n=>realPartial (z k) n x) atTop (𝓝 a) :=
    realPartial_converges_of_uniform_second_moment F (z k) (hz k) (hzL k) (hz0 k) k (hUpper k)
  filter_upwards [ae_all_iff.mpr hA] with x hx
  intro hfin
  obtain ⟨k,hk⟩:=exists_nat_gt (∑' n,ENNReal.ofReal (s n x)).toReal
  have hK : (∑' n,ENNReal.ofReal (s n x))≤ENNReal.ofReal (k:ℝ) := by
    rw [←ENNReal.ofReal_toReal hfin.ne]
    exact ENNReal.ofReal_le_ofReal hk.le
  have e (n : ℕ) : z k n x=d n x := by
    apply indicator_of_mem
    change realPartial s (n+1) x≤(k:ℝ)
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [realPartial,ENNReal.ofReal_sum_of_nonneg (fun i _=>hn i x)]
    exact (ENNReal.sum_le_tsum _).trans hK
  obtain ⟨a,ha⟩:=hx k
  refine ⟨a,?_⟩
  simpa only [realPartial,e] using ha

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_slice_converges_on_finite_predictable_variance

open Set Filter Topology MeasureTheory MeasurableSpace
open scoped ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

def centeredMoment (μ : Measure Ω) (F : Filtration ℕ m₀) (L : ℕ→Ω→ℝ) (n : ℕ) : Ω→ℝ :=
  L n-μ[L n | F n]

theorem centeredMoment_condExp_sq (F : Filtration ℕ m₀) (L : ℕ→Ω→ℝ) (n : ℕ)
    (hL : MemLp (L n) 2 μ) :
    μ[fun x=>centeredMoment μ F L n x^2 | F n] =ᵐ[μ]
    fun x=>μ[fun y=>L n y^2 | F n] x-(μ[L n | F n] x)^2 := by
  let a := L n
  let b := μ[L n | F n]
  have hB : MemLp b 2 μ := hL.condExp one_le_two
  have hb : StronglyMeasurable[F n] b := stronglyMeasurable_condExp
  have hab : Integrable (b*a) μ := hB.integrable_mul hL
  have ha2 : Integrable (fun x=>a x^2) μ := hL.integrable_sq
  have hb2 : Integrable (fun x=>b x^2) μ := hB.integrable_sq
  have hc : Integrable (fun x=>2*(b*a) x) μ := hab.const_mul 2
  have e : (fun x=>centeredMoment μ F L n x^2) =
      ((fun x=>a x^2)-(fun x=>2*(b*a) x))+(fun x=>b x^2) := by
    ext x
    simp only [centeredMoment,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    change (a x-b x)^2=a x^2-2*(b x*a x)+b x^2
    ring
  rw [e]
  have hb2m : StronglyMeasurable[F n] (fun x=>b x^2) := hb.pow _
  have H₀ := condExp_add (m:=F n) (ha2.sub hc) hb2
  have H₁ := condExp_sub (m:=F n) ha2 hc
  have H₂ := condExp_mul_of_stronglyMeasurable_left (m:=F n)
    (stronglyMeasurable_const : StronglyMeasurable[F n] (fun _ : Ω=>(2:ℝ)))
    hc hab
  have H₃ := condExp_mul_of_stronglyMeasurable_left hb hab (hL.integrable one_le_two)
  rw [condExp_of_stronglyMeasurable (F.le n) hb2m hb2] at H₀
  filter_upwards [H₀,H₁,H₂,H₃] with x h₀ h₁ h₂ h₃
  change μ[((fun x=>a x^2)-(fun x=>2*(b*a) x))+(fun x=>b x^2) | F n] x=
    μ[fun y=>a y^2 | F n] x-(b x)^2
  change μ[((fun x=>a x^2)-(fun x=>2*(b*a) x))+(fun x=>b x^2) | F n] x =
    μ[(fun x=>a x^2)-(fun x=>2*(b*a) x) | F n] x + b x^2 at h₀
  change μ[(fun x=>a x^2)-(fun x=>2*(b*a) x) | F n] x =
    μ[fun x=>a x^2 | F n] x-μ[fun x=>2*(b*a) x | F n] x at h₁
  change μ[fun y=>2*(b*a) y | F n] x=2*(μ[b*a|F n] x) at h₂
  change μ[b*a|F n] x=b x*b x at h₃
  rw [h₀,h₁,h₂,h₃]
  ring

theorem finite_slice_log_series_of_conditional_moments
    (F : Filtration ℕ m₀) (L : ℕ→Ω→ℝ)
    (hL : ∀ n,Measurable[F (n+1)] (L n)) (hI : ∀ n,MemLp (L n) 2 μ) :
    ∀ᵐ x ∂μ,
      (∑' n,ENNReal.ofReal |μ[L n | F n] x|)<∞ →
      (∑' n,ENNReal.ofReal (μ[fun w=>L n w^2 | F n] x))<∞ →
      ∃ a : ℝ,Tendsto (fun n=>realPartial L n x) atTop (𝓝 a) := by
  let b := fun n=>μ[L n | F n]
  let d := centeredMoment μ F L
  let s := fun n x=>max 0 (μ[fun y=>d n y^2 | F n] x)
  have hB (n : ℕ) : StronglyMeasurable[F n] (b n) := stronglyMeasurable_condExp
  have hBI (n : ℕ) : MemLp (b n) 2 μ := (hI n).condExp one_le_two
  have hd (n : ℕ) : Measurable[F (n+1)] (d n) :=
    (hL n).sub ((hB n).measurable.mono (F.mono (Nat.le_succ n)) le_rfl)
  have hdI (n : ℕ) : MemLp (d n) 2 μ := (hI n).sub (hBI n)
  have h0 (n : ℕ) : μ[d n | F n]=ᵐ[μ] 0 := by
    have e := condExp_sub (m:=F n) ((hI n).integrable one_le_two) ((hBI n).integrable one_le_two)
    rw [condExp_of_stronglyMeasurable (F.le n) (hB n) ((hBI n).integrable one_le_two)] at e
    simpa [d,centeredMoment,b] using e
  have hs (n : ℕ) : Measurable[F n] (s n) :=
    measurable_const.max stronglyMeasurable_condExp.measurable
  have hs' (n : ℕ) : μ[fun y=>d n y^2 | F n]=ᵐ[μ] s n := by
    filter_upwards [condExp_nonneg (m:=F n) (ae_of_all μ (fun x=>sq_nonneg (d n x)))] with x hx
    exact (max_eq_right hx).symm
  have hsv (n : ℕ) : s n≤ᵐ[μ] μ[fun y=>L n y^2 | F n] := by
    filter_upwards [hs' n,centeredMoment_condExp_sq F L n (hI n)] with x hn h
    rw [←hn,h]
    exact sub_le_self _ (sq_nonneg _)
  filter_upwards [finite_slice_converges_on_finite_predictable_variance
    F d s hd hdI h0 hs (fun _ _=>le_max_left _ _) hs',ae_all_iff.mpr hsv] with x hx hv
  intro hmean hsecond
  have hfin : (∑' n,ENNReal.ofReal (s n x))<∞ :=
    (ENNReal.tsum_le_tsum (fun n=>ENNReal.ofReal_le_ofReal (hv n))).trans_lt hsecond
  obtain ⟨a,ha⟩ := hx hfin
  have hm : Summable (fun n=>|b n x|) := by
    apply summable_of_sum_range_le (c:=(∑' n,ENNReal.ofReal |b n x|).toReal)
      (fun _=>abs_nonneg _)
    intro N
    have h : (∑ i∈Finset.range N,ENNReal.ofReal |b i x|)≤∑' n,ENNReal.ofReal |b n x| :=
      ENNReal.sum_le_tsum _
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>abs_nonneg (b i x))] at h
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _=>abs_nonneg _))] using
      ENNReal.toReal_mono hmean.ne h
  have H : Summable (fun n=>b n x) := summable_norm_iff.mp
    (by simpa only [Real.norm_eq_abs] using hm)
  refine ⟨a+∑' n,b n x,?_⟩
  have e (n : ℕ) : realPartial L n x=realPartial d n x+∑ i∈Finset.range n,b i x := by
    simp only [realPartial,d,centeredMoment,Pi.sub_apply,Finset.sum_sub_distrib,b]
    ring
  simpa only [←e] using ha.add H.hasSum.tendsto_sum_nat

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_slice_log_series_of_conditional_moments


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

theorem finite_path_sum_of_eventual_eq {a b : ℕ→ℝ} {N : ℕ}
    (h : ∀ n≥N,a n=b n) (hB : (∑' n,ENNReal.ofReal (b n))<∞) :
    (∑' n,ENNReal.ofReal (a n))<∞ := by
  let c (n : ℕ) := if n<N then ENNReal.ofReal (a n) else 0
  have hc : (∑' n,c n)<∞ := by
    rw [tsum_eq_sum (s:=Finset.range N) (fun n hn=>ite_eq_right (fun h=>hn (Finset.mem_range.mpr h)))]
    exact ENNReal.sum_lt_top.mpr (fun i hi=>(show c i<∞ by simp [c,Finset.mem_range.mp hi]))
  have hLe (n : ℕ) : ENNReal.ofReal (a n)≤c n+ENNReal.ofReal (b n) := by
    by_cases hn : n<N
    · simp only [c,ite_eq_left hn]
      exact le_self_add
    · rw [h n (le_of_not_gt hn)]
      change ENNReal.ofReal (b n)≤(if n<N then ENNReal.ofReal (a n) else 0)+ENNReal.ofReal (b n)
      simp [hn]
  exact (ENNReal.tsum_le_tsum hLe).trans_lt (by
    rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hc,hB⟩)

variable {Ω V : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype V] [Nontrivial V] [AddGroup V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The literal realized log likelihood has convergent partial sums on
paths of eventual free single digits, from the same physical square
budget. The event may be identified by the observed label using the two
actual staggered histories. -/
theorem finite_slice_free_digit_log_likelihood
    (F : Filtration ℕ m₀) (X : ℕ→Ω→V) (t : ℕ→Ω→ℝ)
    (hX : ∀ n,Measurable[F (n+1)] (X n))
    (ht : ∀ n,Measurable[F n] (t n)) (hb : ∀ n,∀ᵐ x ∂μ,t n x∈Icc 0 1)
    (hOff : ObservedShiftBudget μ F X t) :
    ∀ᵐ x ∂μ,(∀ᶠ n in atTop,¬t n x<revealThreshold V)→
      ∃ a : ℝ,Tendsto (fun n=>realPartial (fun j=>realizedDigitLog μ (F j) (X j)) n x)
        atTop (𝓝 a) := by
  let L (n : ℕ) := realizedDigitLog μ (F n) (X n)
  let C (n : ℕ) (x : Ω) := uniformSquare (fun i=>digitPosterior μ (F n) (X n) i x)
  let k := (Fintype.card V:ℝ)
  have hL (n : ℕ) : Measurable[F (n+1)] (L n) := by
    have e : L n = fun x=>Real.log (k*(∑ i,(digitEvent (X n) i).indicator
        (digitPosterior μ (F n) (X n) i) x)) := by
      funext x
      rw [Finset.sum_eq_single (X n x)]
      · simp [L,realizedDigitLog,k,digitEvent]
      · intro i _ hi
        exact indicator_of_notMem (fun h=>hi h.symm) _
      · simp
    rw [e]
    exact (measurable_const.mul (Finset.measurable_sum _ (fun i _=>
      (stronglyMeasurable_condExp.measurable.mono (F.mono (Nat.le_succ n)) le_rfl).indicator
        ((hX n) (measurableSet_singleton i))))).log
  have hM (n : ℕ) := realized_digit_log_conditional_moments (μ:=μ) (F.le n)
    ((hX n).mono (F.le _) le_rfl)
  obtain ⟨_,_,_,H⟩ := finite_slice_revealed_and_free F X t hX ht hb hOff
  filter_upwards [finite_slice_log_series_of_conditional_moments F L hL (fun n=>(hM n).1),
    ae_all_iff.mpr (fun n=>(hM n).2.1),ae_all_iff.mpr (fun n=>(hM n).2.2),H] with x hConv hm hs hx
  intro he
  obtain ⟨N,hN⟩:=eventually_atTop.1 he
  have hC : (∑' n,ENNReal.ofReal (C n x))<∞ := by
    apply finite_path_sum_of_eventual_eq (N:=N) (b:=fun n=>
      if t n x<revealThreshold V then 0 else C n x)
    · intro n hn
      exact (ite_eq_right (hN n hn)).symm
    · exact hx.2.2
  apply hConv
  · have hU := tsum_ofReal_le_scaled (a:=fun n=>|μ[L n|F n] x|)
      (b:=fun n=>C n x) (C:=k) cardPos_real.le
      (fun n=>by rw [abs_of_nonneg (hm n).1];exact (hm n).2)
    exact hU.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC)
  · have hU := tsum_ofReal_le_scaled (a:=fun n=>μ[fun y=>L n y^2|F n] x)
      (b:=fun n=>C n x) (C:=4*k) (mul_nonneg (by norm_num) cardPos_real.le) (fun n=>hs n)
    exact hU.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC)

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_slice_free_digit_log_likelihood


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.PredictionChange (eventMark condExp_eventMark_bounds)

variable {Ω V : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

theorem actual_realized_digit_probability_pos
    (F : Filtration ℕ m₀) {X : Ω→V} (hX : Measurable X) (n : ℕ) :
    ∀ᵐ x ∂μ,0<digitPosterior μ (F n) X (X x) x := by
  let q := digitPosterior μ (F n) X
  let E := digitEvent X
  let Z (i : V) := {x | q i x=0}
  have hE (i : V) : MeasurableSet (E i) := hX (measurableSet_singleton i)
  have hZ (i : V) : MeasurableSet[F n] (Z i) :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton 0)
  have hQ (i : V) : μ (Z i∩ E i)=0 := by
    have hr : Measurable[F n] (eventMark (Z i)) := measurable_const.indicator (hZ i)
    have hr0 (x : Ω) : 0≤eventMark (Z i) x := by
      by_cases h : x∈Z i <;> simp [eventMark,h]
    have h := setLIntegral_real_predictable_weight (μ:=μ) (F.le n) (hE i) hr hr0
    have e : (fun x=>ENNReal.ofReal (eventMark (Z i) x))=(Z i).indicator 1 := by
      ext x
      by_cases hZ : x∈Z i <;> simp [eventMark,hZ]
    have e₂ : (fun x=>ENNReal.ofReal (q i x*eventMark (Z i) x))=0 := by
      ext x
      by_cases hZ : x∈Z i
      · have hq : q i x=0 := hZ
        simp [hq]
      · simp [eventMark,hZ]
    change (∫⁻ x in E i,ENNReal.ofReal (eventMark (Z i) x) ∂μ)=
      ∫⁻ x,ENNReal.ofReal (q i x*eventMark (Z i) x) ∂μ at h
    rw [e,e₂,lintegral_indicator_one (F.le n _ (hZ i)),
      Measure.restrict_apply (F.le n _ (hZ i))] at h
    exact h.trans lintegral_zero_fun
  have hA : ∀ᵐ x ∂μ,∀ i,x∉Z i∩ E i := ae_all_iff.mpr
    (fun i=>measure_eq_zero_iff_ae_notMem.mp (hQ i))
  have hB : ∀ᵐ x ∂μ,∀ i,q i x∈Icc 0 1 := ae_all_iff.mpr (fun i=>
    condExp_eventMark_bounds (μ:=μ) (F.le n) (hE i))
  filter_upwards [hA,hB] with x ha hb
  exact lt_of_le_of_ne (hb (X x)).1 (fun h=>ha (X x) ⟨h.symm,rfl⟩)

variable [Nontrivial V] [AddGroup V]

theorem finite_slice_free_digit_products_limit
    (F : Filtration ℕ m₀) (X : ℕ→Ω→V) (t : ℕ→Ω→ℝ)
    (hX : ∀ n,Measurable[F (n+1)] (X n))
    (ht : ∀ n,Measurable[F n] (t n)) (hb : ∀ n,∀ᵐ x ∂μ,t n x∈Icc 0 1)
    (hOff : ObservedShiftBudget μ F X t) :
    ∀ᵐ x ∂μ,(∀ᶠ n in atTop,¬t n x<revealThreshold V)→
      ∃ a : ℝ,0<a ∧ Tendsto
        (fun n=>∏ i∈Finset.range n,(Fintype.card V:ℝ)*digitPosterior μ (F i) (X i) (X i x) x)
        atTop (𝓝 a) := by
  have hp (n : ℕ) := actual_realized_digit_probability_pos (μ:=μ) F
    ((hX n).mono (F.le _) le_rfl) n
  filter_upwards [ae_all_iff.mpr hp,finite_slice_free_digit_log_likelihood F X t hX ht hb hOff]
    with x hp' h
  intro hTail
  obtain ⟨a,ha⟩:=h hTail
  refine ⟨Real.exp a,Real.exp_pos _,?_⟩
  have e (n : ℕ) :
      Real.exp (realPartial (fun j=>realizedDigitLog μ (F j) (X j)) n x)=
        ∏ i∈Finset.range n,(Fintype.card V:ℝ)*digitPosterior μ (F i) (X i) (X i x) x := by
    rw [realPartial,Real.exp_sum]
    exact Finset.prod_congr rfl (fun i _=>Real.exp_log (mul_pos cardPos_real (hp' i)))
  have hh : Tendsto (fun n=>Real.exp (realPartial (fun j=>realizedDigitLog μ (F j) (X j)) n x))
      atTop (𝓝 (Real.exp a)) := Real.continuous_exp.continuousAt.tendsto.comp ha
  simpa only [e] using hh

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.actual_realized_digit_probability_pos
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_slice_free_digit_products_limit


open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
   [MeasurableSingletonClass Y]

def observationAtoms (ν : Measure Y) : Set Y := {y | 0<ν {y}}

theorem observationAtoms_countable (ν : Measure Y) [SFinite ν] :
    (observationAtoms ν).Countable :=
  Measure.countable_meas_pos_of_disjoint_iUnion (fun y=>measurableSet_singleton y)
    (fun _ _ h=>disjoint_singleton.mpr h)

theorem measurableSet_observationAtoms (ν : Measure Y) [SFinite ν] :
    MeasurableSet (observationAtoms ν) :=
  (observationAtoms_countable ν).measurableSet

theorem product_nonatomic_labels_null (ν : Measure Y) (ρ : Measure Z) [SFinite ν] [SFinite ρ]
    {G : Set (Y×Z)} (hG : MeasurableSet G)
    (hSections : ∀ z,((fun y=>(y,z))⁻¹' G).Countable) :
    ν.prod ρ (G∩Prod.fst⁻¹'(observationAtoms ν)ᶜ)=0 := by
  rw [Measure.prod_apply_symm (hG.inter
    (measurable_fst (measurableSet_observationAtoms ν).compl))]
  have h0 (z : Z) : ν ((fun y=>(y,z))⁻¹'(G∩Prod.fst⁻¹'(observationAtoms ν)ᶜ))=0 := by
    let A := (fun y=>(y,z))⁻¹'(G∩Prod.fst⁻¹'(observationAtoms ν)ᶜ)
    have hA : A.Countable := (hSections z).mono (fun _ h=>h.1)
    let : Countable A := hA.to_subtype
    have hZ (y : A) : ν ({y.1}:Set Y)=0 := by
      exact nonpos_iff_eq_zero.mp (not_lt.mp y.2.2)
    have e : A=⋃ y : A,({y.1}:Set Y) := by ext y; simp
    change ν A=0
    rw [e]
    exact measure_iUnion_null hZ
  simp_rw [h0,lintegral_zero]

def FullObservationGraph {I : Type*} (f : I→Z→Y) : Set (Y×Z) :=
  {p | ∃ i,p.1=f i p.2}

omit [MeasurableSingletonClass Y] in
theorem measurableSet_fullObservationGraph {I : Type*}
    [Countable I] [MeasurableEq Y] {f : I→Z→Y} (hf : ∀ i,Measurable (f i)) :
    MeasurableSet (FullObservationGraph f) := by
  have e : FullObservationGraph f=⋃ i,{p : Y×Z | p.1=f i p.2} := by ext p; simp [FullObservationGraph]
  rw [e]
  exact MeasurableSet.iUnion (fun i=>measurableSet_eq_fun measurable_fst ((hf i).comp measurable_snd))

omit [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSingletonClass Y] in
theorem fullObservationGraph_sections {I : Type*} [Countable I] (f : I→Z→Y) (z : Z) :
    ((fun y=>(y,z))⁻¹' FullObservationGraph f).Countable := by
  exact (countable_range (fun i=>f i z)).mono (fun y hy=>by
    obtain ⟨i,h⟩:=hy
    exact ⟨i,h.symm⟩)

theorem product_ac_forces_label_atoms {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    [MeasurableEq Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ρ : Measure Z) [SFinite ρ] (H : Ω→Y) (D : Ω→Z)
    (hH : Measurable H) (hD : Measurable D)
    (f : I→Z→Y) (hf : ∀ i,Measurable (f i))
    (hSupport : ∀ᵐ x ∂μ,∃ i,H x=f i (D x))
    (Free : Set (Y×Z)) (hFree : MeasurableSet Free)
    (hAC : ((μ.map (fun x=>(H x,D x))).restrict Free) ≪ (μ.map H).prod ρ) :
    ∀ᵐ x ∂μ,(H x,D x)∈Free → 0<(μ.map H) {H x} := by
  let A := observationAtoms (μ.map H)
  let G := FullObservationGraph f
  let Bad := G∩Prod.fst⁻¹'Aᶜ
  let C := fun x=>(H x,D x)
  have hC : Measurable C := hH.prodMk hD
  let : IsFiniteMeasure (μ.map H) := Measure.isFiniteMeasure_map μ H
  have hBad : MeasurableSet Bad :=
    (measurableSet_fullObservationGraph hf).inter
      (measurable_fst ((measurableSet_observationAtoms (μ.map H)).compl))
  have h0 : ((μ.map H).prod ρ) Bad=0 :=
    product_nonatomic_labels_null _ _ (measurableSet_fullObservationGraph hf)
      (fullObservationGraph_sections f)
  have hz := hAC h0
  change (μ.map C).restrict Free Bad=0 at hz
  rw [Measure.restrict_apply hBad,Measure.map_apply hC (hBad.inter hFree)] at hz
  filter_upwards [hSupport,measure_eq_zero_iff_ae_notMem.mp hz] with x hx hn hf'
  by_contra h
  exact hn ⟨⟨hx,h⟩,hf'⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.product_ac_forces_label_atoms


open Set Filter MeasureTheory MeasurableSpace
open scoped Classical ENNReal symmDiff
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

theorem measure_le_of_generating_set_algebra {T : Type*} [m : MeasurableSpace T]
    (a b : Measure T) [IsFiniteMeasure a] [IsFiniteMeasure b]
    {A : Set (Set T)} (hA : IsSetAlgebra A) (hm : m=generateFrom A)
    (h : ∀ U∈A,a U≤b U) : a≤b := by
  let c := a+b
  let : IsFiniteMeasure c := by dsimp [c]; infer_instance
  have hd := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite c hA hm
  apply Measure.le_iff.mpr
  intro U hU
  apply ENNReal.le_of_forall_pos_le_add
  intro eps heps _
  obtain ⟨W,hW,herr⟩ := hd.approx U hU (measure_ne_top _ _) (eps/2)
    (half_pos (show 0<(eps:ℝ) from heps))
  have h1 : a U≤a W+a (U∆W) := (measure_mono (show U⊆W∪(U∆W) from by
    intro x hx
    by_cases hw : x∈W
    · exact Or.inl hw
    · exact Or.inr (Or.inl ⟨hx,hw⟩))).trans (measure_union_le _ _)
  have h2 : b W≤b U+b (U∆W) := (measure_mono (show W⊆U∪(U∆W) from by
    intro x hx
    by_cases hu : x∈U
    · exact Or.inl hu
    · exact Or.inr (Or.inr ⟨hx,hu⟩))).trans (measure_union_le _ _)
  have h3 : a (U∆W)+b (U∆W)≤(eps:ℝ≥0∞) := by
    have h' : c (U∆W)<ENNReal.ofReal (eps:ℝ) := herr.trans_le
      (ENNReal.ofReal_le_ofReal (half_le_self (show 0≤(eps:ℝ) from eps.coe_nonneg)))
    simpa only [c,Measure.add_apply,ENNReal.ofReal_coe_nnreal] using h'.le
  calc
    a U≤a W+a (U∆W) := h1
    _≤(b U+b (U∆W))+a (U∆W) := add_le_add ( (h W hW).trans h2) le_rfl
    _=b U+(a (U∆W)+b (U∆W)) := by ac_rfl
    _≤b U+(eps:ℝ≥0∞) := add_le_add le_rfl h3

variable {Y V : Type*} [MeasurableSpace Y] [MeasurableSpace V]

def observationPanel (n : ℕ) (p : Y×(ℕ→V)) : Y×(Fin n→V) :=
  (p.1,fun i=>p.2 i.1)

theorem observationPanel_measurable (n : ℕ) :
    Measurable (observationPanel (Y:=Y) (V:=V) n) :=
  measurable_fst.prodMk (Measurable.of_eval (fun i=>(measurable_pi_apply i.1).comp measurable_snd))

@[instance_reducible] def observationPanelSpace (n : ℕ) : MeasurableSpace (Y×(ℕ→V)) :=
  (inferInstance : MeasurableSpace (Y×(Fin n→V))).comap (observationPanel n)

theorem observationPanelSpace_mono :
    Monotone (observationPanelSpace (Y:=Y) (V:=V)) := by
  intro a b hab
  let R : (Y×(Fin b→V))→Y×(Fin a→V) := fun p=>(p.1,fun i=>p.2 (Fin.castLE hab i))
  have hR : Measurable R := measurable_fst.prodMk (Measurable.of_eval (fun _=>
    (measurable_pi_apply _).comp measurable_snd))
  exact (hR.comp (Measurable.of_comap_le (f:=observationPanel b) le_rfl)).comap_le

def observationPanelAlgebra : Set (Set (Y×(ℕ→V))) :=
  {A | ∃ n,MeasurableSet[observationPanelSpace n] A}

theorem observationPanelAlgebra_isSetAlgebra :
    IsSetAlgebra (observationPanelAlgebra (Y:=Y) (V:=V)) where
  empty_mem := ⟨0,@MeasurableSet.empty _ (observationPanelSpace 0)⟩
  compl_mem := by
    intro U hU
    obtain ⟨n,hn⟩:=hU
    exact ⟨n,hn.compl⟩
  union_mem := by
    intro U W hU hW
    obtain ⟨n,hn⟩:=hU
    obtain ⟨k,hk⟩:=hW
    exact ⟨max n k,(observationPanelSpace_mono (le_max_left n k) _ hn).union
      (observationPanelSpace_mono (le_max_right n k) _ hk)⟩

theorem observationPanelAlgebra_generates :
    (inferInstance : MeasurableSpace (Y×(ℕ→V)))=generateFrom (observationPanelAlgebra) := by
  let ambient : MeasurableSpace (Y×(ℕ→V)) := inferInstance
  let m := generateFrom (observationPanelAlgebra (Y:=Y) (V:=V))
  apply le_antisymm
  · have h₁ : Measurable[m] (Prod.fst : (Y×(ℕ→V))→Y) := by
      intro s hs
      exact measurableSet_generateFrom (show _∈observationPanelAlgebra from
        ⟨0,(measurable_fst.comp (Measurable.of_comap_le (f:=observationPanel 0) le_rfl)) hs⟩)
    have h₂ : Measurable[m] (Prod.snd : (Y×(ℕ→V))→(ℕ→V)) := by
      apply Measurable.of_eval
      intro i s hs
      exact measurableSet_generateFrom (show _∈observationPanelAlgebra from
        ⟨i+1,(((measurable_pi_apply (Fin.last i)).comp measurable_snd).comp
          (Measurable.of_comap_le (f:=observationPanel (i+1)) le_rfl)) hs⟩)
    have hid : @Measurable _ _ m ambient (id : Y×(ℕ→V)→Y×(ℕ→V)) :=
      h₁.prodMk h₂
    exact fun _ hs=>hid hs
  · apply generateFrom_le
    rintro A ⟨n,hn⟩
    exact (observationPanel_measurable n).comap_le _ hn

def panelRatioCut (R : (n : ℕ)→(Y×(Fin n→V))→ℝ≥0∞) (l : ℝ≥0∞) : Set (Y×(ℕ→V)) :=
  ⋂ n : ℕ,{p | R n (observationPanel n p)≤l}

theorem measurableSet_panelRatioCut (R : (n : ℕ)→(Y×(Fin n→V))→ℝ≥0∞)
    (hR : ∀ n,Measurable (R n)) (l : ℝ≥0∞) :
    MeasurableSet (panelRatioCut R l) :=
  MeasurableSet.iInter (fun n=>measurableSet_le ((hR n).comp (observationPanel_measurable n))
    measurable_const)

/-- Extend the EXACT finite-panel likelihood ratio bound to the
original infinite joint measure, not to a limit of surrogate laws. -/
theorem observed_ratio_cut_domination (a b : Measure (Y×(ℕ→V)))
    [IsFiniteMeasure a] [IsFiniteMeasure b]
    (R : (n : ℕ)→(Y×(Fin n→V))→ℝ≥0∞)
    (hR : ∀ n,Measurable (R n))
    (hPanel : ∀ n,a.map (observationPanel n)=
      (b.map (observationPanel n)).withDensity (R n))
    (l : ℝ≥0∞) (hl : l≠∞) : a.restrict (panelRatioCut R l) ≤ l • b := by
  let : IsFiniteMeasure (l • b) := b.smul_finite hl
  apply measure_le_of_generating_set_algebra _ _ observationPanelAlgebra_isSetAlgebra
    observationPanelAlgebra_generates
  rintro U ⟨n,hn⟩
  obtain ⟨W,hW,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hn
  let B := {w | R n w≤l}
  have hB : MeasurableSet B := measurableSet_le (hR n) measurable_const
  have hg := observationPanel_measurable (Y:=Y) (V:=V) n
  have hSub : panelRatioCut R l⊆(observationPanel n)⁻¹' B := by
    intro p hp
    exact mem_iInter.mp hp n
  rw [Measure.restrict_apply (hg hW),Measure.smul_apply,smul_eq_mul]
  calc
    _≤a ((observationPanel n)⁻¹'(W∩B)) :=
      measure_mono (fun _ hp=>⟨hp.1,hSub hp.2⟩)
    _=(a.map (observationPanel n)) (W∩B) := (Measure.map_apply hg (hW.inter hB)).symm
    _=∫⁻ w in W∩B,R n w ∂(b.map (observationPanel n)) := by
      rw [hPanel,withDensity_apply _ (hW.inter hB)]
    _≤∫⁻ _w in W∩B,l ∂(b.map (observationPanel n)) :=
      lintegral_mono_ae ((ae_restrict_mem (hW.inter hB)).mono (fun _ hp=>hp.2))
    _≤l*b (observationPanel n ⁻¹' W) := by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,
        Measure.map_apply hg (hW.inter hB)]
      gcongr
      exact preimage_mono inter_subset_left

theorem observed_ratio_bounded_restrict_ac (a b : Measure (Y×(ℕ→V)))
    [IsFiniteMeasure a] [IsFiniteMeasure b]
    (R : (n : ℕ)→(Y×(Fin n→V))→ℝ≥0∞)
    (hR : ∀ n,Measurable (R n))
    (hPanel : ∀ n,a.map (observationPanel n)=
      (b.map (observationPanel n)).withDensity (R n))
    (Free : Set (Y×(ℕ→V))) (_hFree : MeasurableSet Free)
    (hCover : ∀ᵐ p ∂a,p∈Free→∃ l : ℕ, p∈panelRatioCut R l) :
    a.restrict Free ≪ b := by
  let C := ⋃ l : ℕ,panelRatioCut R l
  have hGap : a (Free\C)=0 := measure_eq_zero_iff_ae_notMem.mpr (hCover.mono (fun p h hb=>by
    obtain ⟨l,hl⟩:=h hb.1
    exact hb.2 (mem_iUnion.mpr ⟨l,hl⟩)))
  apply Measure.AbsolutelyContinuous.mk
  intro U hU h0
  rw [Measure.restrict_apply hU]
  apply nonpos_iff_eq_zero.mp
  calc
    a (U∩Free) ≤ a ((U∩C)∪(Free\C)) := measure_mono (fun p hp=>by
      by_cases h : p∈C
      · exact Or.inl ⟨hp.1,h⟩
      · exact Or.inr ⟨hp.2,h⟩)
    _≤a (U∩C)+a (Free\C) := measure_union_le _ _
    _=0 := by
      rw [hGap,add_zero]
      change a (U∩⋃ l : ℕ,panelRatioCut R l)=0
      rw [inter_iUnion]
      apply measure_iUnion_null
      intro l
      have h := observed_ratio_cut_domination a b R hR hPanel l (ENNReal.natCast_ne_top l)
      have hl := Measure.le_iff.mp h U hU
      rw [Measure.restrict_apply hU,Measure.smul_apply,h0,smul_zero] at hl
      exact nonpos_iff_eq_zero.mp hl

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.observed_ratio_bounded_restrict_ac


open Set Filter MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.PredictionChange (eventMark)

variable {Ω Y V : Type*} {m₀ : MeasurableSpace Ω}
  [MeasurableSpace Y] [MeasurableSpace V] [MeasurableSingletonClass V]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

def actualDigitCylinder (X : ℕ→Ω→V) (n : ℕ) (u : Fin n→V) : Set Ω :=
  {x | (fun i : Fin n=>X i.1 x)=u}

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem actualDigitCylinder_zero (X : ℕ→Ω→V) (u : Fin 0→V) :
    actualDigitCylinder X 0 u=univ := by
  ext x
  exact ⟨fun _=>trivial,fun _=>Subsingleton.elim _ _⟩

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem actualDigitCylinder_succ (X : ℕ→Ω→V) (n : ℕ) (u : Fin (n+1)→V) :
    actualDigitCylinder X (n+1) u =
      actualDigitCylinder X n (Fin.init u)∩digitEvent (X n) (u (Fin.last n)) := by
  ext x
  constructor
  · intro h
    exact ⟨congrArg Fin.init h,congrFun h (Fin.last n)⟩
  · rintro ⟨h,h'⟩
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · exact h'
    · exact congrFun h j

theorem actualDigitCylinder_history (H : Ω→Y) (X : ℕ→Ω→V) (n : ℕ) (u : Fin n→V) :
    MeasurableSet[digitHistorySpace H X n] (actualDigitCylinder X n u) :=
  (measurable_snd.comp (Measurable.of_comap_le (f:=digitHistory H X n) le_rfl))
    (measurableSet_singleton u)

def PhysicalDigitWeights (Y V : Type*) :=
  (n : ℕ)→V→(Y×(Fin n→V))→ℝ≥0∞

def panelCylinderWeight (q : PhysicalDigitWeights Y V) : (n : ℕ)→Y→(Fin n→V)→ℝ≥0∞
  | 0,_,_=>1
  | n+1,y,u=>panelCylinderWeight q n y (Fin.init u)*q n (u (Fin.last n)) (y,Fin.init u)

omit [MeasurableSingletonClass V] in
theorem measurable_panelCylinderWeight (q : PhysicalDigitWeights Y V)
    (hq : ∀ n i,Measurable (q n i)) (n : ℕ) (u : Fin n→V) :
    Measurable (fun y=>panelCylinderWeight q n y u) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih (Fin.init u)).mul ((hq n (u (Fin.last n))).comp (measurable_id.prodMk measurable_const))

omit [IsProbabilityMeasure μ] [MeasurableSingletonClass V] in
theorem actualPredictablePhysicalWeights (μ : Measure Ω) (H : Ω→Y) (X : ℕ→Ω→V) :
    ∃ q : PhysicalDigitWeights Y V,
      (∀ n i,Measurable (q n i)) ∧
      (∀ n i x,q n i (digitHistory H X n x)=
        ENNReal.ofReal (digitPosterior μ (digitHistorySpace H X n) (X n) i x)) := by
  have h (n : ℕ) (i : V) : Measurable[digitHistorySpace H X n]
      (digitPosterior μ (digitHistorySpace H X n) (X n) i) :=
    stronglyMeasurable_condExp.measurable
  choose q hq he using fun n i=>(h n i).exists_eq_measurable_comp
  refine ⟨fun n i p=>ENNReal.ofReal (q n i p),fun n i=>(hq n i).ennreal_ofReal,?_⟩
  intro n i x
  exact (congrArg ENNReal.ofReal (congrFun (he n i) x)).symm

theorem physical_cylinder_density
    (H : Ω→Y) (X : ℕ→Ω→V)
    (hH : Measurable H) (hX : ∀ n,Measurable (X n))
    (q : PhysicalDigitWeights Y V) (hq : ∀ n i,Measurable (q n i))
    (he : ∀ n i x,q n i (digitHistory H X n x)=
      ENNReal.ofReal (digitPosterior μ (digitHistorySpace H X n) (X n) i x))
    (n : ℕ) (u : Fin n→V) :
    (μ.restrict (actualDigitCylinder X n u)).map H =
      (μ.map H).withDensity (fun y=>panelCylinderWeight q n y u) := by
  induction n with
  | zero => rw [actualDigitCylinder_zero,Measure.restrict_univ]; simp [panelCylinderWeight]
  | succ n ih =>
    let v := Fin.init u
    let C := actualDigitCylinder X n v
    let E := digitEvent (X n) (u (Fin.last n))
    let r := fun y=>q n (u (Fin.last n)) (y,v)
    let p := fun y=>panelCylinderWeight q n y v
    have hm : (digitHistorySpace H X n)≤m₀ := (digitHistory_measurable hH hX n).comap_le
    have hE : @MeasurableSet Ω m₀ E := hX n (measurableSet_singleton _)
    have hC := actualDigitCylinder_history H X n v
    have hr : Measurable r := (hq n _).comp (measurable_id.prodMk measurable_const)
    have hp := measurable_panelCylinderWeight q hq n v
    have hHm : Measurable[(digitHistorySpace H X n)] H :=
      measurable_fst.comp (Measurable.of_comap_le (f:=digitHistory H X n) le_rfl)
    have e := restrict_trim_eq_withDensity_eventMark (μ:=μ) hm hE
    have hQM : Measurable[(digitHistorySpace H X n)] (fun x=>ENNReal.ofReal (digitPosterior μ (digitHistorySpace H X n) (X n) (u (Fin.last n)) x)) :=
      stronglyMeasurable_condExp.measurable.ennreal_ofReal
    apply Measure.ext
    intro A hA
    let B := H⁻¹' A ∩ C
    have hB : MeasurableSet[(digitHistorySpace H X n)] B := (hHm hA).inter hC
    have eff (x : Ω) (hx : x∈B) :
        ENNReal.ofReal (digitPosterior μ (digitHistorySpace H X n) (X n) (u (Fin.last n)) x)=r (H x) := by
      have eh : digitHistory H X n x=(H x,v) := Prod.ext rfl hx.2
      rw [←he,eh]
    have hEval := congrArg (fun z : @Measure Ω (digitHistorySpace H X n)=>z B) e
    rw [trim_measurableSet_eq hm hB,Measure.restrict_apply (hm _ hB),withDensity_apply _ hB,
      restrict_trim hm μ hB] at hEval
    change μ (B∩E)=∫⁻ x,ENNReal.ofReal (digitPosterior μ (digitHistorySpace H X n) (X n) (u (Fin.last n)) x)
      ∂(μ.restrict B).trim hm at hEval
    rw [lintegral_trim hm hQM] at hEval
    rw [Measure.map_apply hH hA,actualDigitCylinder_succ,Measure.restrict_apply (hH hA),
      withDensity_apply _ hA]
    change μ (H⁻¹' A∩(C∩E))=∫⁻ y in A,p y*r y ∂μ.map H
    rw [←inter_assoc]
    change μ (B∩E)=_
    rw [hEval]
    have hrB : (∫⁻ x in B,ENNReal.ofReal (digitPosterior μ (digitHistorySpace H X n) (X n) (u (Fin.last n)) x) ∂μ)=
        ∫⁻ x in B,r (H x) ∂μ := setLIntegral_congr_fun (hm _ hB) eff
    rw [hrB]
    rw [show μ.restrict B=(μ.restrict C).restrict (H⁻¹' A) from Measure.restrict_restrict (hH hA) |>.symm]
    rw [←setLIntegral_map hA hr hH,ih v]
    exact setLIntegral_withDensity_eq_setLIntegral_mul _ hp hr hA

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.actualPredictablePhysicalWeights
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physical_cylinder_density


open Set Filter MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {Ω Y V : Type*} {m₀ : MeasurableSpace Ω}
  [MeasurableSpace Y] [MeasurableSpace V] [Fintype V] [Nonempty V]
  [MeasurableSingletonClass V] {μ : Measure Ω} [IsProbabilityMeasure μ]

def uniformDigitSequence (V : Type*) [MeasurableSpace V] [Finite V] [Nonempty V] :
    Measure (ℕ→V) :=
  Measure.infinitePi (fun _ : ℕ=>ProbabilityTheory.uniformOn (Set.univ : Set V))

instance (V : Type*) [MeasurableSpace V] [Finite V] [Nonempty V] :
    IsProbabilityMeasure (uniformDigitSequence V) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

def digitSequencePanel (n : ℕ) (z : ℕ→V) : Fin n→V := fun i=>z i.1

omit [Fintype V] [Nonempty V] [MeasurableSingletonClass V] in
theorem digitSequencePanel_measurable (n : ℕ) : Measurable (digitSequencePanel (V:=V) n) :=
  Measurable.of_eval (fun i=>measurable_pi_apply i.1)

theorem uniformDigitSequence_panel_singleton (n : ℕ) (u : Fin n→V) :
    ((uniformDigitSequence V).map (digitSequencePanel n)) {u}=
      ((Fintype.card V:ℝ≥0∞)⁻¹)^n := by
  let r (j : ℕ) : Set V := if h : j<n then {u ⟨j,h⟩} else univ
  have hpi : (digitSequencePanel n)⁻¹' {u}=Set.pi (Finset.range n) r := by
    ext z
    constructor
    · intro hz j hj
      have h' : j<n := Finset.mem_range.mp hj
      have e : z j=u ⟨j,h'⟩ := congrFun (Set.mem_singleton_iff.mp hz) ⟨j,h'⟩
      simpa [r,h'] using e
    · intro hz
      apply Set.mem_singleton_iff.mpr
      funext j
      have e := hz j.1 (Finset.mem_range.mpr j.2)
      simpa [r,j.2,digitSequencePanel] using e
  rw [Measure.map_apply (digitSequencePanel_measurable n) (measurableSet_singleton u),hpi,
    uniformDigitSequence]
  have hr (i : ℕ) (hi : i∈Finset.range n) : MeasurableSet (r i) := by
    simp [r,Finset.mem_range.mp hi]
  rw [Measure.infinitePi_pi (μ:=fun _ : ℕ=>ProbabilityTheory.uniformOn (Set.univ : Set V)) hr]
  have hword (i : ℕ) (hi : i∈Finset.range n) :
      ProbabilityTheory.uniformOn (Set.univ : Set V) (r i)=(Fintype.card V:ℝ≥0∞)⁻¹ := by
    rw [ProbabilityTheory.uniformOn_univ,show r i={u ⟨i,Finset.mem_range.mp hi⟩}
      from dite_eq_left (Finset.mem_range.mp hi),Measure.count_singleton,one_div]
  rw [Finset.prod_congr rfl hword]
  simp

def physicalPanelRatio (q : PhysicalDigitWeights Y V) (n : ℕ) (p : Y×(Fin n→V)) : ℝ≥0∞ :=
  ((Fintype.card V:ℝ≥0∞)^n)*panelCylinderWeight q n p.1 p.2

omit [Nonempty V] in
theorem measurable_physicalPanelRatio (q : PhysicalDigitWeights Y V) (hq : ∀ n i,Measurable (q n i))
    (n : ℕ) : Measurable (physicalPanelRatio q n) := by
  let C (u : Fin n→V) : Set (Y×(Fin n→V)) := Prod.snd⁻¹' {u}
  let g (u : Fin n→V) (p : Y×(Fin n→V)) := ((Fintype.card V:ℝ≥0∞)^n)*panelCylinderWeight q n p.1 u
  have e (p : Y×(Fin n→V)) : physicalPanelRatio q n p =∑ u,(C u).indicator (g u) p := by
    rw [Finset.sum_eq_single p.2]
    · simp [C,g,physicalPanelRatio]
    · intro u _ hu
      have hh : p∉C u := fun h=>hu (Set.mem_singleton_iff.mp h).symm
      exact indicator_of_notMem hh (g u)
    · simp
  rw [funext e]
  exact Finset.measurable_sum _ (fun u _=>
    (measurable_const.mul ((measurable_panelCylinderWeight q hq n u).comp measurable_fst)).indicator
      (measurable_snd (measurableSet_singleton _)))

def physicalObservationJoint (μ : Measure Ω) (H : Ω→Y) (X : ℕ→Ω→V) : Measure (Y×(ℕ→V)) :=
  μ.map (fun x=>(H x,fun j=>X j x))

def physicalObservationReference (μ : Measure Ω) (H : Ω→Y) : Measure (Y×(ℕ→V)) :=
  (μ.map H).prod (uniformDigitSequence V)

theorem finite_panel_density_of_rectangles {W : Type*} [Countable W] [MeasurableSpace W]
    [MeasurableSingletonClass W] {a b : Measure (Y×W)}
    (h : ∀ (A : Set Y),MeasurableSet A→∀ w : W,a (A×ˢ{w})=b (A×ˢ{w})) : a=b := by
  apply Measure.ext
  intro S hS
  let A (w : W) := (fun y=>(y,w))⁻¹'S
  let B (w : W) := A w×ˢ{w}
  have hA (w : W) : MeasurableSet (A w) := (measurable_id.prodMk measurable_const) hS
  have hB (w : W) : MeasurableSet (B w) := (hA w).prod (measurableSet_singleton w)
  have hd : Pairwise (fun i j=>Disjoint (B i) (B j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro p hi hj
    exact hij ((Set.mem_singleton_iff.mp hi.2).symm.trans (Set.mem_singleton_iff.mp hj.2))
  have e : S=⋃ w,B w := by
    ext p
    constructor
    · intro hp
      exact mem_iUnion.mpr ⟨p.2,⟨hp,rfl⟩⟩
    · intro hp
      obtain ⟨w,⟨h₁,h₂⟩⟩:=mem_iUnion.mp hp
      change (p.1,w)∈S at h₁
      rwa [←Set.mem_singleton_iff.mp h₂] at h₁
  rw [e,measure_iUnion hd hB,measure_iUnion hd hB]
  exact tsum_congr (fun w=>h (A w) (hA w) w)

/-- True RN density on each entire finite panel, for the actual
joint law and the product of its observation marginal and the
uniform independent digits. -/
theorem physical_observed_joint_panel_ratio
    (H : Ω→Y) (X : ℕ→Ω→V)
    (hH : Measurable H) (hX : ∀ n,Measurable (X n))
    (q : PhysicalDigitWeights Y V) (hq : ∀ n i,Measurable (q n i))
    (he : ∀ n i x,q n i (digitHistory H X n x)=
      ENNReal.ofReal (digitPosterior μ (digitHistorySpace H X n) (X n) i x))
    (n : ℕ) :
    (physicalObservationJoint μ H X).map (observationPanel n) =
      ((physicalObservationReference (V:=V) μ H).map (observationPanel n)).withDensity
        (physicalPanelRatio q n) := by
  let ν := μ.map H
  let ρ := (uniformDigitSequence V).map (digitSequencePanel n)
  let k := (Fintype.card V:ℝ≥0∞)
  have hk : k≠0 := by
    change (Fintype.card V:ℝ≥0∞)≠0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V≠0)
  have hk' : k≠∞ := ENNReal.natCast_ne_top _
  have hR := measurable_physicalPanelRatio q hq n
  have hpRef : (physicalObservationReference (V:=V) μ H).map (observationPanel n)=ν.prod ρ := by
    change Measure.map (Prod.map id (digitSequencePanel n))
      (ν.prod (uniformDigitSequence V))=_
    rw [←Measure.map_prod_map _ _ measurable_id (digitSequencePanel_measurable n),Measure.map_id]
  rw [hpRef]
  apply finite_panel_density_of_rectangles
  intro A hA u
  let C := actualDigitCylinder X n u
  have hC : MeasurableSet C :=
    (digitHistory_measurable hH hX n).comap_le _ (actualDigitCylinder_history H X n u)
  have hCyl := physical_cylinder_density (μ:=μ) H X hH hX q hq he n u
  have hRect : MeasurableSet (A×ˢ({u}:Set (Fin n→V))) := hA.prod (measurableSet_singleton _)
  have hAc : ((physicalObservationJoint μ H X).map (observationPanel n)) (A×ˢ{u})=
      ((μ.restrict C).map H) A := by
    rw [Measure.map_apply (observationPanel_measurable n) hRect,
      physicalObservationJoint,Measure.map_apply (hH.prodMk (Measurable.of_eval hX))
        ((observationPanel_measurable n) hRect),Measure.map_apply hH hA,Measure.restrict_apply (hH hA)]
    rfl
  rw [hAc,hCyl,withDensity_apply _ hA,withDensity_apply _ hRect,
    ←Measure.prod_restrict,lintegral_prod _ hR.aemeasurable]
  have hInner (y : Y) :
      (∫⁻ w in ({u}:Set (Fin n→V)),physicalPanelRatio q n (y,w) ∂ρ)=
        panelCylinderWeight q n y u := by
    rw [lintegral_singleton,uniformDigitSequence_panel_singleton]
    change (k^n*panelCylinderWeight q n y u)*k⁻¹^n=_
    calc
      _=panelCylinderWeight q n y u * (k*k⁻¹)^n := by rw [mul_pow]; ac_rfl
      _=_ := by rw [ENNReal.mul_inv_cancel hk hk',one_pow,mul_one]
  simp_rw [hInner]
  rfl

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.uniformDigitSequence_panel_singleton
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physical_observed_joint_panel_ratio


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {Ω Y V : Type*} {m₀ : MeasurableSpace Ω}
  [MeasurableSpace Y] [MeasurableSpace V] [Fintype V] [Nontrivial V]
  [MeasurableSingletonClass V] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Nontrivial V] [MeasurableSingletonClass V] [IsProbabilityMeasure μ] in
theorem physicalPanelRatio_realized_product
    (H : Ω→Y) (X : ℕ→Ω→V) (q : PhysicalDigitWeights Y V)
    (he : ∀ n i x,q n i (digitHistory H X n x)=
      ENNReal.ofReal (digitPosterior μ (digitHistorySpace H X n) (X n) i x))
    (n : ℕ) (x : Ω) :
    physicalPanelRatio q n (digitHistory H X n x) =
      ∏ j∈Finset.range n,(Fintype.card V:ℝ≥0∞)*
        ENNReal.ofReal (digitPosterior μ (digitHistorySpace H X j) (X j) (X j x) x) := by
  induction n with
  | zero => simp [physicalPanelRatio,panelCylinderWeight]
  | succ n ih =>
    rw [Finset.prod_range_succ,←ih]
    unfold physicalPanelRatio
    change ((Fintype.card V:ℝ≥0∞)^(n+1))*
        (panelCylinderWeight q n (H x) (fun i=>X i.1 x)*
          q n (X n x) (digitHistory H X n x)) =
      ((Fintype.card V:ℝ≥0∞)^n*panelCylinderWeight q n (H x) (fun i=>X i.1 x))*
        ((Fintype.card V:ℝ≥0∞)*ENNReal.ofReal
          (digitPosterior μ (digitHistorySpace H X n) (X n) (X n x) x))
    rw [pow_succ,he]
    ac_rfl

variable [AddGroup V]

theorem physical_free_paths_ac_from_shift_budget
    (H : Ω→Y) (X : ℕ→Ω→V) (hH : Measurable H)
    (hX : ∀ n,Measurable (X n)) (T : ℕ→Y→ℝ)
    (hT : ∀ n,Measurable (T n))
    (hB : ∀ n,∀ᵐ x ∂μ,T n (H x)∈Icc 0 1)
    (hS : ObservedShiftBudget μ (finiteDigitFiltration H X hH hX) X (fun n=>T n ∘ H))
    (Free : Set Y) (hFree : MeasurableSet Free)
    (hTail : ∀ᵐ x ∂μ,H x∈Free→∀ᶠ n in atTop,¬T n (H x)<revealThreshold V) :
    (physicalObservationJoint μ H X).restrict (Prod.fst⁻¹'Free) ≪
      physicalObservationReference (V:=V) μ H := by
  let F := finiteDigitFiltration H X hH hX
  let C := fun x=>(H x,fun j=>X j x)
  have hC : Measurable C := hH.prodMk (Measurable.of_eval hX)
  let a := physicalObservationJoint μ H X
  let b := physicalObservationReference (V:=V) μ H
  let : IsFiniteMeasure a := Measure.isFiniteMeasure_map μ C
  let : IsFiniteMeasure (μ.map H) := Measure.isFiniteMeasure_map μ H
  let : IsFiniteMeasure b := by dsimp [b,physicalObservationReference]; infer_instance
  obtain ⟨q,hq,he⟩:=actualPredictablePhysicalWeights μ H X
  let R := physicalPanelRatio q
  have hR := measurable_physicalPanelRatio q hq
  have hPanel := physical_observed_joint_panel_ratio (μ:=μ) H X hH hX q hq he
  have hN (n : ℕ) : Measurable[F (n+1)] (X n) := digit_next_measurable H X n
  have hObs (n : ℕ) : Measurable[F n] H :=
    measurable_fst.comp (Measurable.of_comap_le (f:=digitHistory H X n) le_rfl)
  let U : Set (Y×(ℕ→V)) := Prod.fst⁻¹' Free
  have hU : MeasurableSet U := measurable_fst hFree
  apply observed_ratio_bounded_restrict_ac a b R hR hPanel U hU
  have hMeas : MeasurableSet {p : Y×(ℕ→V) | p∈U→∃ l : ℕ,p∈panelRatioCut R l} := by
    have e : {p : Y×(ℕ→V) | p∈U→∃ l : ℕ,p∈panelRatioCut R l} =
        Uᶜ∪⋃ l : ℕ,panelRatioCut R l := by ext p; simp [imp_iff_not_or]
    rw [e]
    exact hU.compl.union (MeasurableSet.iUnion (fun l=>measurableSet_panelRatioCut R hR l))
  change ∀ᵐ p ∂μ.map C,p∈U→∃ l : ℕ,p∈panelRatioCut R l
  apply (ae_map_iff hC.aemeasurable hMeas).2
  have hP := finite_slice_free_digit_products_limit (μ:=μ) F X (fun n=>T n ∘ H) hN
    (fun n=>(hT n).comp (hObs n)) hB hS
  have hPos (i : ℕ) := actual_realized_digit_probability_pos (μ:=μ) F (hX i) i
  filter_upwards [hP,hTail,ae_all_iff.mpr hPos] with x hprod hFreeTail hxPos
  intro hF
  obtain ⟨α,_,hα⟩ := hprod (hFreeTail hF)
  obtain ⟨M,hM⟩:=hα.bddAbove_range
  obtain ⟨l,hl⟩:=exists_nat_gt M
  refine ⟨l,mem_iInter.mpr (fun n=>?_ )⟩
  change physicalPanelRatio q n (digitHistory H X n x)≤(l:ℝ≥0∞)
  rw [physicalPanelRatio_realized_product H X q he n x,←ENNReal.ofReal_natCast l]
  have e (j : ℕ) : (Fintype.card V:ℝ≥0∞)*
        ENNReal.ofReal (digitPosterior μ (F j) (X j) (X j x) x) =
      ENNReal.ofReal ((Fintype.card V:ℝ)*digitPosterior μ (F j) (X j) (X j x) x) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  change (∏ j∈Finset.range n,(Fintype.card V:ℝ≥0∞)*
    ENNReal.ofReal (digitPosterior μ (F j) (X j) (X j x) x))≤ENNReal.ofReal (l:ℝ)
  simp_rw [e]
  rw [←ENNReal.ofReal_prod_of_nonneg
    (fun i _=>mul_nonneg (Nat.cast_nonneg _) (hxPos i).le)]
  exact ENNReal.ofReal_le_ofReal ((hM ⟨n,rfl⟩).trans hl.le)

variable [MeasurableEq Y] [MeasurableSingletonClass Y]

/-- After the three physical calibrations, all non-atomic observation
values have countably many actual digit records on one Borel conull
carrier. Full countable Borel output support is retained in the
Fubini step; no particular representative is selected in that step. -/
theorem finite_slice_observable_atoms_or_countable_records
    {I : Type*} [Countable I]
    (H : Ω→Y) (X : ℕ→Ω→V) (hH : Measurable H)
    (hX : ∀ n,Measurable (X n)) (T₀ T₁ T₂ : ℕ→Y→ℝ)
    (hT₀ : ∀ n,Measurable (T₀ n)) (hT₁ : ∀ n,Measurable (T₁ n)) (hT₂ : ∀ n,Measurable (T₂ n))
    (hB₀ : ∀ n,∀ᵐ x ∂μ,T₀ n (H x)∈Icc 0 1)
    (hB₁ : ∀ n,∀ᵐ x ∂μ,T₁ n (H x)∈Icc 0 1)
    (hB₂ : ∀ n,∀ᵐ x ∂μ,T₂ n (H x)∈Icc 0 1)
    (hS₀ : ObservedShiftBudget μ (finiteDigitFiltration H X hH hX) X
      (fun n=>T₀ n ∘ H))
    (hS₁ : ObservedShiftBudget μ (staggeredFiltration (finiteDigitFiltration H X hH hX) 0)
      (staggeredPair X 0) (fun n=>T₁ n ∘ H))
    (hS₂ : ObservedShiftBudget μ (staggeredFiltration (finiteDigitFiltration H X hH hX) 1)
      (staggeredPair X 1) (fun n=>T₂ n ∘ H))
    (outputs : I→(ℕ→V)→Y) (hOutputs : ∀ i,Measurable (outputs i))
    (hFull : ∀ᵐ x ∂μ,∃ i,H x=outputs i (fun n=>X n x)) :
    ∃ Good : Set Ω,MeasurableSet Good ∧ μ Goodᶜ=0 ∧
      ∀ y,(μ.map H) {y}=0→
        (((fun x n=>X n x) : Ω→ℕ→V) '' (Good∩H⁻¹'{y})).Countable := by
  let F := finiteDigitFiltration H X hH hX
  let R := labelRevealed (V:=V) T₀
  obtain ⟨hR,p,hp,hPhase⟩:=finite_slice_three_histories_one_phase (μ:=μ) H X hH hX
    T₀ T₁ T₂ hT₀ hT₁ hT₂ hB₀ hB₁ hB₂ hS₀ hS₁ hS₂
  have hTail : ∀ᵐ x ∂μ,H x∈Rᶜ→∀ᶠ n in atTop,¬T₀ n (H x)<revealThreshold V := by
    filter_upwards [hPhase] with x hx h
    exact hx.1.mono (fun n hn hr=>h (hn.mp hr))
  have hAC := physical_free_paths_ac_from_shift_budget (μ:=μ) H X hH hX T₀ hT₀ hB₀ hS₀
    Rᶜ hR.compl hTail
  have hAtomic := product_ac_forces_label_atoms μ (uniformDigitSequence V) H
    (fun x n=>X n x) hH (Measurable.of_eval hX) outputs hOutputs hFull
    (Prod.fst⁻¹' Rᶜ) (measurable_fst hR.compl) hAC
  let G := EventuallyPredicted X p ∩ H⁻¹'R
  let S := observationAtoms (μ.map H)
  let Good := G∪H⁻¹'S
  let : IsFiniteMeasure (μ.map H) := Measure.isFiniteMeasure_map μ H
  have hG : MeasurableSet G := (measurableSet_eventuallyPredicted hX
    (fun n=>(hp n).mono (F.le n) le_rfl)).inter (hH hR)
  refine ⟨Good,hG.union (hH (measurableSet_observationAtoms (μ.map H))),?_ ,?_⟩
  · rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hPhase,hAtomic] with x hx hxa
    intro hBad
    by_cases h : H x∈R
    · obtain ⟨N,hN⟩:=eventually_atTop.1 (hx.2 h)
      exact hBad (Or.inl ⟨⟨N,hN⟩,h⟩)
    · exact hBad (Or.inr (hxa h))
  · intro y hy
    refine (revealed_tail_countable_digit_records hp y).mono (image_mono ?_)
    intro x hx
    refine ⟨?_,hx.2⟩
    have e : H x=y := Set.mem_singleton_iff.mp hx.2
    by_cases h : x∈G
    · exact h.1
    · have ha : 0<(μ.map H) {H x} := hx.1.resolve_left h
      rw [e,hy] at ha
      exact (lt_irrefl 0 ha).elim

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physical_free_paths_ac_from_shift_budget
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_slice_observable_atoms_or_countable_records


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.PredictionChange (eventMark eventMark_memLp)

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Conditional expectations transported by the actual measure-preserving
map and by the full pullback sigma-field, with no inverse needed. -/
theorem condExp_comap_measurePreserving {m : MeasurableSpace Ω} (hm : m≤m₀)
    {g : Ω→Ω} (hg : @MeasurePreserving Ω Ω m₀ m₀ g μ μ)
    {f : Ω→ℝ} (hf : Integrable f μ) :
    (μ[f | m]) ∘ g =ᵐ[μ] μ[f ∘ g | m.comap g] := by
  let _ : MeasurableSpace Ω := m₀
  have hle : m.comap g ≤ m₀ := fun s hs => by
    obtain ⟨t,ht,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    exact hg.measurable (hm _ ht)
  have hI : Integrable (μ[f|m]) μ := integrable_condExp
  have hgI : Integrable ((μ[f|m]) ∘ g) μ :=
    hg.integrable_comp_of_integrable hI
  refine ae_eq_condExp_of_forall_setIntegral_eq hle
    (hg.integrable_comp_of_integrable hf) (fun _ _ _=>hgI.integrableOn) ?_
    ((stronglyMeasurable_condExp (m:=m)).comp_measurable
      (Measurable.of_comap_le (f:=g) le_rfl)).aestronglyMeasurable
  intro s hs _
  obtain ⟨t,ht,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have htm : @MeasurableSet Ω m₀ t := hm _ ht
  have hset (r : Ω→ℝ) (hr : AEStronglyMeasurable r μ) :
      (∫ x in g⁻¹'t,(r ∘ g) x ∂μ)=∫ x in t,r x ∂μ := by
    have hr' : AEStronglyMeasurable r (@Measure.map Ω Ω m₀ m₀ g μ) := by
      rw [hg.map_eq]
      exact hr
    have h := setIntegral_map htm hr' hg.aemeasurable
    rw [hg.map_eq] at h
    exact h.symm
  rw [hset _ hI.aestronglyMeasurable,hset _ hf.aestronglyMeasurable]
  exact setIntegral_condExp hm hf ht

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype V]

/-- Predictable varying permutations of the whole next-digit row. All
coordinates hold on one conull carrier, including when the coordinate is
chosen from the realized next digit. -/
theorem conditional_digit_covariance_of_predictable_permutation
    {m : MeasurableSpace Ω} (hm : m≤m₀) (g : Ω→Ω) (hg : @MeasurePreserving Ω Ω m₀ m₀ g μ μ)
    {D : Ω→V} (hD : @Measurable Ω V m₀ _ D)
    (σ : Ω→Equiv.Perm V)
    (hσ : ∀ i,Measurable[m.comap g] (fun x=>σ x i))
    (hStep : ∀ᵐ x ∂μ,D (g x)=σ x (D x)) :
    ∀ᵐ x ∂μ,∀ u,
      μ[eventMark {w | D w=σ x u} | m] (g x)=
      μ[eventMark {w | D w=u} | m.comap g] x := by
  let k := m.comap g
  let _ : MeasurableSpace Ω := m₀
  have hk : k≤m₀ := fun _ h=>by
    obtain ⟨B,hB,rfl⟩ := MeasurableSpace.measurableSet_comap.mp h
    exact hg.measurable (hm _ hB)
  let E (v : V) : Set Ω := {w | D w=v}
  have hE (v : V) : @MeasurableSet Ω m₀ (E v) := hD (measurableSet_singleton v)
  have hI (v : V) : Integrable (eventMark (E v)) μ :=
    (eventMark_memLp (hE v)).integrable one_le_two
  have hCov (v : V) : ∀ᵐ x ∂μ,μ[eventMark (E v)|m] (g x)=
      μ[eventMark (E v) ∘ g|k] x :=
    condExp_comap_measurePreserving hm hg (hI v)
  have hLoc (u v : V) : ∀ᵐ x ∂μ,σ x u=v→
      μ[eventMark (E v) ∘ g|k] x=μ[eventMark (E u)|k] x := by
    let A : Set Ω := {x | σ x u=v}
    have hA : MeasurableSet[k] A := hσ u (measurableSet_singleton v)
    have hEq : ∀ᵐ x ∂μ,x∈A→(eventMark (E v) ∘ g) x=eventMark (E u) x := by
      filter_upwards [hStep] with x hx h
      have e : D (g x)=v ↔ D x=u := by
        change σ x u=v at h
        rw [hx,←h]
        exact (σ x).injective.eq_iff
      by_cases a : D x=u
      · simp [eventMark,E,a,e.mpr a]
      · have na : ¬D (g x)=v := fun b=>a (e.mp b)
        simp [eventMark,E,a,na]
    have hAe : A.indicator (eventMark (E v) ∘ g)=ᵐ[μ] A.indicator (eventMark (E u)) := by
      filter_upwards [hEq] with x hx
      by_cases h : x∈A
      · rw [indicator_of_mem h,indicator_of_mem h]
        exact hx h
      · rw [indicator_of_notMem h,indicator_of_notMem h]
    have h := (condExp_indicator (hg.integrable_comp_of_integrable (hI v)) hA).symm.trans
      ((condExp_congr_ae hAe).trans (condExp_indicator (hI u) hA))
    filter_upwards [h] with x hx h'
    simpa only [indicator_of_mem (show x∈A from h')] using hx
  filter_upwards [ae_all_iff.mpr hCov,ae_all_iff.mpr (fun u=>ae_all_iff.mpr (hLoc u))]
    with x hc hh
  intro u
  exact (hc (σ x u)).trans (hh u (σ x u) rfl)

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.condExp_comap_measurePreserving
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.conditional_digit_covariance_of_predictable_permutation


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {Ω Y V : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace Y] [MeasurableSpace V]

/-- The action has a genuine invertible finite-prefix readback. The carry
is a Borel function of the old prefix only, and the same additive
permutation acts on differences of every digit. -/
structure AffineDigitReadback [AddCommGroup V] (X : ℕ→Ω→V) (g : Ω→Ω) where
  prefixEquiv : ∀ n : ℕ,(Fin n→V) ≃ᵐ (Fin n→V)
  prefixEq : ∀ n x,(fun i : Fin n=>X i.1 (g x))=prefixEquiv n (fun i=>X i.1 x)
  linear : V ≃+ V
  carry : ∀ n : ℕ,(Fin n→V)→V
  measurableCarry : ∀ n,Measurable (carry n)
  digitEq : ∀ᵐ x ∂μ,∀ n,X n (g x)=
    linear (X n x)+carry n (fun i=>X i.1 x)

variable [AddCommGroup V]

omit [IsProbabilityMeasure μ] in
theorem digitHistory_comap_affine_readback {H : Ω→Y} {X : ℕ→Ω→V} {g : Ω→Ω}
    (P : AffineDigitReadback (μ:=μ) X g) (n : ℕ) :
    (digitHistorySpace H X n).comap g=digitHistorySpace (H∘g) X n := by
  let e := (MeasurableEquiv.refl Y).prodCongr (P.prefixEquiv n)
  let f := digitHistory (H∘g) X n
  let h := digitHistory H X n ∘ g
  have p (x : Ω) : h x=e (f x) :=
    Prod.ext rfl (P.prefixEq n x)
  have e₁ : e ∘ f=h := funext (fun x=>(p x).symm)
  have e₂ : e.symm ∘ h=f := funext (fun x=>(congrArg e.symm (p x)).trans (e.symm_apply_apply _))
  unfold digitHistorySpace
  rw [MeasurableSpace.comap_comp]
  apply le_antisymm
  · have hm := e.measurable.comp (Measurable.of_comap_le (f:=f) le_rfl)
    rw [e₁] at hm
    exact hm.comap_le
  · have hm := e.symm.measurable.comp (Measurable.of_comap_le (f:=h) le_rfl)
    rw [e₂] at hm
    exact hm.comap_le

variable [Fintype V] [MeasurableSingletonClass V]

/-- Off-diagonal digit covariance, on one conull set simultaneously for
each depth and every offset v. The actual carry cancels, leaving the
single component action on v used in the book. -/
theorem physical_off_digit_covariance (H : Ω→Y) (X : ℕ→Ω→V)
    (hH : Measurable H) (hX : ∀ n,Measurable (X n)) {g : Ω→Ω}
    (hg : MeasurePreserving g μ μ)
    (P : AffineDigitReadback (μ:=μ) X g) :
    ∀ᵐ x ∂μ,∀ n v,
      digitPosterior μ (digitHistorySpace H X n) (X n) (X n (g x)+P.linear v) (g x)=
      digitPosterior μ (digitHistorySpace (H∘g) X n) (X n) (X n x+v) x := by
  have hc (n : ℕ) :
      ∀ᵐ x ∂μ,∀ u,
        digitPosterior μ (digitHistorySpace H X n) (X n)
          (P.linear u+P.carry n (fun i=>X i.1 x)) (g x)=
        digitPosterior μ (digitHistorySpace (H∘g) X n) (X n) u x := by
    let sigma : Ω→Equiv.Perm V := fun x=>
      P.linear.toEquiv.trans (Equiv.addRight (P.carry n (fun i=>X i.1 x)))
    have hm := digitHistory_comap_affine_readback (H:=H) P n
    have hσ (u : V) : Measurable[(digitHistorySpace H X n).comap g] (fun x=>sigma x u) := by
      rw [hm]
      let r : (Y×(Fin n→V))→V := fun p=>P.linear u+P.carry n p.2
      have hr : Measurable r :=
        (measurable_of_countable (fun p : Fin n→V=>P.linear u+P.carry n p)).comp measurable_snd
      exact hr.comp (Measurable.of_comap_le (f:=digitHistory (H∘g) X n) le_rfl)
    have he : ∀ᵐ x ∂μ,X n (g x)=sigma x (X n x) := P.digitEq.mono (fun _ h=>h n)
    have h := conditional_digit_covariance_of_predictable_permutation
      (digitHistory_measurable hH hX n).comap_le g hg (hX n) sigma hσ he
    change ∀ᵐ x ∂μ,∀ u,
      digitPosterior μ (digitHistorySpace H X n) (X n) (sigma x u) (g x)=
      digitPosterior μ ((digitHistorySpace H X n).comap g) (X n) u x at h
    rw [hm] at h
    exact h
  filter_upwards [P.digitEq,ae_all_iff.mpr hc] with x hx hc' n v
  have h := hc' n (X n x+v)
  rw [map_add,add_right_comm,←hx n] at h
  exact h

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physical_off_digit_covariance


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.PredictionChange
open InvariantsUniversality.InvariantChoice.SpectralStraightening

variable {Ω Y V : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace Y] [MeasurableSpace V] [Fintype V] [MeasurableSingletonClass V]

omit [IsProbabilityMeasure μ] [Fintype V] [MeasurableSingletonClass V] in
/-- The earlier observation theorem uses the same history with the
redundant one-point prefix kept explicitly. -/
theorem unit_observationFiltration_eq_digitHistorySpace
    (H : Ω→Y) (X : ℕ→Ω→V)
    (hH : Measurable H) (hX : ∀ n,Measurable (X n)) (n : ℕ) :
    (observationFiltration H (fun _=>()) X hH measurable_const hX n : MeasurableSpace Ω) =
      digitHistorySpace H X n := by
  let f := observationPrefix H (fun _=>()) X n
  let g := digitHistory H X n
  have he₁ : (fun p : Y×(Unit×(Fin n→V))=>(p.1,p.2.2)) ∘ f=g := rfl
  have he₂ : (fun p : Y×(Fin n→V)=>(p.1,((),p.2))) ∘ g=f := rfl
  have hF : Measurable (fun p : Y×(Fin n→V)=>(p.1,((),p.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hG : Measurable (fun p : Y×(Unit×(Fin n→V))=>(p.1,p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  apply le_antisymm
  · have h := hF.comp (Measurable.of_comap_le (f:=g) le_rfl)
    rw [he₂] at h
    exact h.comap_le
  · have h := hG.comp (Measurable.of_comap_le (f:=f) le_rfl)
    rw [he₁] at h
    exact h.comap_le

variable [StandardBorelSpace Y]

/-- Restate the verified 10.A.1 comparison using the exact finite history
and full measurable recovery from the actual digit tape. -/
theorem physical_prediction_change_same_history
    (H K : Ω→Y) (X : ℕ→Ω→V) (hH : Measurable H) (hK : Measurable K)
    (hX : ∀ n,Measurable (X n))
    (E : Y→Y→Prop) (hE : MeasurableSet {p : Y×Y | E p.1 p.2}) (he : Equivalence E)
    (hc : ∀ y,{z | E y z}.Countable)
    (hEquivalent : ∀ᵐ x ∂μ,E (H x) (K x))
    (recoverK recoverH : (Y×(ℕ→V))→Y)
    (hRK : Measurable recoverK) (hRH : Measurable recoverH)
    (hKRead : ∀ᵐ x ∂μ,K x=recoverK (H x,fun n=>X n x))
    (hHRead : ∀ᵐ x ∂μ,H x=recoverH (K x,fun n=>X n x)) :
    ∀ᵐ x ∂μ,(∑' n,ENNReal.ofReal (∑ i,
      (digitPosterior μ (digitHistorySpace K X n) (X n) i x -
        digitPosterior μ (digitHistorySpace H X n) (X n) i x)^2))<∞ := by
  let r (f : (Y×(ℕ→V))→Y) (p : Y×(Unit×(ℕ→V))) := f (p.1,p.2.2)
  have hr (f : (Y×(ℕ→V))→Y) (hf : Measurable f) : Measurable (r f) :=
    hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  let : Nonempty Y := (nonempty_of_isProbabilityMeasure μ).map H
  have h := countable_borel_observation_prediction_change
    (μ:=μ) hH hK (B₀:=fun _=>()) measurable_const hX hE he hc hEquivalent
    (hr recoverK hRK) (hr recoverH hRH) hKRead hHRead
  have hDigit (O : Ω→Y) (hO : Measurable O) (n : ℕ) (i : V) :
      conditionalDigit μ (observationFiltration O (fun _=>()) X hO measurable_const hX) X n i =
        digitPosterior μ (digitHistorySpace O X n) (X n) i := by
    unfold conditionalDigit digitPosterior
    rw [unit_observationFiltration_eq_digitHistorySpace]
    rfl
  simp_rw [digitDistance,hDigit] at h
  exact h

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physical_prediction_change_same_history


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.PredictionChange
open InvariantsUniversality.InvariantChoice.SpectralStraightening

abbrev NonzeroDigit (V : Type*) [Zero V] := {v : V // v≠0}

variable {Ω Y V : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace Y] [MeasurableSpace V] [Fintype V] [MeasurableSingletonClass V]
  [AddCommGroup V]

def affineOffsetMap (g : Ω→Ω) (A : V≃+V) (p : Ω×NonzeroDigit V) : Ω×NonzeroDigit V :=
  (g p.1,⟨A p.2.1,fun h=>p.2.2 (A.injective (h.trans (map_zero A).symm))⟩)

def offDigitScore (μ : Measure Ω) (H : Ω→Y) (X : ℕ→Ω→V) (n : ℕ)
    (p : Ω×NonzeroDigit V) : ℝ :=
  min 1 (max 0 (digitPosterior μ (digitHistorySpace H X n) (X n)
    (X n p.1+p.2.1) p.1))

omit [Fintype V] [MeasurableSingletonClass V] [IsProbabilityMeasure μ] in
theorem offDigitScore_mem_Icc (H : Ω→Y) (X : ℕ→Ω→V) (n : ℕ) (p : Ω×NonzeroDigit V) :
    offDigitScore μ H X n p∈Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

omit [IsProbabilityMeasure μ] in
theorem offDigitScore_measurable (H : Ω→Y) (X : ℕ→Ω→V)
    (hH : Measurable H) (hX : ∀ n,Measurable (X n)) (n : ℕ) :
    Measurable (offDigitScore μ H X n) := by
  let J : (Ω×NonzeroDigit V)→V := fun p=>X n p.1+p.2.1
  have hJ : Measurable J := (measurable_of_countable (fun p : V×V=>p.1+p.2)).comp
    (((hX n).comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd))
  let q (i : V) := digitPosterior μ (digitHistorySpace H X n) (X n) i
  have hq (i : V) : Measurable (q i) := stronglyMeasurable_condExp.measurable.mono
    (digitHistory_measurable hH hX n).comap_le le_rfl
  have e (p : Ω×NonzeroDigit V) : q (J p) p.1 =
      ∑ i,(J⁻¹'{i}).indicator (q i ∘ Prod.fst) p := by
    rw [Finset.sum_eq_single (J p)]
    · simp
    · intro i _ hi
      have h : p∉J⁻¹'{i} := fun hs=>hi (Set.mem_singleton_iff.mp hs).symm
      exact indicator_of_notMem h (q i ∘ Prod.fst)
    · simp
  change Measurable (fun p=>min 1 (max 0 (q (J p) p.1)))
  simp_rw [e]
  exact measurable_const.min (measurable_const.max
    (Finset.measurable_sum _ (fun i _=>((hq i).comp measurable_fst).indicator
      (hJ (measurableSet_singleton _)))))

/-- The physical square variation on every lifted affine edge is supplied
by 10.A.1’s observation change and the measurable carry identity. It
is not a separate property of the optimizer or of a different law. -/
theorem physical_off_digit_edge_energy
    (H : Ω→Y) (X : ℕ→Ω→V) (hH : Measurable H) (hX : ∀ n,Measurable (X n))
    {g : Ω→Ω} (hg : MeasurePreserving g μ μ)
    (P : AffineDigitReadback (μ:=μ) X g)
    (vLaw : Measure (NonzeroDigit V)) [IsProbabilityMeasure vLaw]
    (hChange : ∀ᵐ x ∂μ,(∑' n,ENNReal.ofReal (∑ i : V,
      (digitPosterior μ (digitHistorySpace (H∘g) X n) (X n) i x -
        digitPosterior μ (digitHistorySpace H X n) (X n) i x)^2))<∞) :
    ∀ᵐ p ∂μ.prod vLaw,edgeTapeEnergy (offDigitScore μ H X) (affineOffsetMap g P.linear) p<∞ := by
  have hBounds (n : ℕ) (i : V) :
      ∀ᵐ x ∂μ,digitPosterior μ (digitHistorySpace H X n) (X n) i x∈Icc 0 1 :=
    condExp_eventMark_bounds (μ:=μ) (digitHistory_measurable hH hX n).comap_le
      (hX n (measurableSet_singleton i))
  have hb := ae_all_iff.mpr (fun n=>ae_all_iff.mpr (hBounds n))
  have hb' := hg.quasiMeasurePreserving.tendsto_ae.eventually hb
  have hc := physical_off_digit_covariance H X hH hX hg P
  have h := (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=vLaw)).tendsto_ae.eventually
    (hChange.and (hb.and (hb'.and hc)))
  filter_upwards [h] with p hp
  obtain ⟨hCh,hb₁,hb₂,hc'⟩ := hp
  change (∑' n,ENNReal.ofReal ((offDigitScore μ H X n (affineOffsetMap g P.linear p) -
    offDigitScore μ H X n p)^2))<∞
  refine (ENNReal.tsum_le_tsum (fun n=>ENNReal.ofReal_le_ofReal ?_)).trans_lt hCh
  let q (K : Ω→Y) (i : V) (x : Ω) := digitPosterior μ (digitHistorySpace K X n) (X n) i x
  change (min 1 (max 0 (q H (X n (g p.1)+P.linear p.2.1) (g p.1))) -
    min 1 (max 0 (q H (X n p.1+p.2.1) p.1)))^2 ≤
      ∑ i,(q (H∘g) i p.1-q H i p.1)^2
  have h₁ := hb₁ n (X n p.1+p.2.1)
  have h₂ := hb₂ n (X n (g p.1)+P.linear p.2.1)
  have he : q H (X n (g p.1)+P.linear p.2.1) (g p.1)=q (H∘g) (X n p.1+p.2.1) p.1 :=
    hc' n p.2.1
  rw [max_eq_right h₂.1,min_eq_right h₂.2,max_eq_right h₁.1,min_eq_right h₁.2]
  change (q H (X n (g p.1)+P.linear p.2.1) (g p.1)-q H (X n p.1+p.2.1) p.1)^2≤_
  rw [he]
  exact Finset.single_le_sum (fun i _=>sq_nonneg (q (H∘g) i p.1-q H i p.1))
    (Finset.mem_univ (X n p.1+p.2.1))

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physical_off_digit_edge_energy


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.SpectralStraightening

variable {W J : Type*} [MeasurableSpace W] [Fintype J]

/-- The forward family need not contain its inverses as listed. Adjoin
the physical inverses; their edge energy is read back by the same inverse
under the same law, and enlarging the sum preserves the original gap. -/
theorem straightening_from_physical_forward_equivs
    (ρ : Measure W) [IsProbabilityMeasure ρ] (E : J→W≃ᵐW)
    (hE : ∀ j,MeasurePreserving (E j) ρ ρ)
    (K : ℝ) (hK : 0≤K)
    (hGap : ScalarSpectralGap ρ (Finset.univ.image (fun j=>⇑(E j))) K)
    (p : ℕ→W→ℝ) (hp : ∀ n,Measurable (p n))
    (hP : ∀ n w,p n w∈Icc 0 1)
    (hEdge : ∀ j,∀ᵐ w ∂ρ,edgeTapeEnergy p (E j) w<∞) :
    ∃ t : ℕ→ℝ,(∀ n,t n∈Icc 0 1) ∧ ∀ᵐ w ∂ρ,fullTapeEnergy (fun j=>p j w) t<∞ := by
  let f (j : J) : W→W := E j
  let b (j : J) : W→W := (E j).symm
  let S₀ := Finset.univ.image f
  let S₁ := Finset.univ.image b
  let S := S₀∪S₁
  have hb (j : J) : MeasurePreserving (b j) ρ ρ := MeasurePreserving.symm (E j) (hE j)
  have hs : SymmetricMapSet S := by
    intro s hs
    rcases Finset.mem_union.mp hs with h|h
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
      exact ⟨b j,Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
        (E j).symm_apply_apply,(E j).apply_symm_apply⟩
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
      exact ⟨f j,Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
        (E j).apply_symm_apply,(E j).symm_apply_apply⟩
  refine printed_straightening_10_A_2 ρ S hs ?_ ⟨K,?_⟩ p hp hP ?_
  · intro s hs
    rcases Finset.mem_union.mp hs with h|h
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h; exact hE j
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h; exact hb j
  · intro w hw
    refine (hGap w hw).trans (mul_le_mul_of_nonneg_left ?_ hK)
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    intro i _ _
    exact integral_nonneg (fun _=>sq_nonneg _)
  · intro s hs
    rcases Finset.mem_union.mp hs with h|h
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h; exact hEdge j
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
      filter_upwards [(hb j).quasiMeasurePreserving.tendsto_ae.eventually (hEdge j)] with w hw
      have e : edgeTapeEnergy p (b j) w=edgeTapeEnergy p (E j) (b j w) := by
        unfold edgeTapeEnergy fullTapeEnergy
        apply tsum_congr
        intro n
        rw [show (E j) (b j w)=w from (E j).apply_symm_apply w,sub_sq_comm]
      exact e.trans_lt hw

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.straightening_from_physical_forward_equivs


open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

theorem countable_source_of_countable_codes {Ω W : Type*} {G : Set Ω} {D : Ω→W}
    (hD : (D '' G).Countable) (hF : ∀ w,(D⁻¹'{w}).Countable) :
    G.Countable := by
  refine (hD.biUnion (fun w _=>hF w)).mono ?_
  intro x hx
  exact mem_biUnion ⟨x,hx,rfl⟩ rfl

theorem countableDigitFibers_forget_countable_tags
    {Ω W Y J : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace J] [MeasurableSingletonClass Y] [MeasurableSingletonClass J] [Countable J]
    (μ : Measure Ω) (H : Ω→Y×J) (hH : Measurable H)
    (D : Ω→W) (Good : Set Ω)
    (h : ∀ y j,(μ.map H) {(y,j)}=0→(D '' (Good∩H⁻¹'{(y,j)})).Countable)
    (y : Y) (hy : (μ.map (Prod.fst ∘ H)) {y}=0) :
    (D '' (Good∩(Prod.fst ∘ H)⁻¹' {y})).Countable := by
  have hz (j : J) : (μ.map H) {(y,j)}=0 := by
    rw [Measure.map_apply hH (measurableSet_singleton _)]
    rw [Measure.map_apply (measurable_fst.comp hH) (measurableSet_singleton _)] at hy
    apply nonpos_iff_eq_zero.mp
    rw [←hy]
    exact measure_mono (fun x hx=>show (H x).1=y from congrArg Prod.fst
      (Set.mem_singleton_iff.mp hx))
  refine (countable_iUnion (fun j=>h y j (hz j))).mono ?_
  rintro w ⟨x,hx,rfl⟩
  refine mem_iUnion.mpr ⟨(H x).2,⟨x,⟨hx.1,?_⟩,rfl⟩⟩
  exact Set.mem_singleton_iff.mpr (Prod.ext (Set.mem_singleton_iff.mp hx.2) rfl)

theorem all_positive_slots_of_product_ae
    {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J]
    (μ : Measure Ω) (τ : Measure J) [SFinite μ] [SFinite τ]
    (hτ : ∀ j,0<τ {j}) (P : Ω→J→Prop)
    (h : ∀ᵐ z ∂μ.prod τ,P z.1 z.2) :
    ∀ᵐ x ∂μ,∀ j,P x j := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  intro j
  by_contra hj
  have hz := ae_iff.mp hx
  exact (not_le_of_gt (hτ j))
    ((measure_mono (show ({j}:Set J)⊆{j' | ¬P x j'} from by
      rintro y hy
      have e : y=j := Set.mem_singleton_iff.mp hy
      exact e.symm ▸ hj)).trans_eq hz)

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.countableDigitFibers_forget_countable_tags
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.all_positive_slots_of_product_ae


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.SpectralStraightening
open InvariantsUniversality.InvariantChoice.PredictionChange (condExp_eventMark_bounds)

variable {Ω Y Z V J C : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace V] [Fintype V] [Nontrivial V] [MeasurableSingletonClass V]
  [AddCommGroup V] [Fintype J] [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]

def observedOffsetComponent {J : Type*} (ρ : Measure (Ω×NonzeroDigit V))
    (H : Ω→Y) (L : Y→J) (j : J) : Measure (Ω×NonzeroDigit V) :=
  let S := {p | L (H p.1)=j}
  (ρ S)⁻¹ • ρ.restrict S

omit [Nontrivial V] in
/-- Straighten on the actual normalized component restrictions.
Component labels are read solely from the original observation, and no
component-weight change or independence of the guessed posterior is used. -/
theorem physical_calibration_from_offset_components
    (H : Ω→Y) (O : Ω→Z) (X : ℕ→Ω→V)
    (hO : Measurable O) (hX : ∀ n,Measurable (X n))
    (ρv : Measure (NonzeroDigit V)) [IsProbabilityMeasure ρv]
    (hPosV : ∀ v,0<ρv {v}) (L : Y→C) (hL : Measurable L)
    (G : J→(Ω×NonzeroDigit V)≃ᵐ(Ω×NonzeroDigit V))
    (hProb : ∀ c,IsProbabilityMeasure (observedOffsetComponent (μ.prod ρv) H L c))
    (hMove : ∀ c j,let η:=observedOffsetComponent (μ.prod ρv) H L c
      MeasurePreserving (G j) η η)
    (K : ℝ) (hK : 0≤K)
    (hGap : ∀ c,ScalarSpectralGap (observedOffsetComponent (μ.prod ρv) H L c)
      (Finset.univ.image (fun j=>⇑(G j))) K)
    (hEdge : ∀ j,∀ᵐ p ∂μ.prod ρv,edgeTapeEnergy (offDigitScore μ O X) (G j) p<∞) :
    ∃ T : ℕ→Y→ℝ,(∀ n,Measurable (T n)) ∧ (∀ n y,T n y∈Icc 0 1) ∧
      ObservedShiftBudget μ (finiteDigitFiltration O X hO hX) X (fun n=>T n ∘ H) := by
  let ρ := μ.prod ρv
  let η := observedOffsetComponent ρ H L
  let S (c : C) := {p : Ω×NonzeroDigit V | L (H p.1)=c}
  have hCoeff (c : C) : (ρ (S c))⁻¹≠0 := ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  have hEqAE (c : C) : ae (η c)=ae (ρ.restrict (S c)) := Measure.ae_ennreal_smul_measure_eq (hCoeff c) _
  have one (c : C) : ∃ t : ℕ→ℝ,(∀ n,t n∈Icc 0 1) ∧
      ∀ᵐ w ∂η c,fullTapeEnergy (fun n=>offDigitScore μ O X n w) t<∞ := by
    let : IsProbabilityMeasure (η c) := hProb c
    apply straightening_from_physical_forward_equivs (η c) G (hMove c) K hK (hGap c)
      (offDigitScore μ O X) (offDigitScore_measurable O X hO hX) (offDigitScore_mem_Icc O X)
    intro j
    rw [hEqAE]
    exact (hEdge j).filter_mono (ae_mono Measure.restrict_le_self)
  choose t ht hT using one
  let T := fun n y=>t (L y) n
  have hM (n : ℕ) : Measurable (T n) := (measurable_of_countable (fun c : C=>t c n)).comp hL
  have hη (c : C) : ∀ᵐ p ∂ρ,p∈S c→
      fullTapeEnergy (fun n=>offDigitScore μ O X n p) (t c)<∞ := by
    have hh := hT c
    rw [hEqAE] at hh
    exact ae_imp_of_ae_restrict hh
  have hAll : ∀ᵐ p ∂ρ,fullTapeEnergy (fun n=>offDigitScore μ O X n p) (fun n=>T n (H p.1))<∞ := by
    filter_upwards [ae_all_iff.mpr hη] with p hp
    exact hp (L (H p.1)) rfl
  have hSlots := all_positive_slots_of_product_ae μ ρv hPosV
    (fun x v=>fullTapeEnergy (fun n=>offDigitScore μ O X n (x,v)) (fun n=>T n (H x))<∞) hAll
  have hBounds (n : ℕ) (i : V) : ∀ᵐ x ∂μ,
      digitPosterior μ (digitHistorySpace O X n) (X n) i x∈Icc 0 1 :=
    condExp_eventMark_bounds (μ:=μ) (digitHistory_measurable hO hX n).comap_le
      (hX n (measurableSet_singleton i))
  refine ⟨T,hM,fun n y=>ht (L y) n,?_⟩
  filter_upwards [hSlots,ae_all_iff.mpr (fun n=>ae_all_iff.mpr (hBounds n))] with x hx hb
  let r (n : ℕ) (i : V) := (digitPosterior μ (digitHistorySpace O X n) (X n) (X n x+i) x-T n (H x))^2
  have he (n : ℕ) (v : NonzeroDigit V) :
      (offDigitScore μ O X n (x,v)-T n (H x))^2=r n v.1 := by
    have hh := hb n (X n x+v.1)
    simp only [r,offDigitScore,max_eq_right hh.1,min_eq_right hh.2]
  have hq (v : NonzeroDigit V) : (∑' n,ENNReal.ofReal (r n v.1))<∞ := by
    have h := hx v
    unfold fullTapeEnergy at h
    simpa only [he] using h
  change (∑' n,ENNReal.ofReal (∑ i∈Finset.univ.erase (0:V),r n i))<∞
  have hSum (n : ℕ) : (∑ i∈Finset.univ.erase (0:V),r n i)=∑ i : NonzeroDigit V,r n i.1 := by
    have e : (Finset.univ.erase (0:V)).subtype (fun i=>i≠0)=
        (Finset.univ : Finset (NonzeroDigit V)) := by ext i; simp [i.2]
    rw [←e,Finset.sum_subtype_eq_sum_filter]
    have hFilt : ((Finset.univ.erase (0:V)).filter (fun i=>i≠0))=Finset.univ.erase 0 := by
      ext i; simp
    rw [hFilt]
  have hReal (n : ℕ) :
      ENNReal.ofReal (∑ i∈Finset.univ.erase (0:V),r n i)=
        ∑ v : NonzeroDigit V,ENNReal.ofReal (r n v.1) := by
    rw [hSum,ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)]
  simp_rw [hReal]
  rw [Summable.tsum_finsetSum (fun _ _=>ENNReal.summable)]
  exact ENNReal.sum_lt_top.mpr (fun i _=>hq i)

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physical_calibration_from_offset_components


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {Ω Y V : Type*} {m₀ : MeasurableSpace Ω}
  [MeasurableSpace Y] [MeasurableSpace V] [Fintype V] [MeasurableSingletonClass V]

/-- The actual staggered pair read retains exactly the earlier raw
digit history, including the initial offset, with no extra read. -/
theorem staggeredPair_physical_history (H : Ω→Y) (X : ℕ→Ω→V) (o n : ℕ) :
    digitHistorySpace (digitHistory H X o) (staggeredPair X o) n =
      digitHistorySpace H X (2*n+o) := by
  let f := digitHistory (digitHistory H X o) (staggeredPair X o) n
  let g := digitHistory H X (2*n+o)
  let front (p : Fin (2*n+o)→V) : Fin o→V := fun i=>p ⟨i.1,by omega⟩
  let pairs (p : Fin (2*n+o)→V) : Fin n→V×V := fun i=>
    (p ⟨2*i.1+o,by omega⟩,p ⟨2*i.1+o+1,by omega⟩)
  let back (b : (Fin o→V)×(Fin n→V×V)) (i : Fin (2*n+o)) : V :=
    if h : i.1<o then b.1 ⟨i.1,h⟩ else
      let j : Fin n := ⟨(i.1-o)/2,by omega⟩
      if (i.1-o)%2=0 then (b.2 j).1 else (b.2 j).2
  let R (p : Y×(Fin (2*n+o)→V)) := ((p.1,front p.2),pairs p.2)
  let L (p : (Y×(Fin o→V))×(Fin n→V×V)) := (p.1.1,back (p.1.2,p.2))
  have hR : Measurable R :=
    (measurable_fst.prodMk ((measurable_of_countable front).comp measurable_snd)).prodMk
      ((measurable_of_countable pairs).comp measurable_snd)
  have hL : Measurable L := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_of_countable back).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have e₁ : R ∘ g=f := rfl
  have e₂ : L ∘ f=g := by
    funext x
    apply Prod.ext
    · rfl
    funext i
    change back ((fun i=>X i.1 x),fun j=>staggeredPair X o j.1 x) i=X i.1 x
    unfold back
    by_cases hi : i.1<o
    · rw [dite_eq_left hi]
    · rw [dite_eq_right hi]
      by_cases hj : (i.1-o)%2=0
      · rw [ite_eq_left hj]
        change X (2*((i.1-o)/2)+o) x=X i.1 x
        have e : 2*((i.1-o)/2)+o=i.1 := by omega
        rw [e]
      · rw [ite_eq_right hj]
        change X (2*((i.1-o)/2)+o+1) x=X i.1 x
        have e : 2*((i.1-o)/2)+o+1=i.1 := by omega
        rw [e]
  apply le_antisymm
  · have h := hR.comp (Measurable.of_comap_le (f:=g) le_rfl)
    rw [e₁] at h
    exact h.comap_le
  · have h := hL.comp (Measurable.of_comap_le (f:=f) le_rfl)
    rw [e₂] at h
    exact h.comap_le

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.staggeredPair_physical_history


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.SpectralStraightening

variable {Ω Y Z V J C : Type*} {m₀ : MeasurableSpace Ω}
  [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace V] [Fintype V] [MeasurableSingletonClass V]
  [AddCommGroup V] [Fintype J] [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]

/-- The actual physical affine data used to calibrate one of the printed
digit systems. Here O is the history's observation (including its
optional finite prefix), while H is the common tagged observation from
which the component label must be read. No square budget is a field. -/
structure PhysicalDigitCalibrationInput
    (μ : Measure Ω) (H : Ω→Y) (O : Ω→Z) (X : ℕ→Ω→V) where
  directionLaw : Measure (NonzeroDigit V)
  directionProbability : IsProbabilityMeasure directionLaw
  directionPositive : ∀ v,0<directionLaw {v}
  move : J→Ω→Ω
  movePreserving : ∀ j,MeasurePreserving (move j) μ μ
  affine : ∀ j,AffineDigitReadback (μ:=μ) X (move j)
  lift : J→(Ω×NonzeroDigit V)≃ᵐ(Ω×NonzeroDigit V)
  exactLift : ∀ j z,lift j z = affineOffsetMap (move j) (affine j).linear z
  relation : Z→Z→Prop
  relationBorel : MeasurableSet {z : Z×Z | relation z.1 z.2}
  relationEquiv : Equivalence relation
  relationCountable : ∀ z,{w | relation z w}.Countable
  observationEquivalent : ∀ j,∀ᵐ x ∂μ,relation (O x) (O (move j x))
  recoverMoved : J→(Z×(ℕ→V))→Z
  recoverOriginal : J→(Z×(ℕ→V))→Z
  recoverMovedMeasurable : ∀ j,Measurable (recoverMoved j)
  recoverOriginalMeasurable : ∀ j,Measurable (recoverOriginal j)
  recoverMovedExact : ∀ j,∀ᵐ x ∂μ,O (move j x)=recoverMoved j (O x,fun n=>X n x)
  recoverOriginalExact : ∀ j,∀ᵐ x ∂μ,O x=recoverOriginal j (O (move j x),fun n=>X n x)
  component : Y→C
  componentMeasurable : Measurable component
  componentProbability : ∀ c,IsProbabilityMeasure (observedOffsetComponent (μ.prod directionLaw) H component c)
  componentPreserving : ∀ c j,let η := observedOffsetComponent (μ.prod directionLaw) H component c
    MeasurePreserving (lift j) η η
  gapBound : ℝ
  gapNonnegative : 0≤gapBound
  componentGap : ∀ c,ScalarSpectralGap (observedOffsetComponent (μ.prod directionLaw) H component c)
    (Finset.univ.image (fun j=>⇑(lift j))) gapBound

theorem PhysicalDigitCalibrationInput.produces_observed_shift_budget
    {μ : Measure Ω} [IsProbabilityMeasure μ] [StandardBorelSpace Z]
    {H : Ω→Y} {O : Ω→Z} {X : ℕ→Ω→V}
    (P : PhysicalDigitCalibrationInput (J:=J) (C:=C) μ H O X)
    (hO : Measurable O) (hX : ∀ n,Measurable (X n)) :
    ∃ T : ℕ→Y→ℝ,(∀ n,Measurable (T n)) ∧ (∀ n y,T n y∈Icc 0 1) ∧
      ObservedShiftBudget μ (finiteDigitFiltration O X hO hX) X (fun n=>T n ∘ H) := by
  let : IsProbabilityMeasure P.directionLaw := P.directionProbability
  refine physical_calibration_from_offset_components H O X hO hX P.directionLaw
    P.directionPositive P.component P.componentMeasurable P.lift P.componentProbability
    P.componentPreserving P.gapBound P.gapNonnegative P.componentGap ?_
  intro j
  have hMove : Measurable (O ∘ P.move j) := hO.comp (P.movePreserving j).measurable
  have hChange := physical_prediction_change_same_history (μ:=μ)
    O (O ∘ P.move j) X hO hMove hX P.relation P.relationBorel
    P.relationEquiv P.relationCountable (P.observationEquivalent j)
    (P.recoverMoved j) (P.recoverOriginal j) (P.recoverMovedMeasurable j) (P.recoverOriginalMeasurable j)
    (P.recoverMovedExact j) (P.recoverOriginalExact j)
  have he : ⇑(P.lift j)=affineOffsetMap (P.move j) (P.affine j).linear := funext (P.exactLift j)
  rw [he]
  exact physical_off_digit_edge_energy O X hO hX (P.movePreserving j) (P.affine j) P.directionLaw hChange

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.PhysicalDigitCalibrationInput.produces_observed_shift_budget


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {Ω Y V I J₀ J₁ J₂ C₀ C₁ C₂ : Type*} {m₀ : MeasurableSpace Ω}
  [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace V] [Fintype V]
  [MeasurableSingletonClass V] [AddCommGroup V] [Nontrivial V] [Countable I]
  [Fintype J₀] [Fintype J₁] [Fintype J₂]
  [Fintype C₀] [MeasurableSpace C₀] [MeasurableSingletonClass C₀]
  [Fintype C₁] [MeasurableSpace C₁] [MeasurableSingletonClass C₁]
  [Fintype C₂] [MeasurableSpace C₂] [MeasurableSingletonClass C₂]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The complete physical digit-to-observable fiber argument, once the
three native affine readbacks, recovery and physical component gaps
are supplied. No imposed square budget or likelihood is an input. -/
theorem finite_slice_three_affine_systems_atom_or_countable_records
    (H : Ω→Y) (X : ℕ→Ω→V)
    (hH : Measurable H) (hX : ∀ n,Measurable (X n))
    (P₀ : PhysicalDigitCalibrationInput (J:=J₀) (C:=C₀) μ H H X)
    (P₁ : PhysicalDigitCalibrationInput (J:=J₁) (C:=C₁) μ H
      (digitHistory H X 0) (staggeredPair X 0))
    (P₂ : PhysicalDigitCalibrationInput (J:=J₂) (C:=C₂) μ H
      (digitHistory H X 1) (staggeredPair X 1))
    (outputs : I→(ℕ→V)→Y) (hOutputs : ∀ i,Measurable (outputs i))
    (hFull : ∀ᵐ x ∂μ,∃ i,H x=outputs i (fun n=>X n x)) :
    ∃ Good : Set Ω,MeasurableSet Good ∧ μ Goodᶜ=0 ∧
      ∀ y,(μ.map H) {y}=0→
        (((fun x n=>X n x) : Ω→ℕ→V) '' (Good∩H⁻¹'{y})).Countable := by
  have hPair (o n : ℕ) : Measurable (staggeredPair X o n) :=
    (hX (2*n+o)).prodMk (hX (2*n+o+1))
  obtain ⟨T₀,hT₀,hP₀,hS₀⟩:=P₀.produces_observed_shift_budget hH hX
  obtain ⟨T₁,hT₁,hP₁,hS₁⟩:=P₁.produces_observed_shift_budget
    (digitHistory_measurable hH hX 0) (hPair 0)
  obtain ⟨T₂,hT₂,hP₂,hS₂⟩:=P₂.produces_observed_shift_budget
    (digitHistory_measurable hH hX 1) (hPair 1)
  let F := finiteDigitFiltration H X hH hX
  have e (o : ℕ) (n : ℕ) :
      (finiteDigitFiltration (digitHistory H X o) (staggeredPair X o)
        (digitHistory_measurable hH hX o) (hPair o) n : MeasurableSpace Ω) =
      staggeredFiltration F o n := staggeredPair_physical_history H X o n
  have hS₁' : ObservedShiftBudget μ (staggeredFiltration F 0)
      (staggeredPair X 0) (fun n=>T₁ n ∘ H) := by
    unfold ObservedShiftBudget at hS₁ ⊢
    simp_rw [e] at hS₁
    exact hS₁
  have hS₂' : ObservedShiftBudget μ (staggeredFiltration F 1)
      (staggeredPair X 1) (fun n=>T₂ n ∘ H) := by
    unfold ObservedShiftBudget at hS₂ ⊢
    simp_rw [e] at hS₂
    exact hS₂
  exact finite_slice_observable_atoms_or_countable_records H X hH hX T₀ T₁ T₂ hT₀ hT₁ hT₂
    (fun n=>ae_of_all μ (fun x=>hP₀ n (H x)))
    (fun n=>ae_of_all μ (fun x=>hP₁ n (H x)))
    (fun n=>ae_of_all μ (fun x=>hP₂ n (H x)))
    hS₀ hS₁' hS₂' outputs hOutputs hFull

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_slice_three_affine_systems_atom_or_countable_records


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap

def dyadicHighDigit (n : ℕ) (x : ZMod (2^(n+1))) : ZMod 2 := (x.val / (2^n) : ℕ)

def dyadicHighEmbed (n : ℕ) (d : ZMod 2) : ZMod (2^(n+1)) :=
  ((2^n : ℕ) : ZMod (2^(n+1))) * (d.val : ℕ)

theorem dyadicHighDigit_div_lt (n : ℕ) (x : ZMod (2^(n+1))) : x.val/(2^n)<2 := by
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0<(2:ℕ)^n)).2
  simpa [pow_succ,mul_comm] using ZMod.val_lt x

theorem dyadicHighDigit_reconstruct (n : ℕ) (x : ZMod (2^(n+1))) :
    x = ((dyadicReduce (Nat.le_succ n) x).val : ℕ) + dyadicHighEmbed n (dyadicHighDigit n x) := by
  rw [dyadicHighEmbed,dyadicHighDigit,ZMod.val_natCast,Nat.mod_eq_of_lt (dyadicHighDigit_div_lt n x),
    dyadicReduce_val]
  rw [←Nat.cast_mul,←Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]

theorem dyadicHighEmbed_add (n : ℕ) (d e : ZMod 2) :
    dyadicHighEmbed n (d+e)=dyadicHighEmbed n d+dyadicHighEmbed n e := by
  have h (u : ZMod 2) : u=0∨u=1 := by
    have hv := ZMod.val_lt u
    have hv' : u.val=0∨u.val=1 := by omega
    rcases hv' with h|h
    · left; exact ZMod.val_injective 2 (by simpa using h)
    · right; exact ZMod.val_injective 2 (h.trans (show (1:ZMod 2).val=1 by decide).symm)
  rcases h d with rfl|rfl <;> rcases h e with rfl|rfl
  · simp [dyadicHighEmbed]
  · simp [dyadicHighEmbed]
  · simp [dyadicHighEmbed]
  · have h2 : (1:ZMod 2)+1=0 := by decide
    rw [h2]
    simp only [dyadicHighEmbed,ZMod.val_zero,Nat.cast_zero,mul_zero,ZMod.val_one,
      Nat.cast_one,mul_one,←Nat.cast_add,←Nat.mul_two,←pow_succ,ZMod.natCast_self]

theorem dyadicHighDigit_low_add (n a : ℕ) (ha : a<2^n) (d : ZMod 2) :
    dyadicHighDigit n ((a:ZMod (2^(n+1)))+dyadicHighEmbed n d)=d := by
  have hd := ZMod.val_lt d
  have hk : 0<(2:ℕ)^n := by positivity
  have hval : a+2^n*d.val<2^(n+1) := by
    rw [pow_succ]
    exact (Nat.add_lt_add_of_lt_of_le ha (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ hd))).trans_eq
      (by rw [Nat.mul_two]; simp)
  unfold dyadicHighDigit dyadicHighEmbed
  rw [←Nat.cast_mul,←Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt hval,
    Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt ha,zero_add,ZMod.natCast_zmod_val]

theorem dyadicHighDigit_add_embed (n : ℕ) (x : ZMod (2^(n+1))) (d : ZMod 2) :
    dyadicHighDigit n (x+dyadicHighEmbed n d)=dyadicHighDigit n x+d := by
  have h := dyadicHighDigit_reconstruct n x
  have hex : x+dyadicHighEmbed n d =
      ((dyadicReduce (Nat.le_succ n) x).val : ℕ)+dyadicHighEmbed n (dyadicHighDigit n x+d) := by
    rw [dyadicHighEmbed_add,←add_assoc,←h]
  rw [hex,dyadicHighDigit_low_add n _ (ZMod.val_lt _)]

def boolBinaryDigit (b : Bool) : ZMod 2 := b.toNat

theorem dyadicHighDigit_residue (n : ℕ) (b : ℕ→Bool) :
    dyadicHighDigit n (dyadicResidue b (n+1))=boolBinaryDigit (b n) := by
  let x := dyadicResidue b (n+1)
  have h := dyadicResidue_bit b (n+1) n
  have hq := dyadicHighDigit_div_lt n x
  have hbit : x.val.testBit n=b n := by simpa using h
  have hb (v : ℕ) : v.testBit n = (v / 2^n).testBit 0 := by
    rw [←Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_zero]
  rw [hb] at hbit
  change (x.val / 2^n : ℕ)=boolBinaryDigit (b n)
  have qr : x.val / 2^n=0∨x.val / 2^n=1 := by
    generalize x.val / 2^n = w at *
    omega
  rcases qr with qr|qr <;> rw [qr] at hbit ⊢ <;> simp_all [boolBinaryDigit]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.dyadicHighDigit_add_embed
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.dyadicHighDigit_residue

open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap

theorem binaryDigit_zero_or_one (u : ZMod 2) : u=0∨u=1 := by
  have hv := ZMod.val_lt u
  have hv' : u.val=0∨u.val=1 := by omega
  rcases hv' with h|h
  · left; exact ZMod.val_injective 2 (by simpa using h)
  · right; exact ZMod.val_injective 2 (h.trans (show (1:ZMod 2).val=1 by decide).symm)

theorem dyadicHighEmbed_neg_eq_self (n : ℕ) (d : ZMod 2) :
    -dyadicHighEmbed n d=dyadicHighEmbed n d := by
  have hd : d+d=0 := by
    rcases binaryDigit_zero_or_one d with rfl|rfl
    · simp
    · decide
  have hh : dyadicHighEmbed n d+dyadicHighEmbed n d=0 := by
    rw [←dyadicHighEmbed_add,hd]
    simp [dyadicHighEmbed]
  exact (eq_neg_of_add_eq_zero_left hh).symm

def binaryVectorLinear {I P : Type*} : DyadicMoveIndex I P→(I→ZMod 2)≃+(I→ZMod 2)
  | .inl _ => AddEquiv.refl _
  | .inr (.inl _) => AddEquiv.refl _
  | .inr (.inr (⟨ij,hij⟩,_)) =>
    { toEquiv := frequencyShearEquiv hij 1
      map_add' := by
        intro a b
        funext i
        unfold frequencyShearEquiv
        dsimp only [Equiv.coe_fn_mk]
        simp only [Pi.add_apply,frequencyShear]
        by_cases h : i=ij.2
        · simp only [ite_eq_left h,one_mul]
          ac_rfl
        · simp [h] }

theorem quotient_move_high_embed_difference {I P : Type*}
    (j : DyadicMoveIndex I P) (n : ℕ) (x : I→ZMod (2^(n+1))) (d : I→ZMod 2) :
    dyadicQuotientMove (N:=2^(n+1)) j (x+fun i=>dyadicHighEmbed n (d i)) =
      dyadicQuotientMove (N:=2^(n+1)) j x + fun i=>dyadicHighEmbed n (binaryVectorLinear j d i) := by
  rcases j with p|((i|s))
  · rfl
  · rcases i with ⟨i,b⟩
    change (x+(fun i=>dyadicHighEmbed n (d i)))+_ =
      (x+_)+(fun i=>dyadicHighEmbed n (d i))
    ac_rfl
  · rcases s with ⟨⟨⟨i,j⟩,hij⟩,b⟩
    funext m
    change frequencyShear i j (if b then 1 else -1) (x+fun i=>dyadicHighEmbed n (d i)) m =
      frequencyShear i j (if b then 1 else -1) x m +
        dyadicHighEmbed n (frequencyShear i j 1 d m)
    by_cases hm : m=j
    · rw [frequencyShear,frequencyShear,frequencyShear]
      simp only [hm,ite_eq_left,Pi.add_apply,one_mul,dyadicHighEmbed_add]
      have hsign : (if b then (1:ZMod (2^(n+1))) else -1)*dyadicHighEmbed n (d i)=
          dyadicHighEmbed n (d i) := by cases b <;> simp [dyadicHighEmbed_neg_eq_self]
      rw [mul_add,hsign]
      ac_rfl
    · simp [frequencyShear,hm]

theorem quotient_move_high_digit_carry {I P : Type*}
    (j : DyadicMoveIndex I P) (n : ℕ) (x : I→ZMod (2^(n+1))) :
    (fun i=>dyadicHighDigit n (dyadicQuotientMove (N:=2^(n+1)) j x i)) =
      binaryVectorLinear j (fun i=>dyadicHighDigit n (x i))+
        fun i=>dyadicHighDigit n (dyadicQuotientMove (N:=2^(n+1)) j
          (fun i=>(dyadicReduce (Nat.le_succ n) (x i)).val) i) := by
  let a : I→ZMod (2^(n+1)) := fun i=>(dyadicReduce (Nat.le_succ n) (x i)).val
  let d : I→ZMod 2 := fun i=>dyadicHighDigit n (x i)
  have h : x=a+fun i=>dyadicHighEmbed n (d i) :=
    funext (fun i=>dyadicHighDigit_reconstruct n (x i))
  have h' := quotient_move_high_embed_difference j n a d
  rw [←h] at h'
  funext i
  change dyadicHighDigit n (dyadicQuotientMove (N:=2^(n+1)) j x i) =
    binaryVectorLinear j d i+dyadicHighDigit n (dyadicQuotientMove (N:=2^(n+1)) j a i)
  rw [h']
  change dyadicHighDigit n (dyadicQuotientMove (N:=2^(n+1)) j a i+
    dyadicHighEmbed n (binaryVectorLinear j d i)) = _
  rw [dyadicHighDigit_add_embed,add_comm]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.quotient_move_high_digit_carry

open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.JPCube (Cantor)

theorem boolBinaryDigit_injective : Function.Injective boolBinaryDigit := by
  intro a b h
  have hd : boolBinaryDigit false≠boolBinaryDigit true := by decide
  cases a <;> cases b
  · rfl
  · exact (hd h).elim
  · exact (hd h.symm).elim
  · rfl

theorem boolBinaryDigit_decide_one (d : ZMod 2) : boolBinaryDigit (decide (d=1))=d := by
  rcases binaryDigit_zero_or_one d with rfl|rfl <;> decide

def actualDyadicDigit {I : Type*} (b : I→Cantor) (n : ℕ) : I→ZMod 2 :=
  fun i=>boolBinaryDigit (b i n)

theorem measurable_actualDyadicDigit {I : Type*} (n : ℕ) :
    Measurable (fun b : I→Cantor=>actualDyadicDigit b n) :=
  Measurable.of_eval (fun i=>(measurable_of_countable boolBinaryDigit).comp
    ((measurable_pi_apply n).comp (measurable_pi_apply i)))

def actualDyadicPrefixResidue {I : Type*} (n : ℕ) : (Fin n→I→ZMod 2)≃(I→ZMod (2^n)) where
  toFun x i := dyadicResidue (fun k=>if h : k<n then decide (x ⟨k,h⟩ i=1) else false) n
  invFun r k i := boolBinaryDigit ((r i).val.testBit k.1)
  left_inv x := by
    funext k i
    dsimp only
    rw [dyadicResidue_bit]
    simp only [k.2,decide_true,dite_eq_left]
    exact boolBinaryDigit_decide_one _
  right_inv r := by
    funext i
    apply ZMod.val_injective (2^n)
    apply Nat.eq_of_testBit_eq
    intro k
    rw [dyadicResidue_bit]
    by_cases h : k<n
    · simp only [h,decide_true,dite_eq_left]
      have h' (b : Bool) : decide (boolBinaryDigit b=1)=b := by cases b <;> decide
      exact h' _
    · have hp := Nat.testBit_mod_two_pow (r i).val n k
      have hp' : (r i).val.testBit k=false := by
        simpa [Nat.mod_eq_of_lt (ZMod.val_lt _),h] using hp
      simp [h,hp']

theorem actualDyadicPrefixResidue_reads {I : Type*} (b : I→Cantor) (n : ℕ) :
    actualDyadicPrefixResidue n (fun i=>actualDyadicDigit b i.1)=dyadicVectorResidue n b := by
  funext i
  apply (dyadicResidue_eq_iff_prefix _ _ n).mpr
  intro j hj
  change (if h : j<n then decide (boolBinaryDigit (b i j)=1) else false)=b i j
  rw [dite_eq_left hj]
  cases b i j <;> decide

def actualDyadicTailMove {I P : Type*} [Fintype I] (j : DyadicMoveIndex I P) : (I→Cantor)≃ᵐ(I→Cantor) :=
  actualDyadicMeasurableEquiv (fun n=>dyadicQuotientMove (N:=2^n) j)
    (compatibleDyadicQuotient j)

theorem actualDyadicTailMove_read {I P : Type*} [Fintype I] (j : DyadicMoveIndex I P) (n : ℕ)
    (b : I→Cantor) :
    dyadicVectorResidue n (actualDyadicTailMove j b)=
      dyadicQuotientMove (N:=2^n) j (dyadicVectorResidue n b) :=
  dyadicLift_residue _ (compatibleDyadicQuotient j) b n

def actualDyadicPrefixMove {I P : Type*} [Fintype I] (j : DyadicMoveIndex I P) (n : ℕ) :
    (Fin n→I→ZMod 2)≃ᵐ(Fin n→I→ZMod 2) :=
  let e := ((actualDyadicPrefixResidue n).trans (dyadicQuotientMove (N:=2^n) j)).trans
    (actualDyadicPrefixResidue n).symm
  ⟨e,measurable_of_countable e,measurable_of_countable e.symm⟩

theorem actualDyadicTailMove_prefix {I P : Type*} [Fintype I] (j : DyadicMoveIndex I P) (n : ℕ)
    (b : I→Cantor) :
    (fun i : Fin n=>actualDyadicDigit (actualDyadicTailMove j b) i.1)=
      actualDyadicPrefixMove j n (fun i=>actualDyadicDigit b i.1) := by
  apply (actualDyadicPrefixResidue n).injective
  rw [actualDyadicPrefixResidue_reads,actualDyadicTailMove_read]
  change _=actualDyadicPrefixResidue n ((actualDyadicPrefixResidue n).symm
    (dyadicQuotientMove (N:=2^n) j (actualDyadicPrefixResidue n (fun i=>actualDyadicDigit b i.1))))
  rw [Equiv.apply_symm_apply,actualDyadicPrefixResidue_reads]

def actualDyadicCarry {I P : Type*} (j : DyadicMoveIndex I P) (n : ℕ)
    (p : Fin n→I→ZMod 2) : I→ZMod 2 :=
  fun i=>dyadicHighDigit n (dyadicQuotientMove (N:=2^(n+1)) j
    (fun l=>(actualDyadicPrefixResidue n p l).val) i)

theorem actualDyadicTailMove_carry {I P : Type*} [Fintype I] (j : DyadicMoveIndex I P) (n : ℕ)
    (b : I→Cantor) :
    actualDyadicDigit (actualDyadicTailMove j b) n=
      binaryVectorLinear j (actualDyadicDigit b n)+
        actualDyadicCarry j n (fun i=>actualDyadicDigit b i.1) := by
  have high (x : I→Cantor) : (fun i=>dyadicHighDigit n (dyadicVectorResidue (n+1) x i))=
      actualDyadicDigit x n := funext (fun i=>dyadicHighDigit_residue n (x i))
  have e := quotient_move_high_digit_carry j n (dyadicVectorResidue (n+1) b)
  rw [←actualDyadicTailMove_read,high,high] at e
  rw [e]
  congr 1
  funext i
  unfold actualDyadicCarry
  rw [actualDyadicPrefixResidue_reads]
  have h : (fun l : I=>((dyadicReduce (Nat.le_succ n) (dyadicVectorResidue (n+1) b l)).val :
      ZMod (2^(n+1)))) = (fun l : I=>((dyadicVectorResidue n b l).val : ZMod (2^(n+1)))) := by
    funext l
    exact congrArg (fun w : ZMod (2^n)=>(w.val : ZMod (2^(n+1))))
      (dyadicResidue_coherent (b l) (Nat.le_succ n))
  rw [h]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.actualDyadicTailMove_prefix
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.actualDyadicTailMove_carry

open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.JPCube (Cantor)

def binaryDigitEquiv : Bool≃ZMod 2 where
  toFun := boolBinaryDigit
  invFun d := decide (d=1)
  left_inv b := by cases b <;> decide
  right_inv := boolBinaryDigit_decide_one

abbrev NativeInitial (o : ℕ) (I : Type*) := Fin o→I→ZMod 2

def nativeDigitReblock {I : Type*} (o n : ℕ) :
    (Fin (2*n+o)→I→ZMod 2)≃(NativeInitial o I×(Fin n→(I×Bool)→ZMod 2)) where
  toFun x :=
    (fun j i=>x ⟨j.1,by omega⟩ i,
      fun j i=>x ⟨2*j.1+o+i.2.toNat,by
        have h : i.2.toNat≤1 := by cases i.2 <;> decide
        omega⟩ i.1)
  invFun x j i :=
    if h : j.1<o then x.1 ⟨j.1,h⟩ i else
      x.2 ⟨(j.1-o)/2,by omega⟩ (i,decide ((j.1-o)%2=1))
  left_inv x := by
    funext j i
    dsimp only
    by_cases h : j.1<o
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      congr 1
      apply Fin.ext
      by_cases he : (j.1-o)%2=1
      · simp only [he,decide_true,Bool.toNat_true]
        omega
      · simp only [he,decide_false,Bool.toNat_false]
        omega
  right_inv x := by
    apply Prod.ext
    · funext j i
      dsimp only
      rw [dite_eq_left j.2]
    · funext j i
      dsimp only
      have h : ¬2*j.1+o+i.2.toNat<o := by omega
      rw [dite_eq_right h]
      have hk (b : Bool) : (2*j.1+o+b.toNat-o)/2=j.1 ∧
          decide ((2*j.1+o+b.toNat-o)%2=1)=b := by
        cases b
        · simp only [Bool.toNat_false]
          exact ⟨by omega, decide_eq_false (by omega)⟩
        · simp only [Bool.toNat_true]
          exact ⟨by omega, decide_eq_true (by omega)⟩
      have he : (⟨(2*j.1+o+i.2.toNat-o)/2,by
          have hb : i.2.toNat≤1 := by cases i.2 <;> decide
          omega⟩ : Fin n)=j := Fin.ext (hk i.2).1
      rw [he,(hk i.2).2]

def nativeTapeReblock {I : Type*} [Fintype I] (o : ℕ) :
    (I→Cantor)≃ᵐ(NativeInitial o I×(I×Bool→Cantor)) where
  toEquiv :=
    { toFun := fun x=>
        ((fun j i=>boolBinaryDigit (x i j.1)),fun i n=>x i.1 (2*n+o+i.2.toNat))
      invFun := fun x i n=>if h : n<o then binaryDigitEquiv.symm (x.1 ⟨n,h⟩ i) else
        x.2 (i,decide ((n-o)%2=1)) ((n-o)/2)
      left_inv := by
        intro x
        funext i n
        dsimp only
        by_cases h : n<o
        · rw [dite_eq_left h]
          exact binaryDigitEquiv.symm_apply_apply (x i n)
        · rw [dite_eq_right h]
          congr 1
          by_cases he : (n-o)%2=1
          · simp only [he,decide_true,Bool.toNat_true]
            omega
          · simp only [he,decide_false,Bool.toNat_false]
            omega
      right_inv := by
        intro x
        apply Prod.ext
        · funext j i
          dsimp only
          rw [dite_eq_left j.2]
          exact binaryDigitEquiv.apply_symm_apply (x.1 j i)
        · funext i n
          dsimp only
          have h : ¬ 2*n+o+i.2.toNat<o := by omega
          rw [dite_eq_right h]
          have h₁ (b : Bool) : (2*n+o+b.toNat-o)/2=n := by
            cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
          have h₂ (b : Bool) : decide ((2*n+o+b.toNat-o)%2=1)=b := by
            cases b <;> simp only [Bool.toNat_false,Bool.toNat_true]
            · exact decide_eq_false (by omega)
            · exact decide_eq_true (by omega)
          rw [h₁,h₂]
          }
  measurable_toFun := by
    apply Measurable.prodMk
    · exact Measurable.of_eval (fun j=>Measurable.of_eval (fun i=>
        (measurable_of_countable boolBinaryDigit).comp
          ((measurable_pi_apply j.1).comp (measurable_pi_apply i))))
    · exact Measurable.of_eval (fun j=>Measurable.of_eval (fun n=>
        (measurable_pi_apply (2*n+o+j.2.toNat)).comp (measurable_pi_apply j.1)))
  measurable_invFun := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro n
    change Measurable (fun x : NativeInitial o I×(I×Bool→Cantor)=>
      if h : n<o then binaryDigitEquiv.symm (x.1 ⟨n,h⟩ i) else
        x.2 (i,decide ((n-o)%2=1)) ((n-o)/2))
    by_cases h : n<o
    · have he : (fun x : NativeInitial o I×(I×Bool→Cantor)=>
          if h : n<o then binaryDigitEquiv.symm (x.1 ⟨n,h⟩ i) else
            x.2 (i,decide ((n-o)%2=1)) ((n-o)/2)) =
          fun x=>binaryDigitEquiv.symm (x.1 ⟨n,h⟩ i) := funext (fun _=>dite_eq_left h)
      rw [he]
      exact (measurable_of_countable binaryDigitEquiv.symm).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply (⟨n,h⟩ : Fin o)).comp measurable_fst))
    · have he : (fun x : NativeInitial o I×(I×Bool→Cantor)=>
          if h : n<o then binaryDigitEquiv.symm (x.1 ⟨n,h⟩ i) else
            x.2 (i,decide ((n-o)%2=1)) ((n-o)/2)) =
          fun x=>x.2 (i,decide ((n-o)%2=1)) ((n-o)/2) := funext (fun _=>dite_eq_right h)
      rw [he]
      exact (measurable_pi_apply ((n-o)/2)).comp
        ((measurable_pi_apply (i,decide ((n-o)%2=1))).comp measurable_snd)

def nativeFiniteReblock {I : Type*} (o n : ℕ) :
    (I→ZMod (2^(2*n+o)))≃(NativeInitial o I×((I×Bool)→ZMod (2^n))) :=
  ((actualDyadicPrefixResidue (2*n+o)).symm.trans (nativeDigitReblock o n)).trans
    ((Equiv.refl (NativeInitial o I)).prodCongr (actualDyadicPrefixResidue n))

theorem nativeTapeReblock_finite_read {I : Type*} [Fintype I] (o n : ℕ) (x : I→Cantor) :
    dyadicRead n (nativeTapeReblock o x)=nativeFiniteReblock o n (dyadicVectorResidue (2*n+o) x) := by
  rw [←actualDyadicPrefixResidue_reads x (2*n+o)]
  change _ = ((Equiv.refl (NativeInitial o I)).prodCongr (actualDyadicPrefixResidue n))
    (nativeDigitReblock o n ((actualDyadicPrefixResidue (2*n+o)).symm
      (actualDyadicPrefixResidue (2*n+o) (fun i=>actualDyadicDigit x i.1))))
  rw [Equiv.symm_apply_apply]
  apply Prod.ext
  · rfl
  · change dyadicVectorResidue n (nativeTapeReblock o x).2 =
      actualDyadicPrefixResidue n (fun j i=>boolBinaryDigit (x i.1 (2*j.1+o+i.2.toNat)))
    rw [←actualDyadicPrefixResidue_reads (nativeTapeReblock o x).2 n]
    rfl

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativeTapeReblock_finite_read


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.JPCube (Cantor)

theorem finiteUniform_cross_equiv {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty B] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] (e : A≃B) :
    (finiteUniform A).map e=finiteUniform B := by
  let : Nonempty A := (inferInstance : Nonempty B).map e.symm
  let : IsProbabilityMeasure ((finiteUniform A).map e) := ⟨by
    rw [Measure.map_apply (measurable_of_countable e) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  apply equal_singleton_law_iff_finiteUniform
  intro x y
  have he (b : B) : e⁻¹'{b}={e.symm b} := by
    ext a
    change e a=b ↔ a=e.symm b
    rw [←e.apply_symm_apply b, e.injective.eq_iff]
    simp
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton x),
    Measure.map_apply (measurable_of_countable e) (measurableSet_singleton y),
    he,he,finiteUniform_singleton,finiteUniform_singleton]

set_option maxHeartbeats 700000 in
theorem nativeTapeReblock_preserves_fair_product {I : Type*} [Fintype I] (o : ℕ) :
    MeasurePreserving (nativeTapeReblock (I:=I) o)
      (dyadicVectorHaar I) (dyadicOuterLaw (NativeInitial o I) (I×Bool)) := by
  let e := nativeTapeReblock (I:=I) o
  refine ⟨e.measurable,?_⟩
  apply dyadicOuterLaw_ext_by_reads (A:=NativeInitial o I) (I:=I×Bool)
  intro n
  let R := dyadicRead (A:=NativeInitial o I) (I:=I×Bool) n
  let Q := dyadicVectorResidue (I:=I) (2*n+o)
  let E := nativeFiniteReblock (I:=I) o n
  have h : R ∘ e = E ∘ Q := funext (nativeTapeReblock_finite_read (I:=I) o n)
  have hR : Measurable R := dyadicRead_measurable n
  have hQ : Measurable Q := dyadicVectorResidue_measurable (2*n+o)
  have hE : Measurable E := measurable_of_countable E
  let : DecidableEq (I×Bool) := Classical.decEq _
  have hTarget :
      (dyadicOuterLaw (NativeInitial o I) (I×Bool)).map R =
        finiteUniform (NativeInitial o I×((I×Bool)→ZMod (2^n))) :=
    dyadicOuterLaw_read_uniform (A:=NativeInitial o I) (I:=I×Bool) n
  change ((dyadicVectorHaar I).map e).map R =
    (dyadicOuterLaw (NativeInitial o I) (I×Bool)).map R
  rw [Measure.map_map hR e.measurable, h, ← Measure.map_map hE hQ]
  have hUniform : (dyadicVectorHaar I).map Q = finiteUniform (I→ZMod (2^(2*n+o))) :=
    dyadicVectorHaar_uniform (I:=I) (2*n+o)
  rw [hUniform, finiteUniform_cross_equiv E, hTarget]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativeTapeReblock_preserves_fair_product


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.JPCube (Cantor)

/-- The actual coordinate pairing, respecting the binary group laws. -/
def nativePairAlphabet (I : Type*) :
    ((I×Bool)→ZMod 2)≃+((I→ZMod 2)×(I→ZMod 2)) where
  toFun x := (fun i=>x (i,false),fun i=>x (i,true))
  invFun p a := if a.2 then p.2 a.1 else p.1 a.1
  left_inv x := by
    funext a
    rcases a with ⟨i,b⟩
    cases b <;> rfl
  right_inv p := by
    cases p
    rfl
  map_add' _ _ := rfl

theorem nativePairAlphabet_actual_reblock {I : Type*} [Fintype I]
    (o n : ℕ) (x : I→Cantor) :
    nativePairAlphabet I (actualDyadicDigit (nativeTapeReblock o x).2 n) =
      (actualDyadicDigit x (2*n+o),actualDyadicDigit x (2*n+o+1)) := by
  apply Prod.ext
  · funext i
    rfl
  · funext i
    rfl

theorem nativeInitial_actual_reblock {I : Type*} [Fintype I]
    (o : ℕ) (x : I→Cantor) (i : Fin o) :
    (nativeTapeReblock o x).1 i=actualDyadicDigit x i.1 := rfl

/-- Reblocking conjugates the physical state without resampling or
changing its original independent finite roster slot. -/
def nativeTaggedTapeReblock {I K : Type*} [Fintype I] [MeasurableSpace K] (o : ℕ) :
    ((I→Cantor)×K)≃ᵐ((NativeInitial o I×(I×Bool→Cantor))×K) :=
  (nativeTapeReblock o).prodCongr (MeasurableEquiv.refl K)

theorem nativeTaggedTapeReblock_preserves_fair_product {I K : Type*}
    [Fintype I] [Fintype K] [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K] (o : ℕ) :
    MeasurePreserving (nativeTaggedTapeReblock (I:=I) (K:=K) o)
      ((dyadicVectorHaar I).prod (finiteUniform K))
      ((dyadicOuterLaw (NativeInitial o I) (I×Bool)).prod (finiteUniform K)) := by
  let e := nativeTapeReblock (I:=I) o
  have he := nativeTapeReblock_preserves_fair_product (I:=I) o
  refine ⟨(nativeTaggedTapeReblock o).measurable,?_⟩
  change ((dyadicVectorHaar I).prod (finiteUniform K)).map (Prod.map e id)=_
  rw [←Measure.map_prod_map _ _ e.measurable measurable_id,he.map_eq,Measure.map_id]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativePairAlphabet_actual_reblock
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativeInitial_actual_reblock
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativeTaggedTapeReblock_preserves_fair_product


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.JPCube (Cantor)

/-- Reading all actual binary coordinates is a Borel equivalence, so
a raw tape is recovered from its realized sequence, not from a code
for a probability law. -/
def nativeAllDigits (I : Type*) : (I→Cantor)≃ᵐ(ℕ→I→ZMod 2) where
  toEquiv := {
    toFun := actualDyadicDigit
    invFun := fun f i n=>binaryDigitEquiv.symm (f n i)
    left_inv := fun x=>funext (fun i=>funext (fun n=>binaryDigitEquiv.symm_apply_apply (x i n)))
    right_inv := fun f=>funext (fun n=>funext (fun i=>binaryDigitEquiv.apply_symm_apply (f n i))) }
  measurable_toFun := Measurable.of_eval measurable_actualDyadicDigit
  measurable_invFun := Measurable.of_eval (fun i=>Measurable.of_eval (fun n=>
    (measurable_of_countable binaryDigitEquiv.symm).comp
      ((measurable_pi_apply i).comp (measurable_pi_apply n))))

/-- Pair or singleton histories read their exact start before the tail. -/
def nativeInputAllDigits (B I : Type*) [MeasurableSpace B] :
    (B×(I→Cantor))≃ᵐ(B×(ℕ→I→ZMod 2)) :=
  (MeasurableEquiv.refl B).prodCongr (nativeAllDigits I)

theorem nativeInputAllDigits_roundtrip (B I : Type*) [MeasurableSpace B] :
    Function.LeftInverse (nativeInputAllDigits B I).symm (nativeInputAllDigits B I) :=
  (nativeInputAllDigits B I).symm_apply_apply

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativeAllDigits
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativeInputAllDigits_roundtrip


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.PredictionChange

variable {A B Y W V : Type*}
  [mA : MeasurableSpace A] [mB : MeasurableSpace B] [MeasurableSpace Y]
  [MeasurableSpace W] [MeasurableSpace V] [Fintype W] [Fintype V]
  [MeasurableSingletonClass W] [MeasurableSingletonClass V] [AddCommGroup W] [AddCommGroup V]
  {μ : Measure A} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Genuine conditional expectation under a measure-preserving change of
sample space, with the exact pulled-back sigma algebra. -/
theorem condExp_comap_measurePreserving_between {e : A→B}
    (he : MeasurePreserving e μ ν) {m : MeasurableSpace B} (hm : m≤mB)
    {f : B→ℝ} (hf : Integrable f ν) :
    (ν[f|m]) ∘ e =ᵐ[μ] μ[f ∘ e|m.comap e] := by
  let _ : MeasurableSpace B := mB
  have hle : m.comap e ≤ mA := fun s hs => by
    obtain ⟨t,ht,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    exact he.measurable (hm _ ht)
  have hI : Integrable (ν[f|m]) ν := integrable_condExp
  have heI : Integrable ((ν[f|m]) ∘ e) μ := he.integrable_comp_of_integrable hI
  refine ae_eq_condExp_of_forall_setIntegral_eq hle
    (he.integrable_comp_of_integrable hf) (fun _ _ _=>heI.integrableOn) ?_
    ((stronglyMeasurable_condExp (m:=m)).comp_measurable
      (Measurable.of_comap_le (f:=e) le_rfl)).aestronglyMeasurable
  intro s hs _
  obtain ⟨t,ht,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have htm : MeasurableSet t := hm _ ht
  have hset (r : B→ℝ) (hr : AEStronglyMeasurable r ν) :
      (∫ x in e⁻¹'t,(r ∘ e) x ∂μ)=∫ x in t,r x ∂ν := by
    have hr' : AEStronglyMeasurable r (μ.map e) := by rwa [he.map_eq]
    have h := setIntegral_map htm hr' he.aemeasurable
    rw [he.map_eq] at h
    exact h.symm
  rw [hset _ hI.aestronglyMeasurable,hset _ hf.aestronglyMeasurable]
  exact setIntegral_condExp hm hf ht

omit mA mB [AddCommGroup W] [AddCommGroup V] in
theorem digitHistorySpace_reindex (e : A→B) (q : W≃V)
    (H : B→Y) (X : ℕ→B→W) (n : ℕ) :
    (digitHistorySpace H X n).comap e =
      digitHistorySpace (H ∘ e) (fun n=>q ∘ X n ∘ e) n := by
  let U := digitHistory H X n ∘ e
  let R : (Y×(Fin n→W))→(Y×(Fin n→V)) :=
    fun z=>(z.1,fun i=>q (z.2 i))
  let S : (Y×(Fin n→V))→(Y×(Fin n→W)) :=
    fun z=>(z.1,fun i=>q.symm (z.2 i))
  have hR : Measurable R := measurable_fst.prodMk
    (Measurable.of_eval (fun i=>(measurable_of_countable q).comp
      ((measurable_pi_apply i).comp measurable_snd)))
  have hS : Measurable S := measurable_fst.prodMk
    (Measurable.of_eval (fun i=>(measurable_of_countable q.symm).comp
      ((measurable_pi_apply i).comp measurable_snd)))
  have hSU : S ∘ (R ∘ U)=U := by
    funext x
    exact Prod.ext rfl (funext (fun i=>q.symm_apply_apply ((U x).2 i)))
  unfold digitHistorySpace
  rw [MeasurableSpace.comap_comp]
  change (inferInstance : MeasurableSpace (Y×(Fin n→W))).comap U =
    (inferInstance : MeasurableSpace (Y×(Fin n→V))).comap (R ∘ U)
  apply le_antisymm
  · nth_rw 1 [←hSU]
    exact (hS.comp (Measurable.of_comap_le (f:=R ∘ U) le_rfl)).comap_le
  · exact (hR.comp (Measurable.of_comap_le (f:=U) le_rfl)).comap_le

omit [AddCommGroup W] [AddCommGroup V] in
theorem digitPosterior_reindex_on_actual_history {e : A→B}
    (he : MeasurePreserving e μ ν) (q : W≃V) (H : B→Y) (X : ℕ→B→W)
    (hH : Measurable H) (hX : ∀ n,Measurable (X n)) :
    ∀ᵐ a ∂μ,∀ n w,
      digitPosterior ν (digitHistorySpace H X n) (X n) w (e a) =
      digitPosterior μ (digitHistorySpace (H ∘ e) (fun n=>q ∘ X n ∘ e) n)
        (q ∘ X n ∘ e) (q w) a := by
  refine ae_all_iff.mpr (fun n=>ae_all_iff.mpr (fun w=>?_))
  have hDyn : MeasurableSet (digitEvent (X n) w) := hX n (measurableSet_singleton w)
  have hν : Integrable (eventMark (digitEvent (X n) w)) ν :=
    (eventMark_memLp hDyn).integrable one_le_two
  have h := condExp_comap_measurePreserving_between he
    (digitHistory_measurable hH hX n).comap_le hν
  change (ν[eventMark (digitEvent (X n) w) | digitHistorySpace H X n]) ∘ e =ᵐ[μ]
    μ[eventMark (digitEvent (X n) w) ∘ e | (digitHistorySpace H X n).comap e] at h
  rw [digitHistorySpace_reindex e q H X n] at h
  have heq : eventMark (digitEvent (X n) w) ∘ e =
      eventMark (digitEvent (q ∘ X n ∘ e) (q w)) := by
    funext a
    simp only [Function.comp_apply,eventMark,Set.indicator,digitEvent,
      Set.mem_ofPred_eq,q.injective.eq_iff]
  rw [heq] at h
  exact h

theorem observedShiftBudget_reindex_on_actual_history {e : A→B}
    (he : MeasurePreserving e μ ν) (q : W≃+V) (H : B→Y) (X : ℕ→B→W)
    (hH : Measurable H) (hX : ∀ n,Measurable (X n)) (T : ℕ→B→ℝ)
    (hBudget : ObservedShiftBudget ν (finiteDigitFiltration H X hH hX) X T) :
    ObservedShiftBudget μ (finiteDigitFiltration (H ∘ e) (fun n=>q ∘ X n ∘ e)
      (hH.comp he.measurable) (fun n=>(measurable_of_countable q).comp ((hX n).comp he.measurable)))
      (fun n=>q ∘ X n ∘ e) (fun n=>T n ∘ e) := by
  have hFrom := he.quasiMeasurePreserving.tendsto_ae.eventually hBudget
  have hBoth := digitPosterior_reindex_on_actual_history he q.toEquiv H X hH hX
  filter_upwards [hFrom,hBoth] with a ha hb
  change (∑' n,ENNReal.ofReal (∑ w∈Finset.univ.erase (0:W),
    (digitPosterior ν (digitHistorySpace H X n) (X n) (X n (e a)+w) (e a)-T n (e a))^2))<∞ at ha
  change (∑' n,ENNReal.ofReal (∑ v∈Finset.univ.erase (0:V),
    (digitPosterior μ (digitHistorySpace (H ∘ e) (fun n=>q ∘ X n ∘ e) n)
      (q ∘ X n ∘ e) (q (X n (e a))+v) a - T n (e a))^2))<∞
  have hterm (n : ℕ) :
      (∑ w∈Finset.univ.erase (0:W),
        (digitPosterior ν (digitHistorySpace H X n) (X n) (X n (e a)+w) (e a)-T n (e a))^2)
      = ∑ v∈Finset.univ.erase (0:V),
        (digitPosterior μ (digitHistorySpace (H ∘ e) (fun n=>q ∘ X n ∘ e) n)
          (q ∘ X n ∘ e) (q (X n (e a))+v) a-T n (e a))^2 := by
    apply Finset.sum_bij (fun w _=>q w)
    · intro w hw
      simpa using (Finset.mem_erase.mp hw).1
    · intro x _ y _ h
      exact q.injective h
    · intro v hv
      refine ⟨q.symm v, ?_,q.apply_symm_apply v⟩
      simpa using (Finset.mem_erase.mp hv).1
    · intro w _
      rw [hb n (X n (e a)+w)]
      change (digitPosterior μ _ _ (q (X n (e a)+w)) a-T n (e a))^2 =
        (digitPosterior μ _ _ (q (X n (e a))+q w) a-T n (e a))^2
      rw [map_add]
      rfl
  simp_rw [←hterm]
  exact ha

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.condExp_comap_measurePreserving_between
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.digitHistorySpace_reindex
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.digitPosterior_reindex_on_actual_history
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.observedShiftBudget_reindex_on_actual_history


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {A Y V : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace V]
  [Fintype V] [AddCommGroup V]

theorem observedShiftBudget_history_congr (μ : Measure A)
    {O O' : A→Y} {X X' : ℕ→A→V} {T T' : ℕ→A→ℝ}
    (hO : O=O') (hX : X=X') (hT : T=T')
    {hOₘ : Measurable O} {hXₘ : ∀ n,Measurable (X n)}
    (hOₘ' : Measurable O') (hXₘ' : ∀ n,Measurable (X' n))
    (h : ObservedShiftBudget μ (finiteDigitFiltration O X hOₘ hXₘ) X T) :
    ObservedShiftBudget μ (finiteDigitFiltration O' X' hOₘ' hXₘ') X' T' := by
  subst O'
  subst X'
  subst T'
  exact h

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.observedShiftBudget_history_congr

open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.JPCube (Cantor)

variable {I K Y : Type*} [Fintype I] [Fintype K] [Nonempty K]
  [MeasurableSpace K] [MeasurableSingletonClass K] [MeasurableSpace Y]

def originalTaggedDyadicDigit (n : ℕ) (a : (I→Cantor)×K) : I→ZMod 2 :=
  actualDyadicDigit a.1 n

omit [Fintype I] [Fintype K] [Nonempty K] [MeasurableSingletonClass K] in
theorem originalTaggedDyadicDigit_measurable (n : ℕ) :
    Measurable (originalTaggedDyadicDigit (I:=I) (K:=K) n) :=
  (measurable_actualDyadicDigit n).comp measurable_fst

def pairedTaggedDyadicDigit {o : ℕ} (n : ℕ)
    (a : (NativeInitial o I×(I×Bool→Cantor))×K) : (I×Bool)→ZMod 2 :=
  actualDyadicDigit a.1.2 n

omit [Fintype I] [Fintype K] [Nonempty K] [MeasurableSingletonClass K] in
theorem pairedTaggedDyadicDigit_measurable {o : ℕ} (n : ℕ) :
    Measurable (pairedTaggedDyadicDigit (I:=I) (K:=K) (o:=o) n) :=
  (measurable_actualDyadicDigit n).comp (measurable_snd.comp measurable_fst)

def pairedNativeCommonObservation (o : ℕ) (H : ((I→Cantor)×K)→Y) :
    ((NativeInitial o I×(I×Bool→Cantor))×K)→Y :=
  H ∘ (nativeTaggedTapeReblock o).symm

omit [Fintype K] [Nonempty K] [MeasurableSingletonClass K] in
theorem pairedNativeCommonObservation_measurable (o : ℕ) {H : ((I→Cantor)×K)→Y}
    (hH : Measurable H) : Measurable (pairedNativeCommonObservation o H) :=
  hH.comp (nativeTaggedTapeReblock o).symm.measurable

def pairedNativeFullObservation (o : ℕ) (H : ((I→Cantor)×K)→Y)
    (z : (NativeInitial o I×(I×Bool→Cantor))×K) : Y×NativeInitial o I :=
  (pairedNativeCommonObservation o H z,z.1.1)

omit [Fintype K] [Nonempty K] [MeasurableSingletonClass K] in
theorem pairedNativeFullObservation_measurable (o : ℕ) {H : ((I→Cantor)×K)→Y}
    (hH : Measurable H) : Measurable (pairedNativeFullObservation o H) :=
  (pairedNativeCommonObservation_measurable o hH).prodMk (measurable_fst.comp measurable_fst)

omit [Fintype K] [Nonempty K] [MeasurableSingletonClass K] [MeasurableSpace Y] in
theorem pairedNativeFullObservation_exact_reindex (o : ℕ) (H : ((I→Cantor)×K)→Y) :
    pairedNativeFullObservation o H ∘ nativeTaggedTapeReblock o =
      digitHistory H originalTaggedDyadicDigit o := by
  funext z
  apply Prod.ext
  · change H ((nativeTaggedTapeReblock o).symm (nativeTaggedTapeReblock o z))=H z
    rw [(nativeTaggedTapeReblock o).symm_apply_apply]
  · rfl

omit [Fintype K] [Nonempty K] [MeasurableSingletonClass K] in
theorem pairedNativeDigit_exact_reindex (o : ℕ) :
    (fun n=>nativePairAlphabet I ∘ pairedTaggedDyadicDigit (o:=o) n ∘
      nativeTaggedTapeReblock (I:=I) (K:=K) o) =
    staggeredPair originalTaggedDyadicDigit o := by
  funext n z
  exact nativePairAlphabet_actual_reblock o n z.1

/-- The native paired posterior control returns unchanged to the original
Haar/slot space, and uses exactly the original prefix plus pairs. -/
theorem pairedNativeBudget_on_original_law (o : ℕ) (H : ((I→Cantor)×K)→Y)
    (hH : Measurable H) (T : ℕ→Y→ℝ)
    (hN : ObservedShiftBudget
      ((dyadicOuterLaw (NativeInitial o I) (I×Bool)).prod (finiteUniform K))
      (finiteDigitFiltration (pairedNativeFullObservation o H) pairedTaggedDyadicDigit
        (pairedNativeFullObservation_measurable o hH) pairedTaggedDyadicDigit_measurable)
      pairedTaggedDyadicDigit (fun n=>T n ∘ pairedNativeCommonObservation o H)) :
    ObservedShiftBudget ((dyadicVectorHaar I).prod (finiteUniform K))
      (staggeredFiltration (finiteDigitFiltration H originalTaggedDyadicDigit
        hH originalTaggedDyadicDigit_measurable) o)
      (staggeredPair originalTaggedDyadicDigit o) (fun n=>T n ∘ H) := by
  let e := nativeTaggedTapeReblock (I:=I) (K:=K) o
  have he := nativeTaggedTapeReblock_preserves_fair_product (I:=I) (K:=K) o
  have h := observedShiftBudget_reindex_on_actual_history he (nativePairAlphabet I)
    (pairedNativeFullObservation o H) pairedTaggedDyadicDigit
    (pairedNativeFullObservation_measurable o hH) pairedTaggedDyadicDigit_measurable
    (fun n=>T n ∘ pairedNativeCommonObservation o H) hN
  have hO := pairedNativeFullObservation_exact_reindex o H
  have hX := pairedNativeDigit_exact_reindex (I:=I) (K:=K) o
  have hT : (fun n=>(T n ∘ pairedNativeCommonObservation o H) ∘ e)=(fun n=>T n ∘ H) := by
    funext n z
    change T n (H (e.symm (e z)))=T n (H z)
    rw [e.symm_apply_apply]
  have hXₘ (n : ℕ) : Measurable (staggeredPair (originalTaggedDyadicDigit (I:=I) (K:=K)) o n) :=
    (originalTaggedDyadicDigit_measurable (2*n+o)).prodMk
      (originalTaggedDyadicDigit_measurable (2*n+o+1))
  have h' := observedShiftBudget_history_congr _ hO hX hT
    (digitHistory_measurable hH originalTaggedDyadicDigit_measurable o) hXₘ h
  have hFil : finiteDigitFiltration (digitHistory H originalTaggedDyadicDigit o)
      (staggeredPair originalTaggedDyadicDigit o)
      (digitHistory_measurable hH originalTaggedDyadicDigit_measurable o) hXₘ =
        staggeredFiltration (finiteDigitFiltration H originalTaggedDyadicDigit
          hH originalTaggedDyadicDigit_measurable) o :=
    Filtration.ext (funext (staggeredPair_physical_history H originalTaggedDyadicDigit o))
  rwa [hFil] at h'

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.pairedNativeFullObservation_exact_reindex
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.pairedNativeDigit_exact_reindex
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.pairedNativeBudget_on_original_law


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {A Y Z V : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace V]

/-- In the zero-prefix native systems, a dummy observed prefix is a
measurable function of the existing observation. It changes no history. -/
theorem digitHistorySpace_attach_determined_tag (H : A→Y) (X : ℕ→A→V) (n : ℕ)
    (C : Y→Z) (hC : Measurable C) :
    digitHistorySpace (fun x=>(H x,C (H x))) X n = digitHistorySpace H X n := by
  let U := digitHistory H X n
  let R : (Y×(Fin n→V))→((Y×Z)×(Fin n→V)) :=
    fun z=>((z.1,C z.1),z.2)
  let S : ((Y×Z)×(Fin n→V))→(Y×(Fin n→V)) :=
    fun z=>(z.1.1,z.2)
  have hR : Measurable R := (measurable_fst.prodMk (hC.comp measurable_fst)).prodMk measurable_snd
  have hS : Measurable S := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hSU : S ∘ (R ∘ U)=U := rfl
  change (inferInstance : MeasurableSpace ((Y×Z)×(Fin n→V))).comap (R ∘ U) =
    (inferInstance : MeasurableSpace (Y×(Fin n→V))).comap U
  apply le_antisymm
  · exact (hR.comp (Measurable.of_comap_le (f:=U) le_rfl)).comap_le
  · nth_rw 1 [←hSU]
    exact (hS.comp (Measurable.of_comap_le (f:=R ∘ U) le_rfl)).comap_le

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.digitHistorySpace_attach_determined_tag

open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.JPCube (Cantor)

variable {I K Y : Type*} [Fintype I] [Fintype K] [Nonempty K]
  [MeasurableSpace K] [MeasurableSingletonClass K] [MeasurableSpace Y]

def singletonTaggedTapeDisplay (I K : Type*) [MeasurableSpace K] :
    ((I→Cantor)×K)≃ᵐ((Unit×(I→Cantor))×K) where
  toEquiv := {
    toFun := fun x=>(((),x.1),x.2)
    invFun := fun x=>(x.1.2,x.2)
    left_inv := fun _=>rfl
    right_inv := by rintro ⟨⟨⟨⟩,x⟩,k⟩; rfl }
  measurable_toFun := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  measurable_invFun := (measurable_snd.comp measurable_fst).prodMk measurable_snd

omit [Nonempty K] [MeasurableSingletonClass K] in
theorem singletonTaggedTapeDisplay_preserves_fair_product :
    MeasurePreserving (singletonTaggedTapeDisplay I K)
      ((dyadicVectorHaar I).prod (finiteUniform K))
      ((dyadicOuterLaw Unit I).prod (finiteUniform K)) := by
  let e := singletonTaggedTapeDisplay I K
  have hUnit : finiteUniform Unit=Measure.dirac () := by
    apply Measure.ext_of_singleton
    intro a
    cases a
    simp [finiteUniform_singleton]
  refine ⟨e.measurable,?_⟩
  change ((dyadicVectorHaar I).prod (finiteUniform K)).map (Prod.map (Prod.mk ()) id) = _
  rw [←Measure.map_prod_map _ _ measurable_prodMk_left measurable_id,Measure.map_id]
  rw [dyadicOuterLaw,hUnit,Measure.dirac_prod]

def singletonTaggedDyadicDigit (n : ℕ) (z : (Unit×(I→Cantor))×K) : I→ZMod 2 :=
  actualDyadicDigit z.1.2 n

omit [Fintype I] [Fintype K] [Nonempty K] [MeasurableSingletonClass K] in
theorem singletonTaggedDyadicDigit_measurable (n : ℕ) :
    Measurable (singletonTaggedDyadicDigit (I:=I) (K:=K) n) :=
  (measurable_actualDyadicDigit n).comp (measurable_snd.comp measurable_fst)

def singletonNativeCommonObservation (H : ((I→Cantor)×K)→Y) :
    ((Unit×(I→Cantor))×K)→Y :=
  H ∘ (singletonTaggedTapeDisplay I K).symm

omit [Fintype I] [Fintype K] [Nonempty K] [MeasurableSingletonClass K] in
theorem singletonNativeCommonObservation_measurable {H : ((I→Cantor)×K)→Y}
    (hH : Measurable H) : Measurable (singletonNativeCommonObservation H) :=
  hH.comp (singletonTaggedTapeDisplay I K).symm.measurable

def singletonNativeFullObservation (H : ((I→Cantor)×K)→Y)
    (z : (Unit×(I→Cantor))×K) : Y×Unit :=
  (singletonNativeCommonObservation H z,z.1.1)

omit [Fintype I] [Fintype K] [Nonempty K] [MeasurableSingletonClass K] in
theorem singletonNativeFullObservation_measurable {H : ((I→Cantor)×K)→Y}
    (hH : Measurable H) : Measurable (singletonNativeFullObservation H) :=
  (singletonNativeCommonObservation_measurable hH).prodMk (measurable_fst.comp measurable_fst)

/-- The singleton native posterior control also returns to the physical
space; its empty prefix does not add any observable information. -/
theorem singletonNativeBudget_on_original_law (H : ((I→Cantor)×K)→Y)
    (hH : Measurable H) (T : ℕ→Y→ℝ)
    (hN : ObservedShiftBudget
      ((dyadicOuterLaw Unit I).prod (finiteUniform K))
      (finiteDigitFiltration (singletonNativeFullObservation H) singletonTaggedDyadicDigit
        (singletonNativeFullObservation_measurable hH) singletonTaggedDyadicDigit_measurable)
      singletonTaggedDyadicDigit (fun n=>T n ∘ singletonNativeCommonObservation H)) :
    ObservedShiftBudget ((dyadicVectorHaar I).prod (finiteUniform K))
      (finiteDigitFiltration H originalTaggedDyadicDigit hH originalTaggedDyadicDigit_measurable)
      originalTaggedDyadicDigit (fun n=>T n ∘ H) := by
  let e := singletonTaggedTapeDisplay I K
  have he := singletonTaggedTapeDisplay_preserves_fair_product (I:=I) (K:=K)
  have h := observedShiftBudget_reindex_on_actual_history he (AddEquiv.refl (I→ZMod 2))
    (singletonNativeFullObservation H) singletonTaggedDyadicDigit
    (singletonNativeFullObservation_measurable hH) singletonTaggedDyadicDigit_measurable
    (fun n=>T n ∘ singletonNativeCommonObservation H) hN
  have hO : singletonNativeFullObservation H ∘ e = fun x=>(H x,()) := rfl
  have hX : (fun n=>AddEquiv.refl (I→ZMod 2) ∘ singletonTaggedDyadicDigit n ∘ e) =
      originalTaggedDyadicDigit := rfl
  have hT : (fun n=>(T n ∘ singletonNativeCommonObservation H) ∘ e)=(fun n=>T n ∘ H) := rfl
  have hOₘ : Measurable (fun x=> (H x,())) := hH.prodMk measurable_const
  have h' := observedShiftBudget_history_congr _ hO hX hT hOₘ originalTaggedDyadicDigit_measurable h
  have hFil : finiteDigitFiltration (fun x=>(H x,())) originalTaggedDyadicDigit hOₘ
      originalTaggedDyadicDigit_measurable =
      finiteDigitFiltration H originalTaggedDyadicDigit hH originalTaggedDyadicDigit_measurable :=
    Filtration.ext (funext (fun n=>
      digitHistorySpace_attach_determined_tag H originalTaggedDyadicDigit n
        (fun _=>()) measurable_const))
  rwa [hFil] at h'

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.singletonTaggedTapeDisplay_preserves_fair_product
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.singletonNativeBudget_on_original_law


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.JPCube (Cantor)

variable {I K Y : Type*} [Fintype I] [Nontrivial I] [Fintype K] [Nonempty K]
  [MeasurableSpace K] [MeasurableSingletonClass K] [MeasurableSpace Y] [StandardBorelSpace Y]

/-- Exactly the three physical native experiments and the original
tagged observation, with all constant profiles read from that same
observation. A later construction supplies this record without assuming
any posterior estimate. -/
structure ThreeNativeSliceProfiles (H : ((I→Cantor)×K)→Y) (hH : Measurable H) where
  single : ℕ→Y→ℝ
  pair : Fin 2→ℕ→Y→ℝ
  singleMeasurable : ∀ n,Measurable (single n)
  pairMeasurable : ∀ o n,Measurable (pair o n)
  singleBounded : ∀ n y,single n y∈Icc 0 1
  pairBounded : ∀ o n y,pair o n y∈Icc 0 1
  singleNative : ObservedShiftBudget
    ((dyadicOuterLaw Unit I).prod (finiteUniform K))
    (finiteDigitFiltration (singletonNativeFullObservation H) singletonTaggedDyadicDigit
      (singletonNativeFullObservation_measurable hH) singletonTaggedDyadicDigit_measurable)
    singletonTaggedDyadicDigit (fun n=>single n ∘ singletonNativeCommonObservation H)
  pairNative : ∀ o : Fin 2,ObservedShiftBudget
    ((dyadicOuterLaw (NativeInitial o.1 I) (I×Bool)).prod (finiteUniform K))
    (finiteDigitFiltration (pairedNativeFullObservation o.1 H) pairedTaggedDyadicDigit
      (pairedNativeFullObservation_measurable o.1 hH) pairedTaggedDyadicDigit_measurable)
    pairedTaggedDyadicDigit (fun n=>pair o n ∘ pairedNativeCommonObservation o.1 H)

theorem native_three_profiles_atom_or_countable_actual_fibers
    (H : ((I→Cantor)×K)→Y) (hH : Measurable H)
    (P : ThreeNativeSliceProfiles H hH) :
    let μ := (dyadicVectorHaar I).prod (finiteUniform K)
    ∃ G : Set ((I→Cantor)×K),MeasurableSet G ∧ μ Gᶜ=0 ∧
      ∀ y,(μ.map H) {y}=0→(G∩H⁻¹'{y}).Countable := by
  dsimp only
  let μ := (dyadicVectorHaar I).prod (finiteUniform K)
  let X : ℕ→((I→Cantor)×K)→(I→ZMod 2) := originalTaggedDyadicDigit
  let D (k : K) (s : ℕ→I→ZMod 2) := H ((nativeAllDigits I).symm s,k)
  have hD (k : K) : Measurable (D k) :=
    hH.comp ((nativeAllDigits I).symm.measurable.prodMk measurable_const)
  have hFull : ∀ᵐ x ∂μ,∃ k,H x=D k (fun n=>X n x) := ae_of_all _ (fun x=>by
    refine ⟨x.2,?_⟩
    change H x=H ((nativeAllDigits I).symm (nativeAllDigits I x.1),x.2)
    rw [(nativeAllDigits I).symm_apply_apply])
  obtain ⟨G,hG,hG₀,hF⟩:=finite_slice_observable_atoms_or_countable_records (μ:=μ)
    H X hH originalTaggedDyadicDigit_measurable P.single (P.pair 0) (P.pair 1)
    P.singleMeasurable (P.pairMeasurable 0) (P.pairMeasurable 1)
    (fun n=>ae_of_all μ (fun x=>P.singleBounded n (H x)))
    (fun n=>ae_of_all μ (fun x=>P.pairBounded 0 n (H x)))
    (fun n=>ae_of_all μ (fun x=>P.pairBounded 1 n (H x)))
    (singletonNativeBudget_on_original_law H hH P.single P.singleNative)
    (pairedNativeBudget_on_original_law 0 H hH (P.pair 0) (P.pairNative 0))
    (pairedNativeBudget_on_original_law 1 H hH (P.pair 1) (P.pairNative 1))
    D hD hFull
  refine ⟨G,hG,hG₀,?_⟩
  intro y hy
  let e := (nativeAllDigits I).prodCongr (MeasurableEquiv.refl K)
  have hCount := ((hF y hy).prod (Set.to_countable (univ : Set K))).preimage e.injective
  apply hCount.mono
  intro x hx
  change ((fun n=>X n x),x.2) ∈
    (((fun x n=>X n x) : ((I→Cantor)×K)→ℕ→I→ZMod 2) '' (G∩H⁻¹'{y})) ×ˢ (univ : Set K)
  exact Set.mem_prod.mpr ⟨Set.mem_image_of_mem _ hx,mem_univ _⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.native_three_profiles_atom_or_countable_actual_fibers


open Set Filter MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]
  [MeasurableSpace (Equiv.Perm I)]

/-- Roster matching uses the whole finite list and distinctness modulo E,
not a pointwise choice of a preferred output. -/
def FiniteRosterMatch (E : Y→Y→Prop) (D : X→I→Y) (g : X→X)
    (x : X) (p : Equiv.Perm I) : Prop :=
  ∀ i,E (D x i) (D (g x) (p i))

omit [MeasurableSpace X] [MeasurableSpace Y] [Fintype I] [MeasurableSpace (Equiv.Perm I)] in
theorem finiteRosterMatch_unique (E : Y→Y→Prop) (hE : Equivalence E) (D : X→I→Y) (g : X→X)
    (x : X) (hd : ∀ i j,E (D (g x) i) (D (g x) j)→i=j)
    {c d : Equiv.Perm I} (hc : FiniteRosterMatch E D g x c) (he : FiniteRosterMatch E D g x d) :
    c=d := Equiv.ext (fun i=>hd _ _ (hE.trans (hE.symm (hc i)) (he i)))

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace (Equiv.Perm I)] in
theorem finiteRosterMatch_exists (E : Y→Y→Prop) (hE : Equivalence E) (D : X→I→Y) (g : X→X)
    (x : X) (hd : ∀ i j,E (D x i) (D x j)→i=j)
    (hm : ∀ i,∃ j,E (D x i) (D (g x) j)) :
    ∃ c,FiniteRosterMatch E D g x c := by
  choose t ht using hm
  have hi : Function.Injective t := by
    intro i j hh
    have h := ht j
    rw [←hh] at h
    exact hd i j (hE.trans (ht i) (hE.symm h))
  exact ⟨Equiv.ofBijective t ⟨hi,Finite.surjective_of_injective hi⟩,ht⟩

/-- Total Borel lift of the true finite matching on every good input.
The identity fallback is outside the matching domain only. -/
theorem exists_measurable_finite_roster_matching
    (E : Y→Y→Prop) (hEB : MeasurableSet {p : Y×Y | E p.1 p.2})
    (D : X→I→Y) (hD : ∀ i,Measurable (fun x=>D x i)) (g : X→X) (hg : Measurable g) :
    ∃ c : X→Equiv.Perm I,Measurable c ∧
      ∀ x,(∃ p,FiniteRosterMatch E D g x p)→FiniteRosterMatch E D g x (c x) := by
  let B : X→(Equiv.Perm I→Bool) := fun x p=>decide (FiniteRosterMatch E D g x p)
  let read : (Equiv.Perm I→Bool)→Equiv.Perm I := fun r=>
    if h : ∃ p,r p=true then h.choose else Equiv.refl _
  have hEvent (p : Equiv.Perm I) : MeasurableSet {x | FiniteRosterMatch E D g x p} := by
    have e : {x | FiniteRosterMatch E D g x p} =
        ⋂ i : I,(fun x=>(D x i,D (g x) (p i)))⁻¹'{q : Y×Y | E q.1 q.2} := by
      ext x; simp [FiniteRosterMatch]
    rw [e]
    exact MeasurableSet.iInter (fun i=>((hD i).prodMk ((hD (p i)).comp hg)) hEB)
  have hB : Measurable B := by
    apply Measurable.of_eval
    intro p
    have hb : (fun x=>B x p) = fun x=>if x∈{x | FiniteRosterMatch E D g x p} then true else false := by
      funext x
      by_cases h : FiniteRosterMatch E D g x p <;> simp [B,h]
    rw [hb]
    exact measurable_const.ite (hEvent p) measurable_const
  have hr : Measurable read := measurable_of_countable read
  refine ⟨read ∘ B,hr.comp hB,?_⟩
  intro x hx
  have h : ∃ p,B x p=true := by
    obtain ⟨p,hp⟩:=hx
    exact ⟨p,decide_eq_true hp⟩
  change FiniteRosterMatch E D g x (if h : ∃ p,B x p=true then h.choose else Equiv.refl _)
  rw [dite_eq_left h]
  exact of_decide_eq_true h.choose_spec

theorem finite_roster_matching_preserves_every_label
    (μ : Measure X) (E : Y→Y→Prop) (hE : Equivalence E)
    (hEB : MeasurableSet {p : Y×Y | E p.1 p.2}) (D : X→I→Y)
    (hD : ∀ i,Measurable (fun x=>D x i)) (g : X→X) (hg : MeasurePreserving g μ μ)
    (hDistinct : ∀ᵐ x ∂μ,∀ i j,E (D x i) (D x j)→i=j)
    (hBank : ∀ᵐ x ∂μ,∀ i,∃ j,E (D x i) (D (g x) j)) :
    ∃ c : X→Equiv.Perm I,Measurable c ∧
      ∀ᵐ x ∂μ,FiniteRosterMatch E D g x (c x) ∧
        ∀ d,FiniteRosterMatch E D g x d→d=c x := by
  obtain ⟨c,hc,hExact⟩:= exists_measurable_finite_roster_matching E hEB D hD g hg.measurable
  refine ⟨c,hc,?_⟩
  have hDst := hg.quasiMeasurePreserving.tendsto_ae.eventually hDistinct
  filter_upwards [hDistinct,hDst,hBank] with x hx hx' hb
  have he := hExact x (finiteRosterMatch_exists E hE D g x hx hb)
  exact ⟨he,fun d hd=>finiteRosterMatch_unique E hE D g x hx' hd he⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_roster_matching_preserves_every_label

open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {X Y I W Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace W] [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableEq Y]
  [MeasurableSpace (Equiv.Perm I)]

omit [MeasurableSpace (Equiv.Perm I)] in
theorem exists_finite_roster_lookup (D : X→I→Y) (hD : ∀ i,Measurable (fun x=>D x i)) :
    ∃ lookup : Y×X→I,Measurable lookup ∧
      ∀ x i,(∀ j,D x j=D x i→j=i)→lookup (D x i,x)=i := by
  let B : Y×X→(I→Bool) := fun p i=>decide (D p.2 i=p.1)
  let read : (I→Bool)→I := fun r=>if h : ∃ i,r i=true then h.choose else Classical.arbitrary I
  have hB : Measurable B := by
    apply Measurable.of_eval
    intro i
    have hA : MeasurableSet {p : Y×X | D p.2 i=p.1} :=
      measurableSet_eq_fun ((hD i).comp measurable_snd) measurable_fst
    have e : (fun p=>B p i) = fun p=>if p∈{p : Y×X | D p.2 i=p.1} then true else false := by
      funext p
      by_cases h : D p.2 i=p.1 <;> simp [B,h]
    rw [e]
    exact measurable_const.ite hA measurable_const
  refine ⟨read ∘ B,(measurable_of_countable read).comp hB,?_⟩
  intro x i h
  have he : ∃ j,B (D x i,x) j=true := ⟨i,decide_eq_true rfl⟩
  change (if h : ∃ j,B (D x i,x) j=true then h.choose else Classical.arbitrary I)=i
  rw [dite_eq_left he]
  exact h _ (of_decide_eq_true he.choose_spec)

def rosterSlotMove (g : X→X) (c : X→Equiv.Perm I) (z : X×I) : X×I :=
  (g z.1,c z.1 z.2)

omit [Nonempty I] in
theorem measurable_rosterSlotMove [MeasurableSingletonClass I]
    [MeasurableSingletonClass (Equiv.Perm I)] {g : X→X} {c : X→Equiv.Perm I}
    (hg : Measurable g) (hc : Measurable c) :
    Measurable (rosterSlotMove g c) :=
  (hg.comp measurable_fst).prodMk
    ((measurable_of_countable (fun z : Equiv.Perm I×I=>z.1 z.2)).comp
      ((hc.comp measurable_fst).prodMk measurable_snd))

/-- Attach any actual extra Borel tags to O. Its payload still reads the
physical roster. The two recovered observations use the same original
input tape and its decoded slot; inverse permutation is used only on the
transported side, never an inverse observation. -/
theorem finite_roster_both_observations_recovered
    [MeasurableSingletonClass I] [MeasurableSingletonClass (Equiv.Perm I)]
    (D : X→I→Y) (hD : ∀ i,Measurable (fun x=>D x i))
    (g : X→X) (c : X→Equiv.Perm I) (hg : Measurable g) (hc : Measurable c)
    (encode : X→W) (decode : W→X) (hDec : Measurable decode)
    (hRound : Function.LeftInverse decode encode)
    (O : X×I→Z) (hO : Measurable O)
    (payload : Z→Y) (hPayload : Measurable payload)
    (hDRead : ∀ x i,payload (O (x,i))=D x i) :
    ∃ recoverMoved recoverOriginal : (Z×W)→Z,
      Measurable recoverMoved ∧ Measurable recoverOriginal ∧
      ∀ x i,(∀ j,D x j=D x i→j=i)→(∀ j,D (g x) j=D (g x) (c x i)→j=c x i)→
        recoverMoved (O (x,i),encode x)=O (rosterSlotMove g c (x,i)) ∧
        recoverOriginal (O (rosterSlotMove g c (x,i)),encode x)=O (x,i) := by
  obtain ⟨lookup,hL,hLExact⟩:=exists_finite_roster_lookup D hD
  let raw : Z×W→X := decode ∘ Prod.snd
  let y : Z×W→Y := payload ∘ Prod.fst
  let u : Z×W→I := fun z=>lookup (y z,raw z)
  let v : Z×W→I := fun z=>(c (raw z)).symm (lookup (y z,g (raw z)))
  have hraw : Measurable raw := hDec.comp measurable_snd
  have hy : Measurable y := hPayload.comp measurable_fst
  have hu : Measurable u := hL.comp (hy.prodMk hraw)
  have hv : Measurable v :=
    (measurable_of_countable (fun p : Equiv.Perm I×I=>p.1.symm p.2)).comp
      ((hc.comp hraw).prodMk (hL.comp (hy.prodMk (hg.comp hraw))))
  let recoverMoved (z : Z×W) := O (rosterSlotMove g c (raw z,u z))
  let recoverOriginal (z : Z×W) := O (raw z,v z)
  refine ⟨recoverMoved,recoverOriginal,
    hO.comp ((measurable_rosterSlotMove hg hc).comp (hraw.prodMk hu)),
    hO.comp (hraw.prodMk hv),?_⟩
  intro x i hx hMov
  constructor
  · change O (rosterSlotMove g c (decode (encode x),lookup (payload (O (x,i)),decode (encode x))))=_
    rw [hRound,hDRead,hLExact x i hx]
  · change O (decode (encode x),(c (decode (encode x))).symm
      (lookup (payload (O (g x,c x i)),g (decode (encode x)))))=_
    rw [hRound,hDRead,hLExact (g x) (c x i) hMov,Equiv.symm_apply_apply]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_roster_both_observations_recovered


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {B X Y I W Z : Type*} [MeasurableSpace B] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
  [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableEq Y] [MeasurableSpace (Equiv.Perm I)]
  [MeasurableSingletonClass (Equiv.Perm I)]

/-- For the staggered history, the observed initial digit is physical
data. On the moved observation its exact inverse prefix permutation
recovers the original initial digit before consulting the roster. -/
theorem finite_roster_recovers_with_moving_prefix
    (D : (B×X)→I→Y) (hD : ∀ i,Measurable (fun x=>D x i))
    (g : (B×X)→(B×X)) (c : (B×X)→Equiv.Perm I) (hg : Measurable g) (hc : Measurable c)
    (p : B≃ᵐB) (hP : ∀ x,(g x).1=p x.1)
    (encode : X→W) (decode : W→X) (hDec : Measurable decode)
    (hRound : Function.LeftInverse decode encode)
    (H : (B×X)×I→Z) (hH : Measurable H)
    (payload : Z→Y) (hPayload : Measurable payload)
    (hDRead : ∀ x i,payload (H (x,i))=D x i) :
    let O : (B×X)×I→Z×B := fun x=>(H x,x.1.1)
    ∃ recoverMoved recoverOriginal : ((Z×B)×W)→Z×B,
      Measurable recoverMoved ∧ Measurable recoverOriginal ∧
      ∀ x i,(∀ j,D x j=D x i→j=i)→(∀ j,D (g x) j=D (g x) (c x i)→j=c x i)→
        recoverMoved (O (x,i),encode x.2)=O (rosterSlotMove g c (x,i)) ∧
        recoverOriginal (O (rosterSlotMove g c (x,i)),encode x.2)=O (x,i) := by
  dsimp only
  let O : (B×X)×I→Z×B := fun x=>(H x,x.1.1)
  have hO : Measurable O := hH.prodMk (measurable_fst.comp measurable_fst)
  obtain ⟨a,b,ha,hb,hExact⟩:=finite_roster_both_observations_recovered D hD g c hg hc
    (Prod.map id encode) (Prod.map id decode) (measurable_id.prodMap hDec)
    (fun z=>Prod.ext rfl (hRound z.2)) O hO
    (payload ∘ Prod.fst) (hPayload.comp measurable_fst) hDRead
  let R : ((Z×B)×W)→(Z×B)×(B×W) :=
    fun z=>(z.1,(z.1.2,z.2))
  let S : ((Z×B)×W)→(Z×B)×(B×W) :=
    fun z=>(z.1,(p.symm z.1.2,z.2))
  have hPref : Measurable (fun z : ((Z×B)×W)=>z.1.2) :=
    measurable_snd.comp measurable_fst
  have hR : Measurable R := measurable_fst.prodMk (hPref.prodMk measurable_snd)
  have hS : Measurable S := measurable_fst.prodMk
    ((p.symm.measurable.comp hPref).prodMk measurable_snd)
  refine ⟨a ∘ R,b ∘ S,ha.comp hR,hb.comp hS,?_⟩
  intro x i hx hy
  obtain ⟨hA,hB⟩ := hExact x i hx hy
  refine ⟨hA,?_⟩
  change b (O (rosterSlotMove g c (x,i)),(p.symm (g x).1,encode x.2))=O (x,i)
  rw [hP,p.symm_apply_apply]
  exact hB

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_roster_recovers_with_moving_prefix


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.SpectralStraightening

variable {U W : Type*} [MeasurableSpace U] [MeasurableSpace W]

def pullBackMove (e : U≃ᵐW) : (W→W)≃(U→U) where
  toFun s x := e.symm (s (e x))
  invFun s y := e (s (e.symm y))
  left_inv s := by funext y; simp
  right_inv s := by funext x; simp

def pullBackMeasurableMove (e : U≃ᵐW) (s : W≃ᵐW) : U≃ᵐU :=
  (e.trans s).trans e.symm

theorem actualNormalizedRestriction_transport (e : U≃ᵐW) {a : Measure U} {b : Measure W}
    (he : MeasurePreserving e a b) {B : Set W} (hB : MeasurableSet B) :
    MeasurePreserving e ((a (e⁻¹'B))⁻¹ • a.restrict (e⁻¹' B)) ((b B)⁻¹ • b.restrict B) := by
  have hMass : a (e⁻¹'B)=b B := by
    rw [←Measure.map_apply e.measurable hB,he.map_eq]
  refine ⟨e.measurable,?_⟩
  rw [hMass,Measure.map_smul _ e.measurable.aemeasurable,←Measure.restrict_map e.measurable hB,
    he.map_eq]

theorem pullBackMeasurableMove_preserving (e : U≃ᵐW) {a : Measure U} {b : Measure W}
    (he : MeasurePreserving e a b) (s : W≃ᵐW)
    (hs : MeasurePreserving s b b) : MeasurePreserving (pullBackMeasurableMove e s) a a :=
  (he.symm e).comp (hs.comp he)

theorem pullBackScalarSpectralGap (e : U≃ᵐW) {a : Measure U} {b : Measure W}
    (he : MeasurePreserving e a b) (S : Finset (W→W)) (K : ℝ)
    (hG : ScalarSpectralGap b S K) :
    ScalarSpectralGap a (S.image (pullBackMove e)) K := by
  intro f hf
  let g := f ∘ e.symm
  have hme := he.symm e
  have hg : MemLp g 2 b := hf.comp_measurePreserving hme
  have h := hG g hg
  have hMean : (∫ w,g w ∂b)=(∫ u,f u ∂a) := hme.integral_comp' f
  have hVar : (∫ w,(g w-(∫ w',g w' ∂b))^2 ∂b)=(∫ u,(f u-(∫ u',f u' ∂a))^2 ∂a) := by
    rw [hMean]
    exact hme.integral_comp' (fun u=>(f u-(∫ u',f u' ∂a))^2)
  have hEnergy (s : W→W) :
      (∫ w,(g (s w)-g w)^2 ∂b)=(∫ u,(f (pullBackMove e s u)-f u)^2 ∂a) := by
    have q (w : W) : g (s w)=f (pullBackMove e s (e.symm w)) := by
      simp [g,pullBackMove]
    simp_rw [q]
    exact hme.integral_comp' (fun u=>(f (pullBackMove e s u)-f u)^2)
  rw [hVar] at h
  simp_rw [hEnergy] at h
  rw [Finset.sum_image (pullBackMove e).injective.injOn]
  exact h

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.actualNormalizedRestriction_transport
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.pullBackScalarSpectralGap


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.InvariantChoice.FiniteLiftGap
open InvariantsUniversality.InvariantChoice.SpectralStraightening
open InvariantsUniversality.JPCube (Cantor)

variable {B I P K : Type*} [Fintype I] [Nontrivial I] [Fintype B] [Nonempty B] [Fintype P]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype K] [Nonempty K]
  [MeasurableSpace K] [MeasurableSingletonClass K]
  [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)]

abbrev NativeSliceState (B I K : Type*) := DyadicInput B I×K
abbrev NativeSliceOffset (B I K : Type*) := NativeSliceState B I K×NonzeroBinaryVector I

def nativeSliceLaw (B I K : Type*) [Fintype B] [MeasurableSpace B] [Fintype I] [Fintype K]
    [MeasurableSpace K] : Measure (NativeSliceState B I K) :=
  (dyadicOuterLaw B I).prod (finiteUniform K)

abbrev nativeSliceOffsetLaw (B I K : Type*) [Fintype B] [MeasurableSpace B] [Fintype I] [Fintype K]
    [MeasurableSpace K] : Measure (NativeSliceOffset B I K) :=
  (nativeSliceLaw B I K).prod (finiteUniform (NonzeroBinaryVector I))

abbrev nativeSliceTagSwap (B I K : Type*) [MeasurableSpace B] [MeasurableSpace K] :
    NativeSliceOffset B I K≃ᵐ(DirectionInput B I×K) :=
  (dyadicTagSwap (DyadicInput B I) K (NonzeroBinaryVector I)).symm

def nativeSliceMove (p : P→B≃B) (c : DyadicMoveIndex I P→DyadicInput B I→Equiv.Perm K)
    (hc : ∀ j,Measurable (c j)) (j : DyadicMoveIndex I P) :
    NativeSliceState B I K≃ᵐNativeSliceState B I K :=
  finiteSkewEquiv (dyadicInputMove p j) (c j) (hc j)

def nativeSliceOffsetMove (p : P→B≃B) (c : DyadicMoveIndex I P→DyadicInput B I→Equiv.Perm K)
    (hc : ∀ j,Measurable (c j)) (j : DyadicMoveIndex I P) :
    NativeSliceOffset B I K≃ᵐNativeSliceOffset B I K :=
  pullBackMeasurableMove (nativeSliceTagSwap B I K) (liftedDirectionMove p c hc j)

omit [Nonempty K] [MeasurableSingletonClass K] [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)] in
theorem nativeSliceTagSwap_preserving :
    MeasurePreserving (nativeSliceTagSwap B I K)
      (nativeSliceOffsetLaw B I K) (LiftedDyadicLaw B I K) := by
  let _ := nonemptyNonzeroBinaryVector I
  exact (dyadicTagSwap_preserving (dyadicOuterLaw B I) (finiteUniform K)
    (finiteUniform (NonzeroBinaryVector I))).symm _

omit [Nontrivial I] [Nonempty B] [Fintype P] [Nonempty K] in
theorem nativeSliceOffsetMove_read (p : P→B≃B)
    (c : DyadicMoveIndex I P→DyadicInput B I→Equiv.Perm K)
    (hc : ∀ j,Measurable (c j)) (j : DyadicMoveIndex I P) (z : NativeSliceOffset B I K) :
    nativeSliceOffsetMove p c hc j z =
      (nativeSliceMove p c hc j z.1,directionIndex j z.2) := by
  change (nativeSliceTagSwap B I K).symm (liftedDirectionMove p c hc j ((nativeSliceTagSwap B I K) z))=_
  rw [liftedDirectionMove_apply]
  rfl

theorem native_slice_observed_components_from_10_A_4
    (p : P→B≃B) (hp : ∀ b b',∃ j,p j b=b')
    (c : DyadicMoveIndex I P→DyadicInput B I→Equiv.Perm K)
    (hc : ∀ j,Measurable (c j))
    (hsize : Fintype.card K<2^Fintype.card I-2) :
    ∃ (n : ℕ) (lab : NativeSliceState B I K→Fin n),0<n∧
      n≤Fintype.card K ∧ Measurable lab ∧
      ∃ C : ℝ,0<C∧∀ i : Fin n,
        let η := normalizedRestriction (nativeSliceOffsetLaw B I K) {z | lab z.1=i}
        IsProbabilityMeasure η ∧
        (∀ j,MeasurePreserving (nativeSliceOffsetMove p c hc j) η η) ∧
        ScalarSpectralGap η (Finset.univ.image (fun j=>⇑(nativeSliceOffsetMove p c hc j))) C := by
  let _ := nonemptyNonzeroBinaryVector I
  let φ := nativeSliceTagSwap B I K
  let a := nativeSliceOffsetLaw B I K
  let b := LiftedDyadicLaw B I K
  have he : MeasurePreserving φ a b := nativeSliceTagSwap_preserving
  obtain ⟨n,hn,hNk,A,hFull,_,⟨C,hC,hG⟩,hd⟩ :=
    printed_dyadic_finite_lift_spectral_gap_10_A_4 p hp c hc
  obtain ⟨bits,hBits,D,hD,hD0,hRead⟩ := hd hsize
  let read : (Fin n→Bool)→Fin n := fun bits=>
    if h : ∃ i,bits i=true then h.choose else ⟨0,hn⟩
  let L := read ∘ bits
  have hl : Measurable L := (measurable_of_countable read).comp hBits
  refine ⟨n,L,hn,hNk,hl,C,hC,?_⟩
  have hBase : ∀ᵐ x ∂dyadicOuterLaw B I,x∈D := by
    simpa using measure_eq_zero_iff_ae_notMem.mp hD0
  have hSwapBase : ∀ᵐ z ∂a,z.1.1∈D :=
    (Measure.quasiMeasurePreserving_fst (μ:=nativeSliceLaw B I K)
      (ν:=finiteUniform (NonzeroBinaryVector I))).tendsto_ae.eventually
      ((Measure.quasiMeasurePreserving_fst (μ:=dyadicOuterLaw B I)
        (ν:=finiteUniform K)).tendsto_ae.eventually hBase)
  have hCovered : ∀ᵐ z ∂b,z∈⋃ i,A.part i := by
    have h : b ((⋃ i,A.part i)ᶜ)=0 := by
      have hh : (b ((⋃ i,A.part i)ᶜ)).toReal=0 := hFull
      rw [←ENNReal.ofReal_toReal (measure_ne_top b _),hh,ENNReal.ofReal_zero]
    simpa using measure_eq_zero_iff_ae_notMem.mp h
  have hChanged : ∀ᵐ z ∂a,φ z∈⋃ i,A.part i :=
    he.quasiMeasurePreserving.tendsto_ae.eventually hCovered
  have hReadAE (i : Fin n) : {z : NativeSliceOffset B I K | L z.1=i}=ᵐ[a] φ⁻¹'(A.part i) := by
    filter_upwards [hSwapBase,hChanged] with z hDz hz
    change (L z.1=i)=(φ z∈A.part i)
    have h0 (j : Fin n) : bits z.1 j=true ↔ φ z∈A.part j :=
      hRead z.1.1 hDz z.2 z.1.2 j
    obtain ⟨j,hj⟩:=mem_iUnion.mp hz
    have hEx : ∃ k,bits z.1 k=true := ⟨j,(h0 j).2 hj⟩
    have hSel : φ z∈A.part (L z.1) := by
      apply (h0 _).1
      change bits z.1 (read (bits z.1))=true
      change bits z.1 (if h : ∃ i,bits z.1 i=true then h.choose else ⟨0,hn⟩)=true
      rw [dite_eq_left hEx]
      exact hEx.choose_spec
    apply propext
    constructor
    · intro e
      rwa [e] at hSel
    · intro hi
      by_contra hn
      exact ((Set.disjoint_left.mp (A.disj hn)) hSel hi)
  intro i
  let M := {z : NativeSliceOffset B I K | L z.1=i}
  let η := normalizedRestriction a M
  let ξ := normalizedRestriction b (A.part i)
  have hNorm : η=normalizedRestriction a (φ⁻¹'(A.part i)) := by
    unfold η normalizedRestriction
    rw [measure_congr (hReadAE i),Measure.restrict_congr_set (hReadAE i)]
  have eNorm : MeasurePreserving φ η ξ := by
    rw [hNorm]
    exact actualNormalizedRestriction_transport φ he (A.inv i).1
  obtain ⟨hPr,hEp,hgap⟩ := hG i
  have hPr' : IsProbabilityMeasure η := by
    have h : ξ univ=1 := hPr.measure_univ
    rw [←eNorm.map_eq,Measure.map_apply φ.measurable MeasurableSet.univ,preimage_univ] at h
    exact ⟨h⟩
  refine ⟨hPr',fun j=>pullBackMeasurableMove_preserving φ eNorm _ (hEp j),?_⟩
  have h := pullBackScalarSpectralGap φ eNorm
    (Finset.univ.image (fun j=>⇑(liftedDirectionMove p c hc j))) C hgap
  rw [Finset.image_image] at h
  exact h

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.native_slice_observed_components_from_10_A_4


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.InvariantChoice.FiniteLiftGap
open InvariantsUniversality.JPCube (Cantor)

variable {B I P K : Type*} [Fintype I] [Nontrivial I] [Fintype B] [Nonempty B] [Fintype P]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype K] [Nonempty K]
  [MeasurableSpace K] [MeasurableSingletonClass K]
  [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)]

omit [Fintype I] [Nontrivial I] [Fintype P] in
theorem binaryVectorLinear_directionIndex (j : DyadicMoveIndex I P) (v : NonzeroBinaryVector I) :
    binaryVectorLinear j v.1=(directionIndex j v).1 := by
  rcases j with p|s
  · rfl
  · rcases s with t|u
    · rfl
    · rcases u with ⟨⟨⟨i,j⟩,hij⟩,b⟩
      rfl

def nativeSlotDigit (n : ℕ) (z : NativeSliceState B I K) : I→ZMod 2 :=
  actualDyadicDigit z.1.2 n

omit [Fintype I] [Nontrivial I] [Fintype B] [Nonempty B] [MeasurableSingletonClass B]
  [Fintype K] [Nonempty K] [MeasurableSingletonClass K] [MeasurableSpace (Equiv.Perm K)]
  [MeasurableSingletonClass (Equiv.Perm K)] in
theorem nativeSlotDigit_measurable (n : ℕ) :
    Measurable (nativeSlotDigit (B:=B) (I:=I) (K:=K) n) :=
  (measurable_actualDyadicDigit n).comp (measurable_snd.comp measurable_fst)

def nativeSliceMove_affineReadback (p : P→B≃B)
    (c : DyadicMoveIndex I P→DyadicInput B I→Equiv.Perm K)
    (hc : ∀ j,Measurable (c j)) (j : DyadicMoveIndex I P) :
    AffineDigitReadback (μ:=nativeSliceLaw B I K)
      (nativeSlotDigit (B:=B) (I:=I) (K:=K)) (nativeSliceMove p c hc j) where
  prefixEquiv := actualDyadicPrefixMove j
  prefixEq n z := actualDyadicTailMove_prefix j n z.1.2
  linear := binaryVectorLinear j
  carry := actualDyadicCarry j
  measurableCarry _n := measurable_of_countable _
  digitEq := ae_of_all _ (fun z n=>actualDyadicTailMove_carry j n z.1.2)

omit [Nontrivial I] [Fintype P] [Nonempty K] in
theorem nativeSliceMove_preserving (p : P→B≃B)
    (c : DyadicMoveIndex I P→DyadicInput B I→Equiv.Perm K)
    (hc : ∀ j,Measurable (c j)) (j : DyadicMoveIndex I P) :
    MeasurePreserving (nativeSliceMove p c hc j)
      (nativeSliceLaw B I K) (nativeSliceLaw B I K) :=
  finiteSkewEquiv_preserving _ _ (dyadicInputMove_preserving p j) _ (hc j)

omit [Nonempty B] [Nonempty K] [Nontrivial I] [Fintype P] in
theorem nativeSliceOffsetMove_affineOffset (p : P→B≃B)
    (c : DyadicMoveIndex I P→DyadicInput B I→Equiv.Perm K)
    (hc : ∀ j,Measurable (c j)) (j : DyadicMoveIndex I P)
    (z : NativeSliceOffset B I K) :
    nativeSliceOffsetMove p c hc j z =
      affineOffsetMap (nativeSliceMove p c hc j) (nativeSliceMove_affineReadback p c hc j).linear z := by
  rw [nativeSliceOffsetMove_read]
  apply Prod.ext
  · rfl
  · exact Subtype.ext (binaryVectorLinear_directionIndex j z.2).symm

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativeSliceMove_affineReadback
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativeSliceOffsetMove_affineOffset


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.InvariantChoice.FiniteLiftGap
open InvariantsUniversality.InvariantChoice.SpectralStraightening
open InvariantsUniversality.JPCube (Cantor)

variable {B I P K Y Z : Type*}
  [Fintype I] [Nontrivial I] [Fintype P]
  [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] [StandardBorelSpace B]
  [Fintype K] [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)]
  [MeasurableSpace Y] [StandardBorelSpace Y]
  [MeasurableSpace Z] [StandardBorelSpace Z] [Countable Z]

def nativeDecoratedObservation (H : NativeSliceState B I K→Y×Z) :
    NativeSliceState B I K→(Y×Z)×B := fun t=>(H t,t.1.1)

omit [Fintype I] [Nontrivial I] [Fintype B] [Nonempty B] [MeasurableSingletonClass B]
  [StandardBorelSpace B] [Fintype K] [Nonempty K] [MeasurableSingletonClass K]
  [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)]
  [StandardBorelSpace Y] [StandardBorelSpace Z] [Countable Z] in
theorem nativeDecoratedObservation_measurable {H : NativeSliceState B I K→Y×Z}
    (hH : Measurable H) : Measurable (nativeDecoratedObservation H) :=
  hH.prodMk (measurable_fst.comp measurable_fst)

omit [Nontrivial I] [Fintype P] [StandardBorelSpace B] [StandardBorelSpace Z] [Countable Z] in
theorem nativeSlotObservation_recovery
    (p : P→B≃B) (c : DyadicMoveIndex I P→DyadicInput B I→Equiv.Perm K)
    (hc : ∀ j,Measurable (c j)) (j : DyadicMoveIndex I P)
    (D : DyadicInput B I→K→Y) (hD : ∀ i,Measurable (fun x=>D x i))
    (hDistinct : ∀ᵐ x ∂dyadicOuterLaw B I,∀ i j,D x j=D x i→j=i)
    (H : NativeSliceState B I K→Y×Z) (hH : Measurable H)
    (hHRead : ∀ x i,(H (x,i)).1=D x i) :
    ∃ (r s : (((Y×Z)×B)×(ℕ→I→ZMod 2))→(Y×Z)×B),
      Measurable r ∧ Measurable s ∧
      (∀ᵐ x ∂nativeSliceLaw B I K,
        nativeDecoratedObservation H (nativeSliceMove p c hc j x)=
          r (nativeDecoratedObservation H x,fun n=>nativeSlotDigit n x)) ∧
      (∀ᵐ x ∂nativeSliceLaw B I K,
        nativeDecoratedObservation H x=
          s (nativeDecoratedObservation H (nativeSliceMove p c hc j x),fun n=>nativeSlotDigit n x)) := by
  let g := dyadicInputMove p j
  let e : B≃ᵐB := {
    toEquiv := prefixIndex p j
    measurable_toFun := measurable_of_countable _
    measurable_invFun := measurable_of_countable _ }
  obtain ⟨r,s,hr,hs,hExact⟩ := finite_roster_recovers_with_moving_prefix
    D hD g (c j) g.measurable (hc j) e (fun _=>rfl)
    (nativeAllDigits I) (nativeAllDigits I).symm (nativeAllDigits I).symm.measurable
    (nativeAllDigits I).symm_apply_apply H hH Prod.fst measurable_fst hHRead
  have hg : MeasurePreserving g (dyadicOuterLaw B I) (dyadicOuterLaw B I) :=
    dyadicInputMove_preserving p j
  have hBoth : ∀ᵐ x ∂dyadicOuterLaw B I,
      (∀ i j,D x j=D x i→j=i) ∧ (∀ i j,D (g x) j=D (g x) i→j=i) :=
    hDistinct.and (hg.quasiMeasurePreserving.tendsto_ae.eventually hDistinct)
  have hState := (Measure.quasiMeasurePreserving_fst (μ:=dyadicOuterLaw B I)
    (ν:=finiteUniform K)).tendsto_ae.eventually hBoth
  have hPointwise : ∀ᵐ t ∂nativeSliceLaw B I K,
      r (nativeDecoratedObservation H t,fun n=>nativeSlotDigit n t)=
        nativeDecoratedObservation H (nativeSliceMove p c hc j t) ∧
      s (nativeDecoratedObservation H (nativeSliceMove p c hc j t),fun n=>nativeSlotDigit n t)=
        nativeDecoratedObservation H t := by
    filter_upwards [hState] with t ht
    exact hExact t.1 t.2 (ht.1 t.2) (ht.2 (c j t.1 t.2))
  exact ⟨r,s,hr,hs,hPointwise.mono (fun _ h=>h.1.symm),hPointwise.mono (fun _ h=>h.2.symm)⟩

/-- The calibration of a physical finite-roster dyadic system, with its
true original observation and already selected gap components. -/
theorem nativeSlot_calibration_from_actual_components
    {C : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (p : P→B≃B) (c : DyadicMoveIndex I P→DyadicInput B I→Equiv.Perm K)
    (hc : ∀ j,Measurable (c j))
    (E : Y→Y→Prop) (hE : Equivalence E) (hEB : MeasurableSet {z : Y×Y | E z.1 z.2})
    (hCount : ∀ y,{z | E y z}.Countable)
    (D : DyadicInput B I→K→Y) (hD : ∀ i,Measurable (fun x=>D x i))
    (hDistinct : ∀ᵐ x ∂dyadicOuterLaw B I,∀ i j,D x j=D x i→j=i)
    (hMatch : ∀ j,∀ᵐ x ∂dyadicOuterLaw B I,
      ∀ i,E (D x i) (D (dyadicInputMove p j x) (c j x i)))
    (H : NativeSliceState B I K→Y×Z) (hH : Measurable H)
    (hHRead : ∀ x i,(H (x,i)).1=D x i)
    (L : (Y×Z)→C) (hL : Measurable L) (A : ℝ) (hA : 0≤A)
    (hGap : ∀ i : C,
      let η := observedOffsetComponent (nativeSliceOffsetLaw B I K) H L i
      IsProbabilityMeasure η ∧ (∀ j,MeasurePreserving (nativeSliceOffsetMove p c hc j) η η) ∧
      ScalarSpectralGap η (Finset.univ.image (fun j=>⇑(nativeSliceOffsetMove p c hc j))) A) :
    ∃ T : ℕ→(Y×Z)→ℝ,(∀ n,Measurable (T n)) ∧ (∀ n z,T n z∈Icc 0 1) ∧
      ObservedShiftBudget (nativeSliceLaw B I K)
        (finiteDigitFiltration (nativeDecoratedObservation H) nativeSlotDigit
          (nativeDecoratedObservation_measurable hH) nativeSlotDigit_measurable)
        nativeSlotDigit (fun n=>T n ∘ H) := by
  let _ := nonemptyNonzeroBinaryVector I
  let : IsProbabilityMeasure (nativeSliceLaw B I K) :=
    inferInstanceAs (IsProbabilityMeasure ((dyadicOuterLaw B I).prod (finiteUniform K)))
  let μ := nativeSliceLaw B I K
  let O := nativeDecoratedObservation H
  let F : (Y×Z)×B→Y := Prod.fst ∘ Prod.fst
  let R : ((Y×Z)×B)→((Y×Z)×B)→Prop := fun a b=>E (F a) (F b)
  have hF : Measurable F := measurable_fst.comp measurable_fst
  have hRB : MeasurableSet {z : ((Y×Z)×B)×((Y×Z)×B) | R z.1 z.2} :=
    (hF.prodMap hF) hEB
  have hRC (x : (Y×Z)×B) : {z | R x z}.Countable := by
    have h := ((hCount (F x)).prod (Set.to_countable (univ : Set Z))).prod
      (Set.to_countable (univ : Set B))
    apply h.mono
    intro y hy
    change y ∈ ({z | E (F x) z} ×ˢ (univ : Set Z)) ×ˢ (univ : Set B)
    exact Set.mem_prod.mpr ⟨Set.mem_prod.mpr ⟨hy,mem_univ _⟩,mem_univ _⟩
  have hEquiv (j : DyadicMoveIndex I P) : ∀ᵐ x ∂μ,R (O x) (O (nativeSliceMove p c hc j x)) := by
    have hState := (Measure.quasiMeasurePreserving_fst (μ:=dyadicOuterLaw B I)
      (ν:=finiteUniform K)).tendsto_ae.eventually (hMatch j)
    filter_upwards [hState] with x hx
    change E (H (x.1,x.2)).1 (H (dyadicInputMove p j x.1,c j x.1 x.2)).1
    rw [hHRead,hHRead]
    exact hx x.2
  choose r s hr hs hR hS using
    (fun j=>nativeSlotObservation_recovery p c hc j D hD hDistinct H hH hHRead)
  let Q : PhysicalDigitCalibrationInput (J:=DyadicMoveIndex I P) (C:=C) μ H O nativeSlotDigit :=
    { directionLaw := finiteUniform (NonzeroBinaryVector I)
      directionProbability := inferInstance
      directionPositive := fun v=>by simp [finiteUniform_singleton,ENNReal.inv_pos]
      move := fun j=>nativeSliceMove p c hc j
      movePreserving := nativeSliceMove_preserving p c hc
      affine := nativeSliceMove_affineReadback p c hc
      lift := nativeSliceOffsetMove p c hc
      exactLift := nativeSliceOffsetMove_affineOffset p c hc
      relation := R
      relationBorel := hRB
      relationEquiv := ⟨fun _=>hE.refl _,fun h=>hE.symm h,fun h k=>hE.trans h k⟩
      relationCountable := hRC
      observationEquivalent := hEquiv
      recoverMoved := r
      recoverOriginal := s
      recoverMovedMeasurable := hr
      recoverOriginalMeasurable := hs
      recoverMovedExact := hR
      recoverOriginalExact := hS
      component := L
      componentMeasurable := hL
      componentProbability := fun i=>(hGap i).1
      componentPreserving := fun i=>(hGap i).2.1
      gapBound := A
      gapNonnegative := hA
      componentGap := fun i=>(hGap i).2.2 }
  exact Q.produces_observed_shift_budget (nativeDecoratedObservation_measurable hH)
    nativeSlotDigit_measurable

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativeSlotObservation_recovery
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativeSlot_calibration_from_actual_components


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.InvariantChoice.FiniteLiftGap
open InvariantsUniversality.InvariantChoice.SpectralStraightening

variable {B I P K Y : Type*}
  [Fintype I] [Nontrivial I] [Fintype P]
  [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
  [Fintype K] [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)]
  [MeasurableSpace Y]

/-- First choose the actual lift and its true components. A subsequent
observer may record these components jointly with other systems' labels. -/
theorem nativeSlot_choose_actual_observed_components
    (p : P→B≃B) (hp : ∀ b b',∃ j,p j b=b')
    (E : Y→Y→Prop) (hE : Equivalence E) (hEB : MeasurableSet {z : Y×Y | E z.1 z.2})
    (D : DyadicInput B I→K→Y) (hD : ∀ i,Measurable (fun x=>D x i))
    (hDistinct : ∀ᵐ x ∂dyadicOuterLaw B I,∀ i j,E (D x i) (D x j)→i=j)
    (hBank : ∀ j : DyadicMoveIndex I P, ∀ᵐ x ∂dyadicOuterLaw B I,
      ∀ i,∃ k,E (D x i) (D (dyadicInputMove p j x) k))
    (hSize : Fintype.card K < 2^Fintype.card I-2) :
    ∃ (c : DyadicMoveIndex I P→DyadicInput B I→Equiv.Perm K)
      (hc : ∀ j,Measurable (c j)) (n : ℕ) (lab : NativeSliceState B I K→Fin n) (A : ℝ),
      0<n ∧ n≤Fintype.card K ∧ Measurable lab ∧ 0<A ∧
      (∀ j,∀ᵐ x ∂dyadicOuterLaw B I,
        ∀ i,E (D x i) (D (dyadicInputMove p j x) (c j x i))) ∧
      ∀ i : Fin n,
        let η := normalizedRestriction (nativeSliceOffsetLaw B I K) {z | lab z.1=i}
        IsProbabilityMeasure η ∧ (∀ j,MeasurePreserving (nativeSliceOffsetMove p c hc j) η η) ∧
          ScalarSpectralGap η (Finset.univ.image (fun j=>⇑(nativeSliceOffsetMove p c hc j))) A := by
  have hC (j : DyadicMoveIndex I P) :=
    finite_roster_matching_preserves_every_label (dyadicOuterLaw B I) E hE hEB D hD
      (dyadicInputMove p j) (dyadicInputMove_preserving p j) hDistinct (hBank j)
  choose c hc hM using hC
  obtain ⟨n,lab,hn,hnK,hLab,A,hA,hGap⟩ :=
    native_slice_observed_components_from_10_A_4 p hp c hc hSize
  exact ⟨c,hc,n,lab,A,hn,hnK,hLab,hA,fun j=>(hM j).mono (fun _ h=>h.1),hGap⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativeSlot_choose_actual_observed_components


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.InvariantChoice.FiniteLiftGap
open InvariantsUniversality.InvariantChoice.SpectralStraightening

variable {B I P K Y : Type*}
  [Fintype I] [Nontrivial I] [Fintype P]
  [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] [StandardBorelSpace B]
  [Fintype K] [Nonempty K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)]
  [MeasurableSpace Y] [StandardBorelSpace Y]

/-- Fix one actual native system and all its Borel component labels.
After a common tagged observation is chosen, its calibration holds
with that observation itself, not a smaller substituted experiment. -/
theorem nativeSlot_prepare_actual_calibration
    (p : P→B≃B) (hp : ∀ b b',∃ j,p j b=b')
    (E : Y→Y→Prop) (hE : Equivalence E) (hEB : MeasurableSet {z : Y×Y | E z.1 z.2})
    (hCount : ∀ y,{z | E y z}.Countable)
    (D : DyadicInput B I→K→Y) (hD : ∀ i,Measurable (fun x=>D x i))
    (hDistinct : ∀ᵐ x ∂dyadicOuterLaw B I,∀ i j,E (D x i) (D x j)→i=j)
    (hBank : ∀ j : DyadicMoveIndex I P, ∀ᵐ x ∂dyadicOuterLaw B I,
      ∀ i,∃ k,E (D x i) (D (dyadicInputMove p j x) k))
    (hSize : Fintype.card K < 2^Fintype.card I-2) :
    ∃ (m : ℕ) (lab : NativeSliceState B I K→Fin m),0<m∧m≤Fintype.card K∧Measurable lab∧
      ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] [Countable Z]
        (H : NativeSliceState B I K→Y×Z) (hH : Measurable H)
        (_ : ∀ x i,(H (x,i)).1=D x i)
        (L : (Y×Z)→Fin m) (_ : Measurable L) (_ : ∀ x,L (H x)=lab x),
        ∃ T : ℕ→(Y×Z)→ℝ,(∀ n,Measurable (T n)) ∧ (∀ n z,T n z∈Icc 0 1) ∧
          ObservedShiftBudget (nativeSliceLaw B I K)
            (finiteDigitFiltration (nativeDecoratedObservation H) nativeSlotDigit
              (nativeDecoratedObservation_measurable hH) nativeSlotDigit_measurable)
            nativeSlotDigit (fun n=>T n ∘ H) := by
  obtain ⟨c,hc,m,lab,A,hm,hmK,hLab,hA,hMatch,hGap⟩ :=
    nativeSlot_choose_actual_observed_components p hp E hE hEB D hD hDistinct hBank hSize
  have hDistinctRep : ∀ᵐ x ∂dyadicOuterLaw B I,∀ i j,D x j=D x i→j=i := by
    filter_upwards [hDistinct] with x hx i j h
    apply hx j i
    rw [h]
    exact hE.refl _
  refine ⟨m,lab,hm,hmK,hLab,?_⟩
  intro Z _ _ _ H hH hRead L hL hLRead
  exact nativeSlot_calibration_from_actual_components p c hc E hE hEB hCount D hD
    hDistinctRep hMatch H hH hRead L hL A hA.le (fun i=>by
      simpa only [observedOffsetComponent,normalizedRestriction,hLRead] using hGap i)

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativeSlot_prepare_actual_calibration


open Set Filter Topology MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.InvariantChoice.FiniteLiftGap
open InvariantsUniversality.JPCube (Cantor)

variable {I K Y : Type*} [Fintype I] [Nontrivial I] [Fintype K] [Nonempty K]
  [MeasurableSpace K] [MeasurableSingletonClass K]
  [MeasurableSpace (Equiv.Perm K)] [MeasurableSingletonClass (Equiv.Perm K)]
  [MeasurableSpace Y] [StandardBorelSpace Y]

def originalFiniteRosterObservation (D : (I→Cantor)→K→Y) :
    ((I→Cantor)×K)→Y := fun x=>D x.1 x.2

omit [Fintype I] [Nontrivial I] [Nonempty K] [MeasurableSpace (Equiv.Perm K)]
  [MeasurableSingletonClass (Equiv.Perm K)] [StandardBorelSpace Y] in
theorem originalFiniteRosterObservation_measurable (D : (I→Cantor)→K→Y)
    (hD : ∀ i,Measurable (fun x=>D x i)) : Measurable (originalFiniteRosterObservation D) := by
  intro s hs
  have e : originalFiniteRosterObservation D ⁻¹' s =
      ⋃ i : K,((fun x : (I→Cantor)×K=>D x.1 i) ⁻¹' s) ∩ Prod.snd ⁻¹'{i} := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨x.2,hx,rfl⟩
    · intro hx
      obtain ⟨i,hi,he⟩:=mem_iUnion.mp hx
      change x.2=i at he
      change D x.1 x.2∈s
      rwa [he]
  rw [e]
  exact MeasurableSet.iUnion (fun i=>(((hD i).comp measurable_fst) hs).inter
    (measurable_snd (measurableSet_singleton i)))

/-- Preservation of the real roster on the printed finite family of
native input moves, applied before or after actual dyadic reblocking. -/
def NativeInputMovesPreserveRoster {B J : Type*}
    [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype J] (E : Y→Y→Prop) (D : DyadicInput B J→K→Y) : Prop :=
  ∀ j : DyadicMoveIndex J (Equiv.Perm B),∀ᵐ x ∂dyadicOuterLaw B J,
    ∀ i,∃ k,E (D x i) (D (dyadicInputMove id j x) k)

theorem allNativePrefixPermutations_transitive {B : Type*} (b b' : B) :
    ∃ p : Equiv.Perm B,id p b=b' := by
  classical
  exact ⟨Equiv.swap b b',Equiv.swap_apply_left b b'⟩

variable (D : (I→Cantor)→K→Y)

def nativeSingleRoster : DyadicInput Unit I→K→Y := fun x=>D x.2

def nativePairedRoster (o : ℕ) : DyadicInput (NativeInitial o I) (I×Bool)→K→Y :=
  fun x=>D ((nativeTapeReblock o).symm x)

private theorem nativeObservedBudget_replaceEnumeration {A V : Type*} [m : MeasurableSpace A]
    [AddGroup V] {f g : Fintype V} {μ : Measure A} {F : Filtration ℕ m}
    {X : ℕ→A→V} {t : ℕ→A→ℝ}
    (h : @ObservedShiftBudget A V m f _ μ F X t) :
    @ObservedShiftBudget A V m g _ μ F X t :=
  (Subsingleton.elim f g) ▸ h

set_option maxHeartbeats 1200000 in
/-- With the actual three finite symmetry families, the physical
measure/observable part of finite slices has no input posterior bound.
The degree-theoretic interpretation, in particular oracle decoding, is
separate. -/
theorem native_finite_roster_atoms_or_countable_fibers
    (E : Y→Y→Prop) (hE : Equivalence E) (hEB : MeasurableSet {z : Y×Y | E z.1 z.2})
    (hCount : ∀ y,{z | E y z}.Countable)
    (hD : ∀ i,Measurable (fun x=>D x i))
    (hDistinct : ∀ᵐ x ∂dyadicVectorHaar I,∀ i j,E (D x i) (D x j)→i=j)
    (hSingle : NativeInputMovesPreserveRoster E (nativeSingleRoster D))
    (hPaired : ∀ o : Fin 2,NativeInputMovesPreserveRoster E (nativePairedRoster D o.1))
    (hSize : Fintype.card K < 2^Fintype.card I-2) :
    let μ := (dyadicVectorHaar I).prod (finiteUniform K)
    let F := originalFiniteRosterObservation D
    ∃ G : Set ((I→Cantor)×K),MeasurableSet G ∧ μ Gᶜ=0 ∧
      ∀ y,(μ.map F) {y}=0→(G∩F⁻¹'{y}).Countable := by
  classical
  let F := originalFiniteRosterObservation D
  let μ := (dyadicVectorHaar I).prod (finiteUniform K)
  have hF : Measurable F := originalFiniteRosterObservation_measurable D hD
  have hDsingle (i : K) : Measurable (fun x : DyadicInput Unit I=>nativeSingleRoster D x i) :=
    (hD i).comp measurable_snd
  have hDpaired (o : ℕ) (i : K) :
      Measurable (fun x : DyadicInput (NativeInitial o I) (I×Bool)=>nativePairedRoster D o x i) :=
    (hD i).comp (nativeTapeReblock o).symm.measurable
  have hFstS : MeasurePreserving Prod.snd (dyadicOuterLaw Unit I) (dyadicVectorHaar I) :=
    measurePreserving_snd
  have hDistinctS : ∀ᵐ x ∂dyadicOuterLaw Unit I,
      ∀ i j,E (nativeSingleRoster D x i) (nativeSingleRoster D x j)→i=j :=
    hFstS.quasiMeasurePreserving.tendsto_ae.eventually hDistinct
  have hDistinctP (o : ℕ) : ∀ᵐ x ∂dyadicOuterLaw (NativeInitial o I) (I×Bool),
      ∀ i j,E (nativePairedRoster D o x i) (nativePairedRoster D o x j)→i=j :=
    ((nativeTapeReblock_preserves_fair_product (I:=I) o).symm
      (nativeTapeReblock o)).quasiMeasurePreserving.tendsto_ae.eventually hDistinct
  have hDim : Fintype.card I ≤ Fintype.card (I×Bool) :=
    Fintype.card_le_of_injective (fun i : I=>(i,false)) (fun _ _ e=>congrArg Prod.fst e)
  have hSizeP : Fintype.card K < 2^Fintype.card (I×Bool)-2 :=
    hSize.trans_le (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hDim) 2)
  obtain ⟨n₀,L₀,_,_,hL₀,Cal₀⟩ :=
    nativeSlot_prepare_actual_calibration id (allNativePrefixPermutations_transitive (B:=Unit)) E hE hEB hCount
      (nativeSingleRoster D) hDsingle hDistinctS hSingle hSize
  obtain ⟨n₁,L₁,_,_,hL₁,Cal₁⟩ :=
    nativeSlot_prepare_actual_calibration id (allNativePrefixPermutations_transitive (B:=NativeInitial 0 I)) E hE hEB hCount
      (nativePairedRoster D 0) (hDpaired 0) (hDistinctP 0) (hPaired 0) hSizeP
  obtain ⟨n₂,L₂,_,_,hL₂,Cal₂⟩ :=
    nativeSlot_prepare_actual_calibration id (allNativePrefixPermutations_transitive (B:=NativeInitial 1 I)) E hE hEB hCount
      (nativePairedRoster D 1) (hDpaired 1) (hDistinctP 1) (hPaired 1) hSizeP
  let T := Fin n₀×Fin n₁×Fin n₂
  let H : ((I→Cantor)×K)→Y×T := fun z=>
    (F z,L₀ (singletonTaggedTapeDisplay I K z),
      L₁ (nativeTaggedTapeReblock 0 z),L₂ (nativeTaggedTapeReblock 1 z))
  have hH : Measurable H := hF.prodMk
    ((hL₀.comp (singletonTaggedTapeDisplay I K).measurable).prodMk
      ((hL₁.comp (nativeTaggedTapeReblock 0).measurable).prodMk
        (hL₂.comp (nativeTaggedTapeReblock 1).measurable)))
  have r₀ (x : DyadicInput Unit I) (i : K) :
      (singletonNativeCommonObservation H (x,i)).1=nativeSingleRoster D x i := rfl
  have rₙ (o : ℕ) (x : DyadicInput (NativeInitial o I) (I×Bool)) (i : K) :
      (pairedNativeCommonObservation o H (x,i)).1=nativePairedRoster D o x i := rfl
  obtain ⟨t₀,ht₀,hb₀,hS₀⟩:=
    Cal₀ T (singletonNativeCommonObservation H) (singletonNativeCommonObservation_measurable hH)
      r₀ (fun y=>y.2.1) (measurable_fst.comp measurable_snd) (fun x=>
        congrArg L₀ ((singletonTaggedTapeDisplay I K).apply_symm_apply x))
  obtain ⟨t₁,ht₁,hb₁,hS₁⟩:=
    Cal₁ T (pairedNativeCommonObservation 0 H) (pairedNativeCommonObservation_measurable 0 hH)
      (rₙ 0) (fun y=>y.2.2.1) (measurable_fst.comp (measurable_snd.comp measurable_snd)) (fun x=>
        congrArg L₁ ((nativeTaggedTapeReblock 0).apply_symm_apply x))
  obtain ⟨t₂,ht₂,hb₂,hS₂⟩:=
    Cal₂ T (pairedNativeCommonObservation 1 H) (pairedNativeCommonObservation_measurable 1 hH)
      (rₙ 1) (fun y=>y.2.2.2) (measurable_snd.comp (measurable_snd.comp measurable_snd)) (fun x=>
        congrArg L₂ ((nativeTaggedTapeReblock 1).apply_symm_apply x))
  let U : ThreeNativeSliceProfiles H hH :=
    { single := t₀
      pair := Fin.cases t₁ (fun _=>t₂)
      singleMeasurable := ht₀
      pairMeasurable := fun o=>Fin.cases ht₁ (fun _=>ht₂) o
      singleBounded := hb₀
      pairBounded := fun o=>Fin.cases hb₁ (fun _=>hb₂) o
      singleNative := hS₀
      pairNative := fun o=>by
         refine Fin.cases ?_ (fun j=>?_) o
         · exact nativeObservedBudget_replaceEnumeration hS₁
         · have he : j=(0:Fin 1) := Subsingleton.elim _ _
           subst j
           exact nativeObservedBudget_replaceEnumeration hS₂ }
  obtain ⟨G,hG,h₀,hOne⟩:=native_three_profiles_atom_or_countable_actual_fibers H hH U
  refine ⟨G,hG,h₀,?_⟩
  intro y hy
  have hEach (t : T) : (G∩H⁻¹'{(y,t)}).Countable := by
    apply hOne
    rw [Measure.map_apply hH (measurableSet_singleton _)]
    have hZero : μ (F⁻¹'{y})=0 := by rwa [←Measure.map_apply hF (measurableSet_singleton _)]
    refine measure_mono_null (fun x hx=>?_ ) hZero
    exact congrArg Prod.fst (show H x=(y,t) from hx)
  apply (Set.countable_iUnion hEach).mono
  intro x hx
  refine mem_iUnion.mpr ⟨(H x).2, ?_⟩
  change x∈G ∧ H x=(y,(H x).2)
  exact ⟨hx.1,Prod.ext (show F x=y from hx.2) rfl⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.native_finite_roster_atoms_or_countable_fibers

end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end ActualNativePosteriorStock

section ActualIndependentDecoderStock

/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau
-/


/-!
# The maximal reduction of a word in a free group

## Main declarations

* `FreeGroup.reduce`: the maximal reduction of a word in a free group
* `FreeGroup.norm`: the length of the maximal reduction of a word in a free group

-/

namespace FreeGroup

variable {α : Type*}
variable {L L₁ L₂ L₃ L₄ : List (α × Bool)}

section Reduce

variable [DecidableEq α]

/-- The maximal reduction of a word. It is computable
iff `α` has decidable equality. -/
@[to_additive
/-- The maximal reduction of a word. It is computable iff `α` has decidable equality. -/]
def reduce : (L : List (α × Bool)) → List (α × Bool) :=
  List.rec [] fun hd1 _tl1 ih =>
    List.casesOn ih [hd1] fun hd2 tl2 =>
      if hd1.1 = hd2.1 ∧ hd1.2 = not hd2.2 then tl2 else hd1 :: hd2 :: tl2

@[to_additive (attr := simp)] lemma reduce_nil : reduce ([] : List (α × Bool)) = [] := rfl
@[to_additive] lemma reduce_singleton (s : α × Bool) : reduce [s] = [s] := rfl

@[to_additive (attr := simp)]
theorem reduce.cons (x) :
    reduce (x :: L) =
      List.casesOn (reduce L) [x] fun hd tl =>
        if x.1 = hd.1 ∧ x.2 = not hd.2 then tl else x :: hd :: tl :=
  rfl

@[to_additive (attr := simp)]
theorem reduce_replicate (n : ℕ) (x : α × Bool) :
    reduce (.replicate n x) = .replicate n x := by
  induction n with
  | zero => simp [reduce]
  | succ n ih =>
    rw [List.replicate_succ, reduce.cons, ih]
    cases n with
    | zero => simp
    | succ n => simp [List.replicate_succ]

/-- The first theorem that characterises the function `reduce`: a word reduces to its maximal
  reduction. -/
@[to_additive /-- The first theorem that characterises the function `reduce`: a word reduces to its
  maximal reduction. -/]
theorem reduce.red : Red L (reduce L) := by
  induction L with
  | nil => simpa using .refl
  | cons hd1 tl1 ih =>
    dsimp
    revert ih
    generalize htl : reduce tl1 = TL
    intro ih
    cases TL with
    | nil => exact Red.cons_cons ih
    | cons hd2 tl2 =>
      dsimp only
      split_ifs with h
      · cases hd1
        cases hd2
        cases h
        dsimp at *
        subst_vars
        apply Red.trans (Red.cons_cons ih)
        exact Red.Step.cons_not_rev.to_red
      · exact Red.cons_cons ih

@[to_additive]
theorem reduce.not {p : Prop} :
    ∀ {L₁ L₂ L₃ : List (α × Bool)} {x b}, reduce L₁ = L₂ ++ (x, b) :: (x, !b) :: L₃ → p
  | [], L2, L3, _, _ => fun h => by cases L2 <;> injections
  | (x, b) :: L1, L2, L3, x', b' => by
    dsimp
    cases r : reduce L1 with
    | nil =>
      dsimp; intro h
      exfalso
      have := congr($(h).length)
      grind
    | cons hd tail =>
      obtain ⟨y, c⟩ := hd
      dsimp only
      split_ifs with h <;> intro H
      · rw [H] at r
        exact @reduce.not _ L1 ((y, c) :: L2) L3 x' b' r
      rcases L2 with (_ | ⟨a, L2⟩)
      · injections; subst_vars
        simp at h
      · refine @reduce.not _ L1 L2 L3 x' b' ?_
        rw [List.cons_append] at H
        injection H with _ H
        rw [r, H]

/-- The second theorem that characterises the function `reduce`: the maximal reduction of a word
only reduces to itself. -/
@[to_additive /-- The second theorem that characterises the function `reduce`: the maximal
  reduction of a word only reduces to itself. -/]
theorem reduce.min (H : Red (reduce L₁) L₂) : reduce L₁ = L₂ := by
  induction H with
  | refl => rfl
  | tail _ H1 H2 =>
    obtain ⟨L4, L5, x, b⟩ := H1
    exact reduce.not H2

/-- `reduce` is idempotent, i.e. the maximal reduction of the maximal reduction of a word is the
  maximal reduction of the word. -/
@[to_additive (attr := simp) /-- `reduce` is idempotent, i.e. the maximal reduction of the maximal
  reduction of a word is the maximal reduction of the word. -/]
theorem reduce.idem : reduce (reduce L) = reduce L :=
  Eq.symm <| reduce.min reduce.red

@[to_additive]
theorem reduce.Step.eq (H : Red.Step L₁ L₂) : reduce L₁ = reduce L₂ :=
  let ⟨_L₃, HR13, HR23⟩ := Red.church_rosser reduce.red (reduce.red.head H)
  (reduce.min HR13).trans (reduce.min HR23).symm

/-- If a word reduces to another word, then they have a common maximal reduction. -/
@[to_additive /-- If a word reduces to another word, then they have a common maximal reduction. -/]
theorem reduce.eq_of_red (H : Red L₁ L₂) : reduce L₁ = reduce L₂ :=
  let ⟨_L₃, HR13, HR23⟩ := Red.church_rosser reduce.red (Red.trans H reduce.red)
  (reduce.min HR13).trans (reduce.min HR23).symm

alias red.reduce_eq := reduce.eq_of_red

alias freeAddGroup.red.reduce_eq := FreeAddGroup.reduce.eq_of_red

@[to_additive]
theorem Red.reduce_right (h : Red L₁ L₂) : Red L₁ (reduce L₂) :=
  reduce.eq_of_red h ▸ reduce.red

@[to_additive]
theorem Red.reduce_left (h : Red L₁ L₂) : Red L₂ (reduce L₁) :=
  (reduce.eq_of_red h).symm ▸ reduce.red

/-- If two words correspond to the same element in the free group, then they
have a common maximal reduction. This is the proof that the function that sends
an element of the free group to its maximal reduction is well-defined. -/
@[to_additive /-- If two words correspond to the same element in the additive free group, then they
  have a common maximal reduction. This is the proof that the function that sends an element of the
  free group to its maximal reduction is well-defined. -/]
theorem reduce.sound (H : mk L₁ = mk L₂) : reduce L₁ = reduce L₂ :=
  let ⟨_L₃, H13, H23⟩ := Red.exact.1 H
  (reduce.eq_of_red H13).trans (reduce.eq_of_red H23).symm

/-- If two words have a common maximal reduction, then they correspond to the same element in the
  free group. -/
@[to_additive /-- If two words have a common maximal reduction, then they correspond to the same
  element in the additive free group. -/]
theorem reduce.exact (H : reduce L₁ = reduce L₂) : mk L₁ = mk L₂ :=
  Red.exact.2 ⟨reduce L₂, H ▸ reduce.red, reduce.red⟩

/-- A word and its maximal reduction correspond to the same element of the free group. -/
@[to_additive /-- A word and its maximal reduction correspond to the same element of the additive
  free group. -/]
theorem reduce.self : mk (reduce L) = mk L :=
  reduce.exact reduce.idem

/-- If words `w₁ w₂` are such that `w₁` reduces to `w₂`, then `w₂` reduces to the maximal reduction
  of `w₁`. -/
@[to_additive /-- If words `w₁ w₂` are such that `w₁` reduces to `w₂`, then `w₂` reduces to the
  maximal reduction of `w₁`. -/]
theorem reduce.rev (H : Red L₁ L₂) : Red L₂ (reduce L₁) :=
  (reduce.eq_of_red H).symm ▸ reduce.red

/-- The function that sends an element of the free group to its maximal reduction. -/
@[to_additive /-- The function that sends an element of the additive free group to its maximal
  reduction. -/]
def toWord : FreeGroup α → List (α × Bool) :=
  Quot.lift reduce fun _L₁ _L₂ H => reduce.Step.eq H

@[to_additive]
theorem mk_toWord : ∀ {x : FreeGroup α}, mk (toWord x) = x := by rintro ⟨L⟩; exact reduce.self

@[to_additive]
theorem toWord_injective : Function.Injective (toWord : FreeGroup α → List (α × Bool)) := by
  rintro ⟨L₁⟩ ⟨L₂⟩; exact reduce.exact

@[to_additive (attr := simp)]
theorem toWord_inj {x y : FreeGroup α} : toWord x = toWord y ↔ x = y :=
  toWord_injective.eq_iff

@[to_additive (attr := simp)]
theorem toWord_mk : (mk L₁).toWord = reduce L₁ :=
  rfl

@[to_additive (attr := simp)]
theorem toWord_of (a : α) : (of a).toWord = [(a, true)] :=
  rfl

@[to_additive (attr := simp)]
theorem reduce_toWord : ∀ x : FreeGroup α, reduce (toWord x) = toWord x := by
  rintro ⟨L⟩
  exact reduce.idem

@[to_additive (attr := simp)]
theorem toWord_one : (1 : FreeGroup α).toWord = [] :=
  rfl

@[to_additive]
theorem toWord_mul (x y : FreeGroup α) : toWord (x * y) = reduce (toWord x ++ toWord y) := by
  rw [← mk_toWord (x := x), ← mk_toWord (x := y)]
  simp

@[to_additive]
theorem toWord_pow (x : FreeGroup α) (n : ℕ) :
    toWord (x ^ n) = reduce (List.replicate n x.toWord).flatten := by
  rw [← mk_toWord (x := x)]
  simp

@[to_additive (attr := simp)]
theorem toWord_eq_nil_iff {x : FreeGroup α} : x.toWord = [] ↔ x = 1 :=
  toWord_injective.eq_iff' toWord_one

@[to_additive]
theorem reduce_invRev {w : List (α × Bool)} : reduce (invRev w) = invRev (reduce w) := by
  apply reduce.min
  rw [← red_invRev_iff, invRev_invRev]
  apply Red.reduce_left
  have : Red (invRev (invRev w)) (invRev (reduce (invRev w))) := reduce.red.invRev
  rwa [invRev_invRev] at this

@[to_additive (attr := simp)]
theorem toWord_inv (x : FreeGroup α) : x⁻¹.toWord = invRev x.toWord := by
  rcases x with ⟨L⟩
  rw [quot_mk_eq_mk, inv_mk, toWord_mk, toWord_mk, reduce_invRev]

@[to_additive (attr := simp)]
theorem toWord_of_pow (a : α) (n : ℕ) : (of a ^ n).toWord = List.replicate n (a, true) := by
  rw [of, pow_mk, List.flatten_replicate_singleton, toWord]
  exact reduce_replicate _ _

@[to_additive (attr := simp)]
theorem toWord_of_zpow (a : α) (n : ℤ) :
    (of a ^ n).toWord = List.replicate n.natAbs (a, decide (0 ≤ n)) := by
  by_cases! hn : 0 ≤ n
  · lift n to ℕ using hn
    simp
  · rw [zpow_eq_inv_pow_natAbs _ (le_of_lt hn)]
    simp [FreeGroup.invRev, hn]

@[to_additive]
theorem reduce_append_reduce_reduce : reduce (reduce L₁ ++ reduce L₂) = reduce (L₁ ++ L₂) := by
  rw [← toWord_mk (L₁ := L₁ ++ L₂), ← mul_mk, toWord_mul, toWord_mk, toWord_mk]

@[to_additive]
theorem reduce_cons_reduce (a : α × Bool) : reduce (a :: reduce L) = reduce (a :: L) := by
  simp

@[to_additive]
theorem reduce_invRev_left_cancel : reduce (invRev L ++ L) = [] := by
  simp [← toWord_mk, ← mul_mk, ← inv_mk]

open List -- for <+ notation

@[to_additive]
lemma toWord_mul_sublist (x y : FreeGroup α) : (x * y).toWord <+ x.toWord ++ y.toWord := by
  refine Red.sublist ?_
  have : x * y = FreeGroup.mk (x.toWord ++ y.toWord) := by
    rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
  rw [this]
  exact FreeGroup.reduce.red

/-- **Constructive Church-Rosser theorem** (compare `FreeGroup.Red.church_rosser`). -/
@[to_additive
/-- **Constructive Church-Rosser theorem** (compare `FreeAddGroup.Red.church_rosser`). -/]
def reduce.churchRosser (H12 : Red L₁ L₂) (H13 : Red L₁ L₃) : { L₄ // Red L₂ L₄ ∧ Red L₃ L₄ } :=
  ⟨reduce L₁, reduce.rev H12, reduce.rev H13⟩

@[to_additive]
instance : DecidableEq (FreeGroup α) :=
  toWord_injective.decidableEq

-- TODO @[to_additive] doesn't succeed, possibly due to a bug
--    FreeGroup.Red.decidableRel and FreeAddGroup.Red.decidableRel do not generate the same number
--    of equation lemmas.
instance Red.decidableRel : DecidableRel (@Red α)
  | [], [] => isTrue Red.refl
  | [], _hd2 :: _tl2 => isFalse fun H => List.noConfusion rfl (heq_of_eq (Red.nil_iff.1 H))
  | (x, b) :: tl, [] =>
    match Red.decidableRel tl [(x, not b)] with
    | isTrue H => isTrue <| Red.trans (Red.cons_cons H) (@Red.Step.not _ [] [] _ _).to_red
    | isFalse H => isFalse fun H2 => H <| Red.cons_nil_iff_singleton.1 H2
  | (x1, b1) :: tl1, (x2, b2) :: tl2 =>
    if h : (x1, b1) = (x2, b2) then
      match Red.decidableRel tl1 tl2 with
      | isTrue H => isTrue <| h ▸ Red.cons_cons H
      | isFalse H => isFalse fun H2 => H <| (Red.cons_cons_iff _).1 <| h.symm ▸ H2
    else
      match Red.decidableRel tl1 ((x1, ! b1) :: (x2, b2) :: tl2) with
      | isTrue H => isTrue <| (Red.cons_cons H).tail Red.Step.cons_not
      | isFalse H => isFalse fun H2 => H <| Red.inv_of_red_of_ne h H2

/-- A list containing every word that `w₁` reduces to. -/
def Red.enum (L₁ : List (α × Bool)) : List (List (α × Bool)) :=
  List.filter (Red L₁) (List.sublists L₁)

theorem Red.enum.sound (H : L₂ ∈ List.filter (Red L₁) (List.sublists L₁)) : Red L₁ L₂ :=
  of_decide_eq_true (@List.of_mem_filter _ _ L₂ _ H)

theorem Red.enum.complete (H : Red L₁ L₂) : L₂ ∈ Red.enum L₁ :=
  List.mem_filter_of_mem (List.mem_sublists.2 <| Red.sublist H) (decide_eq_true H)

instance (L₁ : List (α × Bool)) : Fintype { L₂ // Red L₁ L₂ } :=
  Fintype.subtype (List.toFinset <| Red.enum L₁) fun _L₂ =>
    ⟨fun H => Red.enum.sound <| List.mem_toFinset.1 H, fun H =>
      List.mem_toFinset.2 <| Red.enum.complete H⟩

@[to_additive]
theorem IsReduced.reduce_eq (h : IsReduced L) : reduce L = L := by
  rw [← h.red_iff_eq]
  exact reduce.red

@[to_additive]
theorem IsReduced.of_reduce_eq (h : reduce L = L) : IsReduced L := by
  rw [IsReduced, List.isChain_iff_forall_rel_of_append_cons_cons]
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ l₁ l₂ hl rfl
  rw [eq_comm, ← Bool.ne_not]
  rintro rfl
  exact reduce.not (h.trans hl)

@[to_additive]
theorem isReduced_iff_reduce_eq : IsReduced L ↔ reduce L = L where
  mp h := h.reduce_eq
  mpr := .of_reduce_eq

@[to_additive]
theorem isReduced_toWord {x : FreeGroup α} : IsReduced x.toWord := by
  simp [isReduced_iff_reduce_eq]

@[to_additive]
theorem toWord_mk_mul_eq (a : α) (b : Bool) (x : FreeGroup α) :
    (mk [⟨a, b⟩] * x).toWord =
      if x.toWord.head? = some ⟨a, !b⟩ then x.toWord.tail else ⟨a, b⟩ :: x.toWord := by
  simp [toWord_mul]
  cases x.toWord
  · simp
  · simp [Prod.eq_iff_fst_eq_snd_eq]
    grind

@[to_additive]
theorem toWord_mul_mk_eq (a : α) (b : Bool) (x : FreeGroup α) :
    (x * mk [⟨a, b⟩]).toWord =
      if x.toWord.getLast? = some ⟨a, !b⟩ then x.toWord.dropLast else x.toWord.concat ⟨a, b⟩ := by
  ext
  rw [show x * mk [⟨a, b⟩] = ((mk [⟨a, b⟩])⁻¹ * x⁻¹)⁻¹ by simp, toWord_inv]
  simp [invRev, toWord_mk_mul_eq]
  split_ifs <;> simp <;> grind


end Reduce
end FreeGroup
/-
Copyright (c) 2025 Bernhard Reinke. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Amir Livne Bar-on, Bernhard Reinke
-/


/-!
# Cyclically reduced words in free groups

This file defines some extra lemmas for free groups, in particular about cyclically reduced words.
We show that free groups are (strongly) torsion-free in the sense of `IsMulTorsionFree`, i.e.,
taking powers by every non-zero element `n : ℕ` is injective.

## Main declarations

* `FreeGroup.IsCyclicallyReduced`: the predicate for cyclically reduced words

-/

open List

universe u

variable {α : Type u}
namespace FreeGroup

variable {L L₁ L₂ L₃ : List (α × Bool)}

/-- Predicate asserting that the word `L` is cyclically reduced, i.e., it is reduced and furthermore
the first and the last letter of the word do not cancel. The empty word is by convention also
cyclically reduced. -/
@[to_additive /-- Predicate asserting that the word `L` is cyclically reduced, i.e., it is reduced
and furthermore the first and the last letter of the word do not cancel. The empty word is by
convention also cyclically reduced. -/]
def IsCyclicallyReduced (L : List (α × Bool)) : Prop :=
  IsReduced L ∧ ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, a.1 = b.1 → a.2 = b.2

@[to_additive]
theorem isCyclicallyReduced_iff :
    IsCyclicallyReduced L ↔
    IsReduced L ∧ ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, a.1 = b.1 → a.2 = b.2 := Iff.rfl

@[to_additive]
theorem isCyclicallyReduced_cons_append_iff {a b : α × Bool} :
    IsCyclicallyReduced (b :: L ++ [a]) ↔
    IsReduced (b :: L ++ [a]) ∧ (a.1 = b.1 → a.2 = b.2) := by
  rw [isCyclicallyReduced_iff, List.getLast?_concat]
  simp

namespace IsCyclicallyReduced

@[to_additive (attr := simp)]
protected theorem nil : IsCyclicallyReduced ([] : List (α × Bool)) := by
  simp [IsCyclicallyReduced]

@[to_additive (attr := simp)]
protected theorem singleton {x : (α × Bool)} : IsCyclicallyReduced [x] := by
  simp [IsCyclicallyReduced]


@[to_additive]
theorem isReduced (h : IsCyclicallyReduced L) : IsReduced L := h.1

@[to_additive]
theorem flatten_replicate (h : IsCyclicallyReduced L) (n : ℕ) :
    IsCyclicallyReduced (List.replicate n L).flatten := by match n, L with
  | 0, _ => simp
  | n + 1, [] => simp
  | n + 1, (head :: tail) =>
    rw [isCyclicallyReduced_iff, IsReduced, List.isChain_flatten (by simp)]
    refine ⟨⟨by simpa [IsReduced] using h.isReduced, List.isChain_replicate_of_rel _ h.2⟩,
      fun _ ha _ hb ↦ ?_⟩
    rw [Option.mem_def, List.getLast?_flatten_replicate (h := by simp +arith)] at ha
    rw [Option.mem_def, List.head?_flatten_replicate (h := by simp +arith)] at hb
    exact h.2 _ ha _ hb

end IsCyclicallyReduced

@[to_additive]
theorem IsReduced.append_flatten_replicate_append (h₁ : IsCyclicallyReduced L₂)
    (h₂ : IsReduced (L₁ ++ L₂ ++ L₃)) {n : ℕ} (hn : n ≠ 0) :
  IsReduced (L₁ ++ (List.replicate n L₂).flatten ++ L₃) := by
  match n with
  | 0 => contradiction
  | n + 1 =>
    if h : L₂ = [] then simp_all else
    have h' : (replicate (n + 1) L₂).flatten ≠ [] := by simp [h]
    refine IsReduced.append_overlap ?_ ?_ (hn := h')
    · rw [replicate_succ, flatten_cons, ← append_assoc]
      refine IsReduced.append_overlap (h₂.infix ⟨[], L₃, by simp⟩) ?_ h
      rw [← flatten_cons, ← replicate_succ]
      exact (h₁.flatten_replicate _).isReduced
    · rw [replicate_succ', flatten_concat]
      refine IsReduced.append_overlap ?_ (h₂.infix ⟨L₁, [], by simp⟩) h
      rw [← flatten_concat, ← replicate_succ']
      exact (h₁.flatten_replicate _).isReduced

/-- This function produces a subword of a word `L` by cancelling the first and last letters of `L`
as long as possible. If `L` is reduced, the resulting word will be cyclically reduced. -/
@[to_additive /-- This function produces a subword of a word `L` by cancelling the first and last
letters of `L` as long as possible. If `L` is reduced, the resulting word will be cyclically
reduced. -/]
def reduceCyclically [DecidableEq α] : List (α × Bool) → List (α × Bool) :=
  List.bidirectionalRec
    (nil := [])
    (singleton := fun x => [x])
    (cons_append := fun a L b rC => if b.1 = a.1 ∧ (!b.2) = a.2 then rC else a :: L ++ [b])

namespace reduceCyclically
variable [DecidableEq α]

@[to_additive (attr := simp)]
protected theorem nil : reduceCyclically ([] : List (α × Bool)) = [] := by simp [reduceCyclically]

@[to_additive (attr := simp)]
protected theorem singleton {a : α × Bool} : reduceCyclically [a] = [a] := by
  simp [reduceCyclically]

@[to_additive]
protected theorem cons_append {a b : α × Bool} (L : List (α × Bool)) :
    reduceCyclically (a :: (L ++ [b])) =
    if b.1 = a.1 ∧ (!b.2) = a.2 then reduceCyclically L else a :: L ++ [b] := by
  simp [reduceCyclically]


@[to_additive]
theorem isCyclicallyReduced (h : IsReduced L) : IsCyclicallyReduced (reduceCyclically L) := by
  induction L using List.bidirectionalRec
  case nil => simp
  case singleton => simp
  case cons_append a l b ih =>
    rw [reduceCyclically.cons_append]
    split
    case isTrue => exact ih (h.infix ⟨[a], [b], rfl⟩)
    case isFalse h' =>
      rw [isCyclicallyReduced_cons_append_iff]
      exact ⟨h, by simpa using h'⟩

/-- Partner function to `reduceCyclically`.
See `reduceCyclically.conj_conjugator_reduceCyclically`. -/
@[to_additive /-- Partner function to `reduceCyclically`.
See `reduceCyclically.conj_conjugator_reduceCyclically`. -/]
def conjugator : List (α × Bool) → List (α × Bool) :=
  List.bidirectionalRec
    (nil := [])
    (singleton := fun _ => [])
    (cons_append := fun a _ b rCC => if b.1 = a.1 ∧ (!b.2) = a.2 then a :: rCC else [] )

@[to_additive (attr := simp)]
protected theorem conjugator.nil : conjugator ([] : List (α × Bool)) = [] := by simp [conjugator]

@[to_additive (attr := simp)]
protected theorem conjugator.singleton {a : α × Bool} : conjugator [a] = [] := by simp [conjugator]

@[to_additive]
protected theorem conjugator.cons_append {a b : α × Bool} (L : List (α × Bool)) :
    conjugator (a :: (L ++ [b])) = if b.1 = a.1 ∧ (!b.2) = a.2 then a :: conjugator L else [] := by
  simp [conjugator]

@[to_additive]
theorem conj_conjugator_reduceCyclically (L : List (α × Bool)) :
    conjugator L ++ reduceCyclically L ++ invRev (conjugator L) = L := by
  induction L using List.bidirectionalRec
  case nil => simp
  case singleton => simp
  case cons_append a l b eq =>
    rw [reduceCyclically.cons_append, conjugator.cons_append]
    split
    case isTrue h =>
      nth_rw 4 [← eq]
      simp [invRev, h.1.symm, h.2.symm]
    case isFalse => simp

@[to_additive]
theorem reduce_flatten_replicate_succ (h : IsReduced L) (n : ℕ) :
    reduce (List.replicate (n + 1) L).flatten = conjugator L ++
    (List.replicate (n + 1) (reduceCyclically L)).flatten ++ invRev (conjugator L) := by
  induction n
  case zero =>
    simpa [← append_assoc, conj_conjugator_reduceCyclically, ← isReduced_iff_reduce_eq]
  case succ n ih =>
    rw [replicate_succ, flatten_cons, ← reduce_append_reduce_reduce, ih, h.reduce_eq]
    nth_rewrite 1 [← conj_conjugator_reduceCyclically L]
    have {L₁ L₂ L₃ L₄ L₅ : List (α × Bool)} : reduce (L₁ ++ L₂ ++ invRev L₃ ++ (L₃ ++ L₄ ++ L₅)) =
        reduce (L₁ ++ (L₂ ++ L₄) ++ L₅) := by
      apply reduce.sound
      repeat rw [← mul_mk]
      rw [← inv_mk]
      group
    rw [this, ← flatten_cons, ← replicate_succ, ← isReduced_iff_reduce_eq]
    apply IsReduced.append_flatten_replicate_append (hn := by simp)
    · exact isCyclicallyReduced h
    · rwa [conj_conjugator_reduceCyclically]

@[to_additive]
theorem reduce_flatten_replicate (h : IsReduced L) (n : ℕ) :
    reduce (List.replicate n L).flatten = if n = 0 then [] else conjugator L ++
    (List.replicate n (reduceCyclically L)).flatten ++ invRev (conjugator L) :=
  match n with
  | 0 => by simp
  | n + 1 => reduce_flatten_replicate_succ h n

end reduceCyclically

section IsMulTorsionFree
open reduceCyclically

/-- Free groups are torsion-free, i.e., taking powers is injective. Our proof idea is as follows:
if `x ^ n = y ^ n`, then also `x ^ (2 * n) = y ^ (2 * n)`. We then compare the reduced words
representing the powers in terms of the cyclic reductions of `x.toWord` and `y.toWord` using
`reduce_flatten_replicate`. We conclude that the cyclic reductions of `x.toWord` and `y.toWord` must
have the same length, and in fact they have to agree. -/
@[to_additive /-- Free additive groups are torsion free, i.e., scalar multiplication by every
non-zero element `n : ℕ` is injective. See the instance for free groups for an overview over the
proof. -/]
instance : HasUniqueRoots (FreeGroup α) where
  pow_left_injective n hn x y heq := by
    classical
    let f (a : FreeGroup α) (n : ℕ) : ℕ :=
        (conjugator a.toWord).length + (n * (reduceCyclically a.toWord).length +
          (conjugator a.toWord).length)
    let g (a : FreeGroup α) (k : ℕ) : List (α × Bool) :=
        conjugator a.toWord ++ ((replicate k (reduceCyclically a.toWord)).flatten ++
          invRev (conjugator a.toWord))
    have heq₂ : x ^ (2 * n) = y ^ (2 * n) := by simp_rw [mul_comm, pow_mul, heq]
    replace heq : g x n = g y n := by
      simpa [toWord_pow, reduce_flatten_replicate, isReduced_toWord, hn] using congr(toWord $heq)
    replace heq₂ : g x (2 * n) = g y (2 * n) := by
      simpa [toWord_pow, reduce_flatten_replicate, isReduced_toWord, hn] using congr(toWord $heq₂)
    have leq : f x n = f y n := by simpa [g] using congr($(heq).length)
    have leq₂ : f x (2 * n) = f y (2 * n) := by simpa [g] using congr($(heq₂).length)
    obtain ⟨hc, heq'⟩ := List.append_inj heq (by grind)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    have hm : reduceCyclically x.toWord = reduceCyclically y.toWord := by
      simp only [replicate_succ, flatten_cons, append_assoc] at heq'
      exact (List.append_inj heq' <| mul_left_cancel₀ hn <| by grind).1
    have := congr(mk $((conj_conjugator_reduceCyclically x.toWord).symm))
    rwa [hc, hm, conj_conjugator_reduceCyclically, mk_toWord, mk_toWord] at this

end IsMulTorsionFree
end FreeGroup



open Set Filter Topology MeasureTheory
open scoped Classical ENNReal BigOperators
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter4.Eggleston (cantorBitXor cantorXorShift
  measurable_cantorXorShift probability_eq_haar_of_xor_invariant)

/-- Reindex the actual bits of the original fair tape. -/
def physicalTapePermute (e : Equiv.Perm ℕ) (x : Cantor) : Cantor := fun n=>x (e n)

theorem physicalTapePermute_measurable (e : Equiv.Perm ℕ) :
    Measurable (physicalTapePermute e) :=
  Measurable.of_eval (fun i=>measurable_pi_apply (e i))

theorem physicalTapePermute_preserves (e : Equiv.Perm ℕ) :
    MeasurePreserving (physicalTapePermute e) fairHaar fairHaar := by
  have hM := physicalTapePermute_measurable e
  let μ := fairHaar.map (physicalTapePermute e)
  let : IsProbabilityMeasure μ := ⟨by
    change (fairHaar.map (physicalTapePermute e)) univ=1
    rw [Measure.map_apply hM MeasurableSet.univ,preimage_univ,measure_univ]⟩
  refine ⟨hM,probability_eq_haar_of_xor_invariant μ ?_⟩
  intro a
  let b : Cantor := fun i=>a (e.symm i)
  have he : cantorXorShift a ∘ physicalTapePermute e = physicalTapePermute e ∘ cantorXorShift b := by
    funext x i
    change cantorBitXor (a i) (x (e i))=cantorBitXor (a (e.symm (e i))) (x (e i))
    rw [e.symm_apply_apply]
  have hb : fairHaar.map (cantorXorShift b)=fairHaar :=
    InvariantsUniversality.JPCube.fairHaar_translate b
  change (fairHaar.map (physicalTapePermute e)).map (cantorXorShift a) = _
  rw [Measure.map_map (measurable_cantorXorShift a) hM,he,
    ←Measure.map_map hM (measurable_cantorXorShift b),hb]

def walshSign (b : Bool) : ℝ := if b then -1 else 1

theorem walshSign_not (b : Bool) : walshSign (!b) = -walshSign b := by
  cases b <;> simp [walshSign]

def physicalWalsh (S : Finset ℕ) (x : Cantor) : ℝ :=
  ∏ j∈S,walshSign (x j)

theorem physicalWalsh_continuous (S : Finset ℕ) : Continuous (physicalWalsh S) :=
  continuous_finsetProd _ (fun i _=>
    (continuous_of_discreteTopology (f:=walshSign)).comp (continuous_apply i))

theorem physicalWalsh_square (S : Finset ℕ) (x : Cantor) : physicalWalsh S x * physicalWalsh S x=1 := by
  rw [physicalWalsh,←Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j hj
  cases x j <;> norm_num [walshSign]

theorem physicalWalsh_permute (e : Equiv.Perm ℕ) (S : Finset ℕ) (x : Cantor) :
    physicalWalsh S (physicalTapePermute e x)=physicalWalsh (S.map e.toEmbedding) x := by
  simp only [physicalWalsh,physicalTapePermute,Finset.prod_map,Equiv.coe_toEmbedding]

theorem physicalSingleFlip_preserves (i : ℕ) :
    MeasurePreserving (InvariantsUniversality.JPCube.flip {i}) fairHaar fairHaar := by
  have he : (fun x : Cantor=>fun j=>if (decide (j=i) : Bool) then !x j else x j)=
      InvariantsUniversality.JPCube.flip {i} := by
    funext x j
    simp [InvariantsUniversality.JPCube.flip]
  exact ⟨(InvariantsUniversality.JPCube.continuous_flip _).measurable,
    he ▸ InvariantsUniversality.JPCube.fairHaar_translate (fun j=>decide (j=i))⟩

theorem physicalWalsh_toggle_outside (S : Finset ℕ) (x : Cantor) {i : ℕ} (hi : i∉S) :
    physicalWalsh S (InvariantsUniversality.JPCube.flip {i} x)=physicalWalsh S x := by
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j≠i := by intro h; exact hi (h ▸ hj)
  simp [InvariantsUniversality.JPCube.flip,hji]

theorem physicalWalsh_toggle_inside (S : Finset ℕ) (x : Cantor) {i : ℕ} (hi : i∈S) :
    physicalWalsh S (InvariantsUniversality.JPCube.flip {i} x)=-physicalWalsh S x := by
  have e (y : Cantor) : physicalWalsh S y=walshSign (y i)*physicalWalsh (S.erase i) y :=
    (Finset.mul_prod_erase S (fun j=>walshSign (y j)) hi).symm
  rw [e (InvariantsUniversality.JPCube.flip {i} x),e x]
  rw [physicalWalsh_toggle_outside _ _ (Finset.notMem_erase _ _)]
  simp [InvariantsUniversality.JPCube.flip,walshSign_not]

/-- Genuine Walsh orthogonality on the original fair measure.
Only a one-coordinate Haar-preserving flip is used. -/
theorem physicalWalsh_orthogonality (S T : Finset ℕ) :
    (∫ x,physicalWalsh S x*physicalWalsh T x ∂fairHaar)=if S=T then 1 else 0 := by
  by_cases h : S=T
  · subst T
    simp [physicalWalsh_square,measureReal_def]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ : ∃ i,(i∈S ∧ i∉T)∨(i∈T ∧ i∉S) := by
      by_contra hn
      apply h
      ext i
      have hni : ¬((i∈S∧i∉T)∨(i∈T∧i∉S)) := fun h=>hn ⟨i,h⟩
      tauto
    let f : Cantor→ℝ := fun x=>physicalWalsh S x*physicalWalsh T x
    have he : f ∘ InvariantsUniversality.JPCube.flip {i} = fun x=>-f x := by
      funext x
      rcases hi with ⟨hs,ht⟩ | ⟨ht,hs⟩
      · simp only [Function.comp_apply,f,physicalWalsh_toggle_inside _ _ hs,
          physicalWalsh_toggle_outside _ _ ht,neg_mul]
      · simp only [Function.comp_apply,f,physicalWalsh_toggle_inside _ _ ht,
          physicalWalsh_toggle_outside _ _ hs,mul_neg]
    have hI : (∫ x,(f ∘ InvariantsUniversality.JPCube.flip {i}) x ∂fairHaar)=
        (∫ x,f x ∂fairHaar) :=
      (physicalSingleFlip_preserves i).integral_comp
        (InvariantsUniversality.JPCube.flipHomeomorph {i}).toMeasurableEquiv.measurableEmbedding f
    rw [he,integral_neg] at hI
    change -(∫ x,f x ∂fairHaar)=(∫ x,f x ∂fairHaar) at hI
    change (∫ x,f x ∂fairHaar)=0
    linarith

abbrev PhysicalColumnGroup := FreeGroup (Fin 32)
abbrev PhysicalLetter := Fin 32×Bool

def physicalLetterGenerator (s : PhysicalLetter) : PhysicalColumnGroup := FreeGroup.mk [s]

def physicalColumnAddress (g : PhysicalColumnGroup) : Equiv.Perm (ℤ×PhysicalColumnGroup) :=
  (Equiv.refl ℤ).prodCongr (Equiv.mulLeft g)

def physicalRowAddress : Equiv.Perm (ℤ×PhysicalColumnGroup) :=
  (Equiv.addRight 1).prodCongr (Equiv.refl PhysicalColumnGroup)

def physicalAddressReindex (e : ℕ≃ℤ×PhysicalColumnGroup) (g : Equiv.Perm (ℤ×PhysicalColumnGroup)) :
    Equiv.Perm ℕ := (e.trans g).trans e.symm

/-- The literal decoder move: one row ahead, one left generator in
the group column, with neither coordinate resampled. -/
def physicalFreeGroupChild (e : ℕ≃ℤ×PhysicalColumnGroup) (s : PhysicalLetter) : Cantor→Cantor :=
  physicalTapePermute (physicalAddressReindex e
    (physicalRowAddress.trans (physicalColumnAddress (physicalLetterGenerator s))))

theorem physicalFreeGroupChild_value (e : ℕ≃ℤ×PhysicalColumnGroup) (s : PhysicalLetter)
    (x : Cantor) (k : ℤ) (g : PhysicalColumnGroup) :
    physicalFreeGroupChild e s x (e.symm (k,g)) =
      x (e.symm (k+1,physicalLetterGenerator s*g)) := by
  simp [physicalFreeGroupChild,physicalTapePermute,physicalAddressReindex,
    physicalRowAddress,physicalColumnAddress,Equiv.prodCongr_apply]

theorem physicalFreeGroupChild_preserves (e : ℕ≃ℤ×PhysicalColumnGroup) (s : PhysicalLetter) :
    MeasurePreserving (physicalFreeGroupChild e s) fairHaar fairHaar :=
  physicalTapePermute_preserves _

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalWalsh_orthogonality
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalFreeGroupChild_value
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalFreeGroupChild_preserves



open Set Function
open scoped Classical BigOperators
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

/-- Actual directed step indices with both ends in the given finite
coefficient support. A source with no coefficient contributes zero. -/
noncomputable def supportedDirectedSteps {X S : Type*} [Fintype S]
    (step : S→X→X) (A : Finset X) : Finset (X×S) :=
  (A.product Finset.univ).filter (fun p=>step p.2 p.1∈A)

theorem mem_supportedDirectedSteps {X S : Type*} [Fintype S]
    (step : S→X→X) (A : Finset X) (p : X×S) :
    p∈supportedDirectedSteps step A ↔ p.1∈A∧step p.2 p.1∈A := by
  simp [supportedDirectedSteps]

/-- Each directed coefficient product is charged to its two
endpoints. The reverse-step bijection turns the two charges into one
row sum; all dropped boundary charges are nonnegative. -/
theorem supportedDirectedSteps_quadratic_bound
    {X S : Type*} [Fintype S] (step : S→X→X) (rev : S→S)
    (hrev : Involutive rev) (hBack : ∀ s x,step (rev s) (step s x)=x)
    (weight : X→S→ℝ) (hWeight : ∀ x s,0≤weight x s) (C : ℝ)
    (hRow : ∀ x, (∑ s : S,weight x s)≤C)
    (hYoung : ∀ (x : X) (s : S) (a b : ℝ),
      2*|a*b|≤weight x s*a^2+weight (step s x) (rev s)*b^2)
    (A : Finset X) (u : X→ℝ) :
    |∑ p∈supportedDirectedSteps step A,u p.1*u (step p.2 p.1)|≤C*(∑ x∈A,u x^2) := by
  let E := supportedDirectedSteps step A
  let R (p : X×S) := (step p.2 p.1,rev p.2)
  let v (p : X×S) := weight p.1 p.2*u p.1^2
  let f (p : X×S) := u p.1*u (step p.2 p.1)
  have hInv : Involutive R := fun p=>Prod.ext (hBack p.2 p.1) (hrev p.2)
  have hR (p : X×S) (hp : p∈E) : R p∈E := by
    rcases (mem_supportedDirectedSteps step A p).mp hp with ⟨hp1,hp2⟩
    apply (mem_supportedDirectedSteps step A (R p)).mpr
    change step p.2 p.1∈A ∧ step (rev p.2) (step p.2 p.1)∈A
    exact ⟨hp2,by rwa [hBack]⟩
  have hSymm : (∑ p∈E,v (R p)) = ∑ p∈E,v p := by
    apply Finset.sum_bij (fun p _=>R p)
    · exact hR
    · intro p _ q _ h
      exact hInv.injective h
    · intro p hp
      exact ⟨R p,hR p hp,hInv p⟩
    · intro p hp
      rfl
  have hS : (∑ p∈E,2*|f p|)≤∑ p∈E,(v p+v (R p)) := by
    apply Finset.sum_le_sum
    intro p hp
    exact hYoung p.1 p.2 (u p.1) (u (step p.2 p.1))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,hSymm] at hS
  have hAbs : |∑ p∈E,f p|≤∑ p∈E,v p :=
    (Finset.abs_sum_le_sum_abs _ _).trans (by linarith)
  have hDrop : (∑ p∈E,v p)≤∑ p∈A.product Finset.univ,v p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _=>mul_nonneg (hWeight p.1 p.2) (sq_nonneg (u p.1)))
  calc
    |∑ p∈E,f p|≤∑ p∈E,v p := hAbs
    _ ≤ ∑ p∈A.product Finset.univ,v p := hDrop
    _ = ∑ x∈A,(∑ s : S,weight x s)*u x^2 := by
      unfold v
      change (∑ p ∈ A ×ˢ (Finset.univ : Finset S), weight p.1 p.2*u p.1^2) = _
      rw [Finset.sum_product]
      simp only [Finset.sum_mul]
    _ ≤ ∑ x∈A,C*u x^2 :=
      Finset.sum_le_sum (fun x _=>mul_le_mul_of_nonneg_right (hRow x) (sq_nonneg (u x)))
    _ = C*(∑ x∈A,u x^2) := by rw [Finset.mul_sum]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.supportedDirectedSteps_quadratic_bound


open Set Function
open scoped Classical
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

structure FreeReindexing (G X : Type*) [Group G] where
  permutation : G → Equiv.Perm X
  mul_apply : ∀ g h x, permutation (g*h) x = permutation g (permutation h x)
  one_apply : ∀ x, permutation 1 x = x
  free : ∀ x, Injective (fun g=>permutation g x)

/-- Nonempty literal finite supports, excluding the constant Walsh mode. -/
abbrev NonemptyFiniteSupport (X : Type*) := {S : Finset X // S.Nonempty}

namespace FreeReindexing

variable {G X : Type*} [Group G] (P : FreeReindexing G X)

def supportMove (g : G) (A : NonemptyFiniteSupport X) : NonemptyFiniteSupport X :=
  ⟨A.val.map (P.permutation g).toEmbedding, A.property.map⟩

@[simp] theorem supportMove_val (g : G) (A : NonemptyFiniteSupport X) :
    (P.supportMove g A).val = A.val.map (P.permutation g).toEmbedding := rfl

@[simp] theorem supportMove_one (A : NonemptyFiniteSupport X) : P.supportMove 1 A=A := by
  apply Subtype.ext
  ext x
  simp only [supportMove_val,Finset.mem_map,Equiv.coe_toEmbedding,P.one_apply]
  exact ⟨fun ⟨y,hy,hyx⟩=>hyx ▸ hy,fun hx=>⟨x,hx,rfl⟩⟩

theorem supportMove_mul (g h : G) (A : NonemptyFiniteSupport X) :
    P.supportMove (g*h) A=P.supportMove g (P.supportMove h A) := by
  apply Subtype.ext
  ext x
  simp only [supportMove_val,Finset.mem_map,Equiv.coe_toEmbedding,P.mul_apply]
  exact ⟨fun ⟨y,hy,hx⟩=>⟨P.permutation h y,⟨y,hy,rfl⟩,hx⟩,
    fun ⟨z,⟨y,hy,hyz⟩,hx⟩=>⟨y,hy,hyz ▸ hx⟩⟩

theorem supportMove_stabilizer [HasUniqueRoots G] (g : G) (A : NonemptyFiniteSupport X)
    (h : P.supportMove g A=A) : g=1 := by
  obtain ⟨x,hx⟩ := A.property
  have hPow (n : ℕ) : P.supportMove (g^n) A=A := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [pow_succ', P.supportMove_mul, ih] using h
  let f (n : ℕ) : {x // x ∈ A.val} :=
    ⟨P.permutation (g^n) x, by
      rw [←hPow n]
      exact Finset.mem_map.mpr ⟨x,hx,rfl⟩⟩
  obtain ⟨m,n,hmn,hf⟩ : ∃ m n : ℕ, m≠n ∧ f m=f n := by
    by_contra! hc
    exact not_injective_infinite_finite f (fun a b h=>not_ne_iff.mp (fun hn=>hc a b hn h))
  have hPowEq : g^m=g^n := P.free x (congrArg Subtype.val hf)
  have hPos {a b : ℕ} (hab : a<b) (hEq : g^a=g^b) : g=1 := by
    have hSub : 0<b-a := by omega
    have hh : g^b=g^a*g^(b-a) := by rw [←pow_add,Nat.add_sub_of_le hab.le]
    have hOne : g^(b-a)=(1:G)^(b-a) := by
      simpa using (mul_left_cancel (show g^a*g^(b-a)=g^a*1 by rw [←hh,←hEq,mul_one]))
    exact pow_left_injective (Nat.ne_of_gt hSub) hOne
  rcases lt_or_gt_of_ne hmn with hh|hh
  · exact hPos hh hPowEq
  · exact hPos hh hPowEq.symm

theorem supportMove_injective [HasUniqueRoots G] (A : NonemptyFiniteSupport X) :
    Injective (fun g=>P.supportMove g A) := by
  intro g h he
  have hp : P.supportMove (h⁻¹*g) A=A := by
    change P.supportMove g A=P.supportMove h A at he
    rw [P.supportMove_mul,he,←P.supportMove_mul,inv_mul_cancel,P.supportMove_one]
  exact (inv_mul_eq_one.mp (P.supportMove_stabilizer (h⁻¹*g) A hp)).symm

def orbitSetoid : Setoid (NonemptyFiniteSupport X) where
  r A B := ∃ g, P.supportMove g A=B
  iseqv := {
    refl A := ⟨1,P.supportMove_one A⟩
    symm := by
      rintro A B ⟨g,h⟩
      refine ⟨g⁻¹,?_⟩
      rw [←h,←P.supportMove_mul,inv_mul_cancel,P.supportMove_one]
    trans := by
      rintro A B C ⟨g,hg⟩ ⟨h,hh⟩
      exact ⟨h*g,by rw [P.supportMove_mul,hg,hh]⟩ }

noncomputable def orbitRoot (A : NonemptyFiniteSupport X) : NonemptyFiniteSupport X :=
  (Quotient.mk P.orbitSetoid A).out

theorem orbitRoot_move (g : G) (A : NonemptyFiniteSupport X) :
    P.orbitRoot (P.supportMove g A)=P.orbitRoot A := by
  unfold orbitRoot
  congr 1
  exact (Quotient.sound (s:=P.orbitSetoid) ⟨g,rfl⟩).symm

theorem orbitRoot_reaches (A : NonemptyFiniteSupport X) :
    ∃ g, P.supportMove g (P.orbitRoot A)=A :=
  Quotient.exact (s:=P.orbitSetoid) (Quotient.out_eq' _)

noncomputable def supportAddress (A : NonemptyFiniteSupport X) : G :=
  Classical.choose (P.orbitRoot_reaches A)

theorem supportAddress_reaches (A : NonemptyFiniteSupport X) :
    P.supportMove (P.supportAddress A) (P.orbitRoot A)=A :=
  Classical.choose_spec (P.orbitRoot_reaches A)

theorem supportAddress_move [HasUniqueRoots G] (g : G) (A : NonemptyFiniteSupport X) :
    P.supportAddress (P.supportMove g A)=g*P.supportAddress A := by
  apply P.supportMove_injective (P.orbitRoot A)
  change P.supportMove (P.supportAddress (P.supportMove g A)) (P.orbitRoot A)=
    P.supportMove (g*P.supportAddress A) (P.orbitRoot A)
  rw [P.supportMove_mul,P.supportAddress_reaches,←P.orbitRoot_move g A,P.supportAddress_reaches]

end FreeReindexing
end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.FreeReindexing.supportMove_stabilizer
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.FreeReindexing.supportAddress_move

open Set Function
open scoped Classical BigOperators
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.FreeGroupColumn

abbrev Letter := Fin 32×Bool
abbrev Γ := FreeGroup (Fin 32)

def reverseLetter (s : Letter) : Letter := (s.1,!s.2)

theorem reverseLetter_involutive : Involutive reverseLetter := by
  rintro ⟨i,b⟩
  cases b <;> rfl

def signed (s : Letter) : Γ := FreeGroup.mk [s]

theorem signed_reverse (s : Letter) : signed (reverseLetter s)=(signed s)⁻¹ := by
  change FreeGroup.mk [reverseLetter s]=(FreeGroup.mk [s])⁻¹
  rw [FreeGroup.inv_mk]
  simp [reverseLetter,FreeGroup.invRev]

def move (s : Letter) (g : Γ) : Γ := signed s*g

theorem move_reverse (s : Letter) (g : Γ) : move (reverseLetter s) (move s g)=g := by
  simp [move,signed_reverse]

/-- Exactly the generator that cancels the first letter moves toward
the root. The identity has no such generator. -/
def isParentStep (g : Γ) (s : Letter) : Prop :=
  g.toWord.head?=some (reverseLetter s)

theorem reducedWord_move (s : Letter) (g : Γ) :
    (move s g).toWord =
      if isParentStep g s then g.toWord.tail else s :: g.toWord :=
  by
    change (FreeGroup.mk [s]*g).toWord = _
    rw [FreeGroup.toWord_mk_mul_eq s.1 s.2 g]
    by_cases h : isParentStep g s
    · rw [ite_eq_left (show g.toWord.head?=some (s.1,!s.2) from h),ite_eq_left h]
    · rw [ite_eq_right (show g.toWord.head?≠some (s.1,!s.2) from h),ite_eq_right h]

theorem wordLength_parent {s : Letter} {g : Γ} (h : isParentStep g s) :
    (move s g).toWord.length+1=g.toWord.length := by
  rw [reducedWord_move,ite_eq_left h]
  have hne : g.toWord≠[] := by intro e; simp [isParentStep,e] at h
  cases hG : g.toWord with
  | nil => exact (hne hG).elim
  | cons h t => rfl

theorem wordLength_child {s : Letter} {g : Γ} (h : ¬isParentStep g s) :
    (move s g).toWord.length=g.toWord.length+1 := by
  rw [reducedWord_move,ite_eq_right h]
  rfl

theorem isParentStep_swap_iff (s : Letter) (g : Γ) :
    isParentStep (move s g) (reverseLetter s) ↔ ¬isParentStep g s := by
  constructor
  · intro h h'
    have h1 := wordLength_parent h
    have h2 := wordLength_parent h'
    rw [move_reverse] at h1
    omega
  · intro h
    by_contra hn
    have h1 := wordLength_child hn
    have h2 := wordLength_child h
    rw [move_reverse] at h1
    omega

noncomputable def wordEdgeWeight (g : Γ) (s : Letter) : ℝ :=
  if isParentStep g s then 8 else 1/8

theorem wordEdgeWeight_nonnegative (g : Γ) (s : Letter) :
    0≤wordEdgeWeight g s := by
  unfold wordEdgeWeight
  split_ifs <;> norm_num

theorem wordEdgeWeight_young (g : Γ) (s : Letter) (x y : ℝ) :
    2*|x*y|≤wordEdgeWeight g s*x^2+
      wordEdgeWeight (move s g) (reverseLetter s)*y^2 := by
  rw [wordEdgeWeight,wordEdgeWeight,isParentStep_swap_iff,abs_mul]
  by_cases h : isParentStep g s
  · rw [ite_eq_left h,ite_eq_right (fun hn=>hn h)]
    nlinarith only [sq_nonneg (8*|x|-|y|),sq_abs x,sq_abs y]
  · rw [ite_eq_right h,ite_eq_left h]
    nlinarith only [sq_nonneg (|x|-8*|y|),sq_abs x,sq_abs y]

theorem wordEdgeWeight_row (g : Γ) : (∑ s : Letter,wordEdgeWeight g s)≤16 := by
  let A := Finset.univ.filter (isParentStep g)
  let B := Finset.univ.filter (fun s=>¬isParentStep g s)
  have hA : A.card≤1 := by
    apply Finset.card_le_one_iff.mpr
    intro s t hs ht
    have hs' : isParentStep g s := (Finset.mem_filter.mp hs).2
    have ht' : isParentStep g t := (Finset.mem_filter.mp ht).2
    exact reverseLetter_involutive.injective (Option.some.inj (hs'.symm.trans ht'))
  have hAB : A.card+B.card=64 := by
    simpa [A,B,Fintype.card_prod] using
      (Finset.card_filter_add_card_filter_not (s:=Finset.univ) (isParentStep g))
  have hAR : (A.card : ℝ)≤1 := by exact_mod_cast hA
  have hABR : (A.card : ℝ)+(B.card : ℝ)=64 := by exact_mod_cast hAB
  have hSum : (∑ s : Letter,wordEdgeWeight g s)=(A.card : ℝ)*8+(B.card : ℝ)/8 := by
    simp [wordEdgeWeight,Finset.sum_ite,A,B,div_eq_mul_inv]
  rw [hSum]
  linarith

end InvariantsUniversality.InvariantChoice.FiniteSlices.FreeGroupColumn
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.FreeGroupColumn.isParentStep_swap_iff
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.FreeGroupColumn.wordEdgeWeight_row

open Set Function
open scoped Classical BigOperators
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open FreeGroupColumn

def physicalColumnReindexing (e : ℕ≃ℤ×Γ) : FreeReindexing Γ ℕ where
  permutation g := physicalAddressReindex e (physicalColumnAddress g)
  mul_apply g h n := by
    simp [physicalAddressReindex,physicalColumnAddress,Equiv.prodCongr_apply,Prod.map]
  one_apply n := by
    simp [physicalAddressReindex,physicalColumnAddress,Equiv.prodCongr_apply]
  free x := by
    intro g h hg
    have hh := congrArg (fun t=> (e t).2) hg
    simpa [physicalAddressReindex,physicalColumnAddress,Equiv.prodCongr_apply] using hh

def physicalSupportColumn (e : ℕ≃ℤ×Γ) (s : Letter) (A : NonemptyFiniteSupport ℕ) :
    NonemptyFiniteSupport ℕ :=
  (physicalColumnReindexing e).supportMove (signed s) A

theorem physicalSupportColumn_reverse (e : ℕ≃ℤ×Γ) (s : Letter) (A : NonemptyFiniteSupport ℕ) :
    physicalSupportColumn e (reverseLetter s) (physicalSupportColumn e s A)=A := by
  simp [physicalSupportColumn,←FreeReindexing.supportMove_mul,signed_reverse]

/-- Cylinder-Walsh modes for the actual tape inherit the finite
Cayley quadratic inequality. Orbit roots are used only in its proof. -/
theorem physicalSupportColumn_quadratic_bound (e : ℕ≃ℤ×Γ)
    (A : Finset (NonemptyFiniteSupport ℕ)) (u : NonemptyFiniteSupport ℕ→ℝ) :
    |∑ p∈supportedDirectedSteps (physicalSupportColumn e) A,
        u p.1*u (physicalSupportColumn e p.2 p.1)|≤16*(∑ x∈A,u x^2) := by
  let P := physicalColumnReindexing e
  apply supportedDirectedSteps_quadratic_bound (physicalSupportColumn e) reverseLetter
    reverseLetter_involutive (physicalSupportColumn_reverse e)
    (fun F s=>wordEdgeWeight (P.supportAddress F) s)
  · exact fun x s=>wordEdgeWeight_nonnegative (P.supportAddress x) s
  · exact fun x=>wordEdgeWeight_row (P.supportAddress x)
  · intro x s a b
    have he : P.supportAddress (physicalSupportColumn e s x)=move s (P.supportAddress x) :=
      P.supportAddress_move (signed s) x
    rw [he]
    exact wordEdgeWeight_young (P.supportAddress x) s a b

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalSupportColumn_quadratic_bound

open Set Function MeasureTheory
open scoped Classical BigOperators
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.JPCube (Cantor fairHaar)

noncomputable def physicalWalshPoly {I : Type*} (A : Finset I) (u : I→ℝ)
    (M : I→Finset ℕ) (x : Cantor) : ℝ :=
  ∑ i∈A,u i*physicalWalsh (M i) x

theorem physicalWalshPoly_continuous {I : Type*} (A : Finset I) (u : I→ℝ)
    (M : I→Finset ℕ) : Continuous (physicalWalshPoly A u M) := by
  exact continuous_finsetSum _ (fun i _=>continuous_const.mul (physicalWalsh_continuous (M i)))

theorem physicalWalshPoly_pairing {I J : Type*}
    (A : Finset I) (B : Finset J) (u : I→ℝ) (v : J→ℝ)
    (M : I→Finset ℕ) (N : J→Finset ℕ) :
    (∫ x, physicalWalshPoly A u M x*physicalWalshPoly B v N x ∂fairHaar) =
    ∑ i∈A,∑ j∈B,if M i=N j then u i*v j else 0 := by
  have hI (i : I) (j : J) : Integrable
      (fun x=>u i*v j*(physicalWalsh (M i) x*physicalWalsh (N j) x)) fairHaar := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul ((physicalWalsh_continuous _).mul (physicalWalsh_continuous _))
  have hExpand (x : Cantor) :
      physicalWalshPoly A u M x*physicalWalshPoly B v N x=
      ∑ i∈A,∑ j∈B,u i*v j*(physicalWalsh (M i) x*physicalWalsh (N j) x) := by
    unfold physicalWalshPoly
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp_rw [hExpand]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _=>hI i j)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_const_mul,physicalWalsh_orthogonality]
  split_ifs <;> simp

theorem physicalWalshPoly_norm {I : Type*} (A : Finset I) (u : I→ℝ) (M : I→Finset ℕ)
    (hM : Injective M) : (∫ x,(physicalWalshPoly A u M x)^2 ∂fairHaar)=∑ i∈A,(u i)^2 := by
  simp only [pow_two]
  rw [physicalWalshPoly_pairing]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [hM.eq_iff]
  rw [Finset.sum_ite_eq,ite_eq_left hi]

theorem physicalWalshPoly_tapePermute {I : Type*} (A : Finset I) (u : I→ℝ)
    (M : I→Finset ℕ) (e : Equiv.Perm ℕ) (x : Cantor) :
    physicalWalshPoly A u M (physicalTapePermute e x)=
      physicalWalshPoly A u (fun i=>(M i).map e.toEmbedding) x := by
  simp only [physicalWalshPoly,physicalWalsh_permute]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalWalshPoly_pairing
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalWalshPoly_norm

open Set Function MeasureTheory
open scoped Classical BigOperators
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.JPCube (Cantor fairHaar)
open FreeGroupColumn

def physicalColumnOnly (e : ℕ≃ℤ×Γ) (s : Letter) : Cantor→Cantor :=
  physicalTapePermute ((physicalColumnReindexing e).permutation (signed s))

noncomputable def physicalColumnAverage (e : ℕ≃ℤ×Γ) (f : Cantor→ℝ) (x : Cantor) : ℝ :=
  (∑ s:Letter, f (physicalColumnOnly e s x))/64

theorem physicalColumnOnly_continuous (e : ℕ≃ℤ×Γ) (s : Letter) :
    Continuous (physicalColumnOnly e s) :=
  continuous_pi (fun n=>continuous_apply (((physicalColumnReindexing e).permutation (signed s)) n))

theorem physicalColumnAverage_continuous (e : ℕ≃ℤ×Γ) {f : Cantor→ℝ} (hf : Continuous f) :
    Continuous (physicalColumnAverage e f) :=
  (continuous_finsetSum _ (fun s _=>hf.comp (physicalColumnOnly_continuous e s))).div_const 64

theorem physicalColumnAverage_quadratic (e : ℕ≃ℤ×Γ)
    (A : Finset (NonemptyFiniteSupport ℕ)) (u : NonemptyFiniteSupport ℕ→ℝ)
    : let f := physicalWalshPoly A u Subtype.val
      |∫ x,f x*physicalColumnAverage e f x ∂fairHaar|≤(∫ x,(f x)^2 ∂fairHaar)/4 := by
  intro f
  have hI (s : Letter) : Integrable (fun x=>f x*f (physicalColumnOnly e s x)) fairHaar :=
    ((physicalWalshPoly_continuous A u Subtype.val).mul
      ((physicalWalshPoly_continuous A u Subtype.val).comp
        (physicalColumnOnly_continuous e s))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hCross (s : Letter) :
      (∫ x,f x*f (physicalColumnOnly e s x) ∂fairHaar) =
      ∑ j∈A,if physicalSupportColumn e s j∈A then u j*u (physicalSupportColumn e s j) else 0 := by
    simp_rw [f,physicalColumnOnly,physicalWalshPoly_tapePermute]
    change (∫ x, physicalWalshPoly A u Subtype.val x *
      physicalWalshPoly A u (fun j=>(physicalSupportColumn e s j).val) x ∂fairHaar) = _
    rw [physicalWalshPoly_pairing,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    simp_rw [Subtype.val_inj,eq_comm (b := physicalSupportColumn e s j)]
    rw [Finset.sum_ite_eq]
    split_ifs <;> ring
  have hSum :
      (∫ x,f x*physicalColumnAverage e f x ∂fairHaar)=
        (∑ p∈supportedDirectedSteps (physicalSupportColumn e) A,
          u p.1*u (physicalSupportColumn e p.2 p.1))/64 := by
    simp_rw [physicalColumnAverage,←mul_div_assoc,Finset.mul_sum]
    rw [integral_div,integral_finsetSum _ (fun s _=>hI s)]
    congr 1
    simp_rw [hCross]
    rw [Finset.sum_comm]
    unfold supportedDirectedSteps
    rw [Finset.sum_filter]
    rw [Finset.product_eq_sprod,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro s hs
    by_cases h : physicalSupportColumn e s i∈A <;> simp [h]
  rw [hSum,abs_div,show |(64:ℝ)|=64 by norm_num,
    show (∫ x,(f x)^2 ∂fairHaar)=∑ x∈A,u x^2 from
      physicalWalshPoly_norm A u Subtype.val Subtype.val_injective]
  linarith only [physicalSupportColumn_quadratic_bound e A u]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalColumnAverage_quadratic


open scoped Classical
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

private theorem quadratic_cross_square_le (a b c : ℝ) (hc : 0≤c)
    (h : ∀ t : ℝ,0≤a+2*b*t+c*t^2) : b^2≤a*c := by
  by_cases hcz : c=0
  · subst c
    have hb : b=0 := by
      by_contra hbn
      have h':=h (-(a+1)/(2*b))
      have hc : 2*b≠0 := mul_ne_zero (by norm_num) hbn
      have hEq : 2*b*(-(a+1)/(2*b))=-(a+1) := by field_simp
      rw [hEq,zero_mul,add_zero] at h'
      linarith
    simp [hb]
  · have h' := h (-b/c)
    have hcc : 0<c := lt_of_le_of_ne hc (Ne.symm hcz)
    have hp := mul_nonneg h' hc
    have hEq : (a+2*b*(-b/c)+c*(-b/c)^2)*c=a*c-b^2 := by
      field_simp
      ring
    rwa [hEq,sub_nonneg] at hp

/-- Elementary operator-square bound from a symmetric bilinear
quadratic bound. No infinite-dimensional spectral theorem. -/
theorem selfAdjoint_square_bound {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V→ₗ[ℝ] V→ₗ[ℝ] ℝ) (T : V→ₗ[ℝ] V) (c : ℝ) (hc : 0≤c)
    (hSelf : ∀ u v,B u (T v)=B (T u) v)
    (hSymm : ∀ u v,B u v=B v u)
    (hPos : ∀ u,0≤B u u)
    (hQ : ∀ u,|B u (T u)|≤c*B u u)
    (u : V) : B (T u) (T u)≤c^2*B u u := by
  let L : V→ₗ[ℝ] V := c • LinearMap.id + T
  have hL (x y : V) : B x (L y)=c*B x y+B x (T y) := by
    simp [L]
  have hLS (x y : V) : B x (L y)=B y (L x) := by
    rw [hL,hL,hSelf x y,hSymm (T x) y,hSymm x y]
  have hLP (x : V) : 0≤B x (L x) := by
    rw [hL]
    linarith only [(abs_le.mp (hQ x)).1]
  have hLU (x : V) : B x (L x)≤2*c*B x x := by
    rw [hL]
    linarith only [(abs_le.mp (hQ x)).2]
  have hCS (x y : V) : (B x (L y))^2≤B x (L x)*B y (L y) := by
    apply quadratic_cross_square_le _ _ _ (hLP y)
    intro t
    have hh := hLP (x+t • y)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hh
    rw [←hLS x y] at hh
    linarith only [hh]
  let v := L u
  have hN : 0≤B v v := hPos v
  have hN' : B v v≤2*c*B u v := by
    by_contra! hBad
    have hNP : 0<B v v := lt_of_le_of_lt
      (mul_nonneg (by linarith only [hc]) (hLP u)) hBad
    have h1 := hCS v u
    change (B v v)^2≤B v (L v)*B u v at h1
    have h2 := mul_le_mul_of_nonneg_right (hLU v) (hLP u)
    change B v (L v)*B u v≤(2*c*B v v)*B u v at h2
    have h3 : B v v * B v v ≤ B v v * (2*c*B u v) := by
      calc
        _ = (B v v)^2 := by ring
        _ ≤ (2*c*B v v)*B u v := h1.trans h2
        _ = _ := by ring
    exact hBad.not_ge (le_of_mul_le_mul_left h3 hNP)
  have hE : B v v=c^2*B u u+2*c*B u (T u)+B (T u) (T u) := by
    dsimp only [v]
    rw [hL]
    have hR (x : V) : B (L u) x=c*B u x+B (T u) x := by simp [L]
    rw [hR,hR,←hSymm u (T u)]
    ring
  have hEv : B u v=c*B u u+B u (T u) := hL u u
  rw [hE,hEv] at hN'
  nlinarith only [hN']

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.selfAdjoint_square_bound

open Set Function MeasureTheory
open scoped Classical BigOperators
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.JPCube (Cantor fairHaar)
open FreeGroupColumn

abbrev NonemptyWalshCoefficients := NonemptyFiniteSupport ℕ→₀ℝ

noncomputable def nonemptyWalshEval (u : NonemptyWalshCoefficients) (x : Cantor) : ℝ :=
  physicalWalshPoly u.support u Subtype.val x

theorem nonemptyWalshEval_eq_sum (u : NonemptyWalshCoefficients) (x : Cantor) :
    nonemptyWalshEval u x=u.sum (fun A a=>a*physicalWalsh A.val x) := rfl

theorem nonemptyWalshEval_continuous (u : NonemptyWalshCoefficients) :
    Continuous (nonemptyWalshEval u) :=
  physicalWalshPoly_continuous u.support u Subtype.val

noncomputable def nonemptyWalshLinear (x : Cantor) : NonemptyWalshCoefficients→ₗ[ℝ]ℝ where
  toFun u := nonemptyWalshEval u x
  map_add' u v := by
    simp only [nonemptyWalshEval_eq_sum]
    exact Finsupp.sum_add_index' (fun _=>zero_mul _) (fun _ _ _=>add_mul _ _ _)
  map_smul' r u := by
    simp only [nonemptyWalshEval_eq_sum, RingHom.id_apply]
    rw [Finsupp.sum_smul_index (fun _=>zero_mul _),Finsupp.sum,Finsupp.sum,smul_eq_mul,Finset.mul_sum]
    simp_rw [mul_assoc]

theorem nonemptyWalsh_pair_integrable (u v : NonemptyWalshCoefficients) :
    Integrable (fun x=>nonemptyWalshEval u x*nonemptyWalshEval v x) fairHaar :=
  ((nonemptyWalshEval_continuous u).mul (nonemptyWalshEval_continuous v)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

noncomputable def nonemptyWalshBilinear :
    NonemptyWalshCoefficients→ₗ[ℝ]NonemptyWalshCoefficients→ₗ[ℝ]ℝ where
  toFun u := {
    toFun := fun v=> ∫ x,nonemptyWalshEval u x*nonemptyWalshEval v x ∂fairHaar
    map_add' := fun v w=>by
      simp_rw [show ∀ x, nonemptyWalshEval (v+w) x=
        nonemptyWalshEval v x+nonemptyWalshEval w x from fun x=>(nonemptyWalshLinear x).map_add v w,
        mul_add]
      exact integral_add (nonemptyWalsh_pair_integrable u v) (nonemptyWalsh_pair_integrable u w)
    map_smul' := fun r v=>by
      simp_rw [show ∀ x,nonemptyWalshEval (r • v) x=r*nonemptyWalshEval v x
        from fun x=>(nonemptyWalshLinear x).map_smul r v, mul_left_comm (nonemptyWalshEval u _) r]
      exact integral_const_mul r _ }
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change (∫ x,nonemptyWalshEval (u+v) x*nonemptyWalshEval w x ∂fairHaar)=
      (∫ x,nonemptyWalshEval u x*nonemptyWalshEval w x ∂fairHaar)+
      (∫ x,nonemptyWalshEval v x*nonemptyWalshEval w x ∂fairHaar)
    simp_rw [show ∀ x, nonemptyWalshEval (u+v) x=
      nonemptyWalshEval u x+nonemptyWalshEval v x from fun x=>(nonemptyWalshLinear x).map_add u v,
      add_mul]
    exact integral_add (nonemptyWalsh_pair_integrable u w) (nonemptyWalsh_pair_integrable v w)
  map_smul' r u := by
    apply LinearMap.ext
    intro w
    change (∫ x,nonemptyWalshEval (r • u) x*nonemptyWalshEval w x ∂fairHaar)=
      r*(∫ x,nonemptyWalshEval u x*nonemptyWalshEval w x ∂fairHaar)
    simp_rw [show ∀ x,nonemptyWalshEval (r • u) x=r*nonemptyWalshEval u x
      from fun x=>(nonemptyWalshLinear x).map_smul r u, mul_assoc]
    exact integral_const_mul r _

theorem nonemptyWalshBilinear_apply (u v : NonemptyWalshCoefficients) :
    nonemptyWalshBilinear u v =
      ∫ x,nonemptyWalshEval u x*nonemptyWalshEval v x ∂fairHaar := rfl

noncomputable def coefficientColumnAverage (e : ℕ≃ℤ×Γ) :
    NonemptyWalshCoefficients→ₗ[ℝ]NonemptyWalshCoefficients :=
  (1/64:ℝ) • (∑ s : Letter, Finsupp.lmapDomain ℝ ℝ (physicalSupportColumn e s))

theorem coefficientColumnAverage_eval (e : ℕ≃ℤ×Γ) (u : NonemptyWalshCoefficients) (x : Cantor) :
    nonemptyWalshEval (coefficientColumnAverage e u) x =
      physicalColumnAverage e (nonemptyWalshEval u) x := by
  change nonemptyWalshLinear x (coefficientColumnAverage e u) = _
  rw [coefficientColumnAverage,LinearMap.smul_apply,map_smul,LinearMap.sum_apply,map_sum,smul_eq_mul]
  simp only [physicalColumnAverage,div_eq_mul_inv,one_mul]
  rw [mul_comm ((64:ℝ)⁻¹)]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finsupp.lmapDomain_apply]
  change (Finsupp.mapDomain (physicalSupportColumn e s) u).sum
      (fun A a=>a*physicalWalsh A.val x) = _
  rw [Finsupp.sum_mapDomain_index (fun _=>zero_mul _) (fun _ _ _=>add_mul _ _ _)]
  simp only [nonemptyWalshEval_eq_sum,physicalColumnOnly,physicalSupportColumn,
    FreeReindexing.supportMove_val,physicalWalsh_permute]

def physicalTapePermuteEquiv (e : Equiv.Perm ℕ) : Cantor≃ᵐCantor where
  toFun := physicalTapePermute e
  invFun := physicalTapePermute e.symm
  left_inv x := by funext n; simp [physicalTapePermute]
  right_inv x := by funext n; simp [physicalTapePermute]
  measurable_toFun := physicalTapePermute_measurable e
  measurable_invFun := physicalTapePermute_measurable e.symm

theorem physicalColumnOnly_reverse (e : ℕ≃ℤ×Γ) (s : Letter) (x : Cantor) :
    physicalColumnOnly e (reverseLetter s) (physicalColumnOnly e s x)=x := by
  funext n
  simp [physicalColumnOnly,physicalTapePermute,←(physicalColumnReindexing e).mul_apply,
    signed_reverse,(physicalColumnReindexing e).one_apply]

theorem physicalColumnOnly_integral_comp (e : ℕ≃ℤ×Γ) (s : Letter) (f : Cantor→ℝ) :
    (∫ x,f (physicalColumnOnly e s x) ∂fairHaar)=∫ x,f x ∂fairHaar :=
  (physicalTapePermute_preserves _).integral_comp
    (physicalTapePermuteEquiv ((physicalColumnReindexing e).permutation (signed s))).measurableEmbedding f

theorem coefficientColumnAverage_selfAdjoint (e : ℕ≃ℤ×Γ) (u v : NonemptyWalshCoefficients) :
    nonemptyWalshBilinear u (coefficientColumnAverage e v) =
      nonemptyWalshBilinear (coefficientColumnAverage e u) v := by
  have hI (a b : NonemptyWalshCoefficients) (s : Letter) :
      Integrable (fun x=>nonemptyWalshEval a x*nonemptyWalshEval b (physicalColumnOnly e s x)) fairHaar :=
    ((nonemptyWalshEval_continuous a).mul ((nonemptyWalshEval_continuous b).comp
      (physicalColumnOnly_continuous e s))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hS (s : Letter) :
      (∫ x,nonemptyWalshEval u x*nonemptyWalshEval v (physicalColumnOnly e s x) ∂fairHaar)=
      ∫ x,nonemptyWalshEval v x*nonemptyWalshEval u (physicalColumnOnly e (reverseLetter s) x) ∂fairHaar := by
    symm
    rw [←physicalColumnOnly_integral_comp e s]
    simp only [physicalColumnOnly_reverse,mul_comm]
  have hFold (a b : NonemptyWalshCoefficients) :
      nonemptyWalshBilinear a (coefficientColumnAverage e b)=
        (∑ s : Letter, ∫ x,nonemptyWalshEval a x*nonemptyWalshEval b (physicalColumnOnly e s x) ∂fairHaar)/64 := by
    simp_rw [nonemptyWalshBilinear_apply,coefficientColumnAverage_eval,physicalColumnAverage,
      ←mul_div_assoc,Finset.mul_sum,integral_div,integral_finsetSum _ (fun s _=>hI a b s)]
  have hSymm : nonemptyWalshBilinear (coefficientColumnAverage e u) v =
      nonemptyWalshBilinear v (coefficientColumnAverage e u) := by
    simp only [nonemptyWalshBilinear_apply,mul_comm]
  rw [hSymm,hFold,hFold]
  congr 1
  simp_rw [hS]
  exact Equiv.sum_comp (⟨reverseLetter,reverseLetter,reverseLetter_involutive,reverseLetter_involutive⟩ : Letter≃Letter)
    (fun s : Letter => (∫ x,nonemptyWalshEval v x*nonemptyWalshEval u (physicalColumnOnly e s x) ∂fairHaar))

theorem physicalColumnAverage_walsh_energy (e : ℕ≃ℤ×Γ) (u : NonemptyWalshCoefficients) :
    (∫ x,physicalColumnAverage e (nonemptyWalshEval u) x ^ 2 ∂fairHaar)≤
      (∫ x,nonemptyWalshEval u x ^ 2 ∂fairHaar)/16 := by
  have hB : ∀ a b, nonemptyWalshBilinear a b=nonemptyWalshBilinear b a := by
    intro a b
    simp only [nonemptyWalshBilinear_apply,mul_comm]
  have hP : ∀ a, 0≤nonemptyWalshBilinear a a := by
    intro a
    rw [nonemptyWalshBilinear_apply]
    exact integral_nonneg (fun x=>mul_self_nonneg _)
  have hQ : ∀ a, |nonemptyWalshBilinear a (coefficientColumnAverage e a)|≤
      (1/4:ℝ)*nonemptyWalshBilinear a a := by
    intro a
    simp_rw [nonemptyWalshBilinear_apply,coefficientColumnAverage_eval,←pow_two]
    let f := physicalWalshPoly a.support a Subtype.val
    change |∫ x, f x*physicalColumnAverage e f x ∂fairHaar|≤(1/4:ℝ)*(∫ x,(f x)^2 ∂fairHaar)
    linarith only [physicalColumnAverage_quadratic e a.support a]
  have h := selfAdjoint_square_bound nonemptyWalshBilinear (coefficientColumnAverage e)
    (1/4:ℝ) (by norm_num) (coefficientColumnAverage_selfAdjoint e) hB hP hQ u
  simp_rw [nonemptyWalshBilinear_apply,coefficientColumnAverage_eval,←pow_two] at h
  norm_num at h
  linarith only [h]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalColumnAverage_walsh_energy

open Set Function MeasureTheory
open scoped Classical BigOperators ENNReal
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
variable {S : Type*} [Fintype S]

noncomputable def finiteObservableAverage (child : S→X→X) (f : X→ℝ) (x : X) : ℝ :=
  (∑ s,f (child s x))/(Fintype.card S : ℝ)

noncomputable def childOccupancy (child : S→X→X) (A : Set X) (x : X) : ℕ :=
  (Finset.univ.filter (fun s=>child s x∈A)).card

omit [MeasurableSpace X] in
theorem finiteObservableAverage_indicator (child : S→X→X) (A : Set X)
    (q : ℝ) (x : X) (hS : Fintype.card S≠0) :
    finiteObservableAverage child (fun y=>A.indicator (fun _=> (1:ℝ)) y-q) x =
      (childOccupancy child A x : ℝ)/(Fintype.card S : ℝ)-q := by
  have hcard : (Fintype.card S : ℝ)≠0 := by exact_mod_cast hS
  unfold finiteObservableAverage childOccupancy
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ hcard]
  congr 1
  simp [Set.indicator]

theorem measurable_childOccupancy (child : S→X→X) (hC : ∀ s,Measurable (child s))
    (A : Set X) (hA : MeasurableSet A) : Measurable (childOccupancy child A) := by
  have he : childOccupancy child A = fun x=>∑ s:S,if child s x∈A then 1 else 0 := by
    funext x
    simp [childOccupancy]
  rw [he]
  exact Finset.measurable_fun_sum _ (fun s _=>
    Measurable.ite (hC s hA) measurable_const measurable_const)

/-- Exact printed 32-of-64 threshold conversion. The only analytic
input is the squared centered one-step physical average estimate. -/
theorem roster_half_small_event_of_energy (child : S→X→X)
    (h64 : Fintype.card S=64) (hC : ∀ s,Measurable (child s))
    (A : Set X) (hA : MeasurableSet A) (hq : μ.real A≤1/8)
    (hInt : Integrable (fun x=>
       finiteObservableAverage child (fun y=>A.indicator (fun _=> (1:ℝ)) y-μ.real A) x ^ 2) μ)
    (hEnergy : (∫ x,
       finiteObservableAverage child (fun y=>A.indicator (fun _=> (1:ℝ)) y-μ.real A) x ^ 2 ∂μ)
       ≤ μ.real A/16) :
    μ.real {x | 32≤childOccupancy child A x}≤μ.real A/2 := by
  let B := {x | 32≤childOccupancy child A x}
  let f (x : X) := finiteObservableAverage child
    (fun y=>A.indicator (fun _=> (1:ℝ)) y-μ.real A) x ^ 2
  have hB : MeasurableSet B :=
    (measurable_childOccupancy child hC A hA) (measurableSet_Ici : MeasurableSet (Ici (32:ℕ)))
  have hLower (x : X) :
      B.indicator (fun _=> (9/64:ℝ)) x ≤ f x := by
    by_cases hx : x∈B
    · rw [Set.indicator_of_mem hx]
      change 32≤childOccupancy child A x at hx
      have hxr : (32:ℝ)≤childOccupancy child A x := by exact_mod_cast hx
      dsimp only [f]
      rw [finiteObservableAverage_indicator _ _ _ _ (by rw [h64]; decide),h64]
      push_cast
      have hb : (3:ℝ)/8≤(childOccupancy child A x : ℝ)/64-μ.real A := by linarith
      nlinarith only [hb,mul_nonneg (show 0≤(childOccupancy child A x : ℝ)/64-μ.real A-3/8 by linarith)
        (show 0≤(childOccupancy child A x : ℝ)/64-μ.real A+3/8 by linarith)]
    · rw [Set.indicator_of_notMem hx]
      exact sq_nonneg _
  have hBound := integral_mono ((integrable_const (9/64:ℝ)).indicator hB) hInt hLower
  rw [integral_indicator hB,integral_const,smul_eq_mul,measureReal_restrict_apply_univ] at hBound
  have hN : 0≤μ.real A := ENNReal.toReal_nonneg
  change μ.real B≤_
  linarith

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.roster_half_small_event_of_energy

open Set Filter Topology Function MeasureTheory
open scoped Classical BigOperators ENNReal Topology
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

variable {X S : Type*} [MeasurableSpace X] [Fintype S]
variable {μ : Measure X} [IsProbabilityMeasure μ]
variable (child : S→X→X) (hC : ∀ s,MeasurePreserving (child s) μ μ)

omit [MeasurableSpace X] in
theorem finiteObservableAverage_abs_le_one {f : X→ℝ} (hf : ∀ x, |f x|≤1) (x : X) :
    |finiteObservableAverage child f x|≤1 := by
  unfold finiteObservableAverage
  rw [abs_div,abs_of_nonneg (show (0:ℝ)≤(Fintype.card S:ℝ) from Nat.cast_nonneg _)]
  by_cases h : Fintype.card S=0
  · simp [h]
  · have hp : (0:ℝ)<Fintype.card S := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    apply (div_le_iff₀ hp).mpr
    rw [one_mul]
    calc
      |∑ s,f (child s x)|≤∑ s,|f (child s x)| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ _s:S,(1:ℝ) := Finset.sum_le_sum (fun s _=>hf (child s x))
      _=(Fintype.card S:ℝ) := by simp

include hC

omit [IsProbabilityMeasure μ] in
theorem finiteObservableAverage_measurable {f : X→ℝ} (hf : Measurable f) :
    Measurable (finiteObservableAverage child f) :=
  (Finset.measurable_fun_sum _ (fun s _=>hf.comp (hC s).measurable)).div_const _

theorem finiteObservableAverage_energy_limit {f : X→ℝ} {F : ℕ→X→ℝ}
    (hF : ∀ n,Measurable (F n)) (hF₁ : ∀ n x, |F n x|≤1)
    (hLim : ∀ᵐ x ∂μ,Tendsto (fun n=>F n x) atTop (𝓝 (f x)))
    (c : ℝ) (hE : ∀ n,
      (∫ x,(finiteObservableAverage child (F n) x)^2 ∂μ)≤c*(∫ x,(F n x)^2 ∂μ)) :
    (∫ x,(finiteObservableAverage child f x)^2 ∂μ)≤c*(∫ x,(f x)^2 ∂μ) := by
  have hClip (y : ℝ) (hy : |y|≤1) : ‖y^2‖≤1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y)]
    have hb := abs_le.mp hy
    nlinarith only [mul_nonneg (show 0≤1-y by linarith) (show 0≤1+y by linarith)]
  have hLeft : Tendsto (fun n=>∫ x,(finiteObservableAverage child (F n) x)^2 ∂μ)
      atTop (𝓝 (∫ x,(finiteObservableAverage child f x)^2 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>(1:ℝ))
    · intro n
      exact ((finiteObservableAverage_measurable child hC (hF n)).pow_const 2).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all μ (fun x=>hClip _ (finiteObservableAverage_abs_le_one child (hF₁ n) x))
    · have hPull : ∀ᵐ x ∂μ, ∀ s, Tendsto (fun n=>F n (child s x)) atTop (𝓝 (f (child s x))) :=
        ae_all_iff.mpr (fun s=>(hC s).quasiMeasurePreserving.ae hLim)
      filter_upwards [hPull] with x hx
      exact ((tendsto_finsetSum Finset.univ (fun s _=>hx s)).div_const _).pow 2
  have hRight : Tendsto (fun n=>∫ x,(F n x)^2 ∂μ) atTop (𝓝 (∫ x,(f x)^2 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>(1:ℝ))
    · intro n
      exact ((hF n).pow_const 2).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all μ (fun x=>hClip _ (hF₁ n x))
    · exact hLim.mono (fun x hx=>hx.pow 2)
  exact le_of_tendsto_of_tendsto hLeft (tendsto_const_nhds.mul hRight) (Filter.Eventually.of_forall hE)

theorem finiteObservableAverage_energy_integrable {f : X→ℝ}
    (hf : Measurable f) (hfb : ∀ x, |f x|≤1) :
    Integrable (fun x=>(finiteObservableAverage child f x)^2) μ := by
  refine (integrable_const (1:ℝ)).mono' ((finiteObservableAverage_measurable child hC hf).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [] with x
  have h := abs_le.mp (finiteObservableAverage_abs_le_one child hfb x)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith only [mul_nonneg (show 0≤1-finiteObservableAverage child f x by linarith)
    (show 0≤1+finiteObservableAverage child f x by linarith)]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finiteObservableAverage_energy_limit

open Set Function MeasureTheory
open scoped Classical BigOperators
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.JPCube (Cantor fairHaar)

abbrev PhysicalWalshCoefficients := Finset ℕ→₀ℝ

noncomputable def physicalWalshEval (u : PhysicalWalshCoefficients) (x : Cantor) : ℝ :=
  u.sum (fun A a=>a*physicalWalsh A x)

theorem physicalWalshEval_poly (u : PhysicalWalshCoefficients) :
    physicalWalshEval u=physicalWalshPoly u.support u id := rfl

@[simp] theorem physicalWalshEval_zero (x : Cantor) : physicalWalshEval 0 x=0 := by
  simp [physicalWalshEval]

@[simp] theorem physicalWalshEval_single (A : Finset ℕ) (a : ℝ) (x : Cantor) :
    physicalWalshEval (Finsupp.single A a) x=a*physicalWalsh A x := by
  exact Finsupp.sum_single_index (zero_mul _)

@[simp] theorem physicalWalshEval_add (u v : PhysicalWalshCoefficients) (x : Cantor) :
    physicalWalshEval (u+v) x=physicalWalshEval u x+physicalWalshEval v x := by
  exact Finsupp.sum_add_index' (fun _=>zero_mul _) (fun _ _ _=>add_mul _ _ _)

@[simp] theorem physicalWalshEval_smul (c : ℝ) (u : PhysicalWalshCoefficients) (x : Cantor) :
    physicalWalshEval (c • u) x=c*physicalWalshEval u x := by
  rw [physicalWalshEval,Finsupp.sum_smul_index (fun _=>zero_mul _),physicalWalshEval,
    Finsupp.sum,Finsupp.sum,Finset.mul_sum]
  simp_rw [mul_assoc]

theorem physicalWalshEval_mapDomain (m : Finset ℕ→Finset ℕ)
    (u : PhysicalWalshCoefficients) (x : Cantor) :
    physicalWalshEval (Finsupp.mapDomain m u) x=u.sum (fun A a=>a*physicalWalsh (m A) x) :=
  Finsupp.sum_mapDomain_index (fun _=>zero_mul _) (fun _ _ _=>add_mul _ _ _)

theorem physicalWalshEval_tapePermute (e : Equiv.Perm ℕ)
    (u : PhysicalWalshCoefficients) (x : Cantor) :
    physicalWalshEval (Finsupp.mapDomain (fun A=>A.map e.toEmbedding) u) x=
      physicalWalshEval u (physicalTapePermute e x) := by
  rw [physicalWalshEval_mapDomain,physicalWalshEval]
  simp_rw [physicalWalsh_permute]

theorem walshSingleSquare (x : Cantor) (n : ℕ) : (walshSign (x n))^2=1 := by
  cases x n <;> norm_num [walshSign]

theorem physicalWalsh_toggleCoefficient (A : Finset ℕ) (n : ℕ) (x : Cantor) :
    physicalWalsh (if n∈A then A.erase n else insert n A) x =
      walshSign (x n)*physicalWalsh A x := by
  by_cases h : n∈A
  · rw [ite_eq_left h]
    have he := Finset.mul_prod_erase A (fun j=>walshSign (x j)) h
    change walshSign (x n)*physicalWalsh (A.erase n) x=physicalWalsh A x at he
    rw [←he,←mul_assoc,←pow_two,walshSingleSquare,one_mul]
  · rw [ite_eq_right h]
    exact Finset.prod_insert h

theorem physicalWalshEval_toggleCoefficient (u : PhysicalWalshCoefficients) (n : ℕ) (x : Cantor) :
    physicalWalshEval (Finsupp.mapDomain (fun A=>if n∈A then A.erase n else insert n A) u) x=
      walshSign (x n)*physicalWalshEval u x := by
  rw [physicalWalshEval_mapDomain,physicalWalshEval,Finsupp.sum,Finsupp.sum,Finset.mul_sum]
  simp only [physicalWalsh_toggleCoefficient]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Every function of an actual finite prefix is an exact physical
Walsh polynomial, with no topology required of its finite table. -/
theorem physicalWalshEval_of_finitePrefix (n : ℕ) (f : Cantor→ℝ)
    (hf : ∀ x y, (∀ i<n,x i=y i)→f x=f y) :
    ∃ u : PhysicalWalshCoefficients,physicalWalshEval u=f := by
  induction n generalizing f with
  | zero =>
    let z : Cantor := fun _=>false
    refine ⟨Finsupp.single ∅ (f z),?_⟩
    funext x
    rw [physicalWalshEval_single]
    simpa [physicalWalsh] using hf z x (fun _ h=>False.elim (Nat.not_lt_zero _ h))
  | succ n ih =>
    let f₀ (x : Cantor) := f (Function.update x n false)
    let f₁ (x : Cantor) := f (Function.update x n true)
    have hLocal (b : Bool) (x y : Cantor) (h : ∀ i<n,x i=y i) :
        f (Function.update x n b)=f (Function.update y n b) := by
      apply hf
      intro i hi
      by_cases he : i=n
      · subst i
        simp
      · simpa [Function.update_of_ne he] using h i (by omega)
    obtain ⟨u,hu⟩ := ih f₀ (hLocal false)
    obtain ⟨v,hv⟩ := ih f₁ (hLocal true)
    let w := Finsupp.mapDomain (fun A : Finset ℕ=>if n∈A then A.erase n else insert n A)
      (u+(-1:ℝ) • v)
    refine ⟨(1/2:ℝ) • (u+v+w),?_⟩
    funext x
    simp only [physicalWalshEval_smul,physicalWalshEval_add,w,
      physicalWalshEval_toggleCoefficient,hu,hv]
    cases h : x n
    · have he : Function.update x n false=x := h ▸ Function.update_eq_self n x
      simp [walshSign,f₀,he]
      ring
    · have he : Function.update x n true=x := h ▸ Function.update_eq_self n x
      simp [walshSign,f₁,he]
      ring

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalWalshEval_of_finitePrefix

open Set Function MeasureTheory
open scoped Classical BigOperators
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.JPCube (Cantor fairHaar)

theorem physicalWalshEval_mean (u : PhysicalWalshCoefficients) :
    (∫ x,physicalWalshEval u x ∂fairHaar)=u ∅ := by
  rw [physicalWalshEval_poly]
  have hOne (x : Cantor) : physicalWalshPoly ({()} : Finset Unit) (fun _=>1) (fun _=>∅) x=1 := by
    simp [physicalWalshPoly,physicalWalsh]
  have he (x : Cantor) : physicalWalshPoly u.support u id x=
      physicalWalshPoly ({()} : Finset Unit) (fun _=>1) (fun _=>∅) x*
        physicalWalshPoly u.support u id x := by rw [hOne,one_mul]
  rw [show physicalWalshPoly u.support u id = (fun x=>
      physicalWalshPoly ({()} : Finset Unit) (fun _=>1) (fun _=>∅) x*
        physicalWalshPoly u.support u id x) from funext he]
  rw [physicalWalshPoly_pairing]
  simp only [Finset.sum_singleton,id_eq,one_mul]
  rw [Finset.sum_ite_eq]
  by_cases h : (∅ : Finset ℕ)∈u.support
  · rw [ite_eq_left h]
  · rw [ite_eq_right h,Finsupp.notMem_support_iff.mp h]

theorem nonemptyWalshEval_of_mean_zero (f : Cantor→ℝ)
    (hf : ∃ u,physicalWalshEval u=f) (h0 : (∫ x,f x ∂fairHaar)=0) :
    ∃ v,nonemptyWalshEval v=f := by
  obtain ⟨u,rfl⟩:=hf
  let P : Finset ℕ→Prop := Finset.Nonempty
  have hEmpty : u ∅=0 := (physicalWalshEval_mean u).symm.trans h0
  let v := Finsupp.subtypeDomain P u
  have hMem (A : Finset ℕ) (h : A∈u.support) : P A := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    exact (Finsupp.mem_support_iff.mp h) (he ▸ hEmpty)
  refine ⟨v,?_⟩
  funext x
  simp only [nonemptyWalshEval_eq_sum,physicalWalshEval,Finsupp.sum,v,
    Finsupp.support_subtypeDomain,Finsupp.subtypeDomain_apply]
  calc
    _ = ∑ A∈(u.support.subtype P).map (Function.Embedding.subtype P),u A*physicalWalsh A x :=
      (Finset.sum_map (u.support.subtype P) (Function.Embedding.subtype P)
        (fun A=>u A*physicalWalsh A x)).symm
    _ = _ := by rw [Finset.subtype_map_of_mem hMem]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nonemptyWalshEval_of_mean_zero

open Set Filter Topology Function MeasureTheory
open scoped Classical BigOperators ENNReal Topology
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter4.Eggleston

noncomputable def haarCenteredPrefix (A : Set Cantor) (n : ℕ) (x : Cantor) : ℝ :=
  cantorPrefixObservations.density fairHaar A n x-fairHaar.real A

noncomputable def haarCenteredEvent (A : Set Cantor) (x : Cantor) : ℝ :=
  A.indicator (fun _=>(1:ℝ)) x-fairHaar.real A

theorem haarCenteredEvent_measurable (A : Set Cantor) (hA : MeasurableSet A) :
    Measurable (haarCenteredEvent A) := (measurable_const.indicator hA).sub measurable_const

theorem haarCenteredPrefix_measurable (A : Set Cantor) (hA : MeasurableSet A) (n : ℕ) :
    Measurable (haarCenteredPrefix A n) :=
  (cantorPrefixObservations.measurable_density fairHaar A hA haar_prefix_real_ne_zero n).sub
    measurable_const

theorem haarCenteredPrefix_tendsto (A : Set Cantor) (hA : MeasurableSet A) :
    ∀ᵐ x ∂fairHaar,Tendsto (fun n=>haarCenteredPrefix A n x) atTop (𝓝 (haarCenteredEvent A x)) :=
  (haar_dyadic_density_ae A hA).mono (fun _x h=>h.sub tendsto_const_nhds)

theorem haarCenteredPrefix_mean (A : Set Cantor) (hA : MeasurableSet A) (n : ℕ) :
    (∫ x,haarCenteredPrefix A n x ∂fairHaar)=0 := by
  let f := A.indicator (1 : Cantor→ℝ)
  have hi : Integrable f fairHaar := (integrable_const (1:ℝ)).indicator hA
  have he (x : Cantor) : haarCenteredPrefix A n x =
      (fairHaar[f | cantorPrefixObservations.filt n]) x-fairHaar.real A := by
    unfold haarCenteredPrefix
    rw [cantorPrefixObservations.density_eq_average_indicator fairHaar A hA,
      cantorPrefixObservations.average_condExp_eq fairHaar f hi n x (haar_prefix_real_ne_zero n x)]
  simp_rw [he]
  rw [integral_sub integrable_condExp (integrable_const _),
    integral_condExp (cantorPrefixObservations.filt.le n),integral_indicator_one hA,integral_const]
  simp [measureReal_def]

theorem haarCenteredPrefix_read (A : Set Cantor) (n : ℕ) (x y : Cantor)
    (h : ∀ i<n,x i=y i) : haarCenteredPrefix A n x=haarCenteredPrefix A n y := by
  unfold haarCenteredPrefix PrefixObservations.density
  have he : cantorPrefixObservations.cell n x=cantorPrefixObservations.cell n y := by
    rw [cantorPrefixObservations_cell,cantorPrefixObservations_cell]
    ext z
    simp only [PiNat.mem_cylinder_iff]
    exact ⟨fun h' i hi=>(h' i hi).trans (h i hi),fun h' i hi=>(h' i hi).trans (h i hi).symm⟩
  rw [he]

theorem haarCenteredPrefix_abs_le_one (A : Set Cantor) (n : ℕ) (x : Cantor) :
    |haarCenteredPrefix A n x|≤1 := by
  let d := cantorPrefixObservations.density fairHaar A n x
  have h₁ : 0≤d := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h₂ : d≤1 := by
    have hp : 0<fairHaar.real (cantorPrefixObservations.cell n x) :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (haar_prefix_real_ne_zero n x).symm
    exact (div_le_one hp).mpr (measureReal_mono inter_subset_left)
  have hq₁ : 0≤fairHaar.real A := ENNReal.toReal_nonneg
  have hq₂ : fairHaar.real A≤1 := calc
    _ ≤ fairHaar.real univ := measureReal_mono (subset_univ A)
    _ = 1 := by simp
  change |d-fairHaar.real A|≤1
  rw [abs_le]
  constructor <;> linarith

theorem haarCenteredEvent_abs_le_one (A : Set Cantor) (x : Cantor) :
    |haarCenteredEvent A x|≤1 := by
  have hq₁ : 0≤fairHaar.real A := ENNReal.toReal_nonneg
  have hq₂ : fairHaar.real A≤1 := calc
    _ ≤ fairHaar.real univ := measureReal_mono (subset_univ A)
    _ = 1 := by simp
  unfold haarCenteredEvent
  by_cases hx : x∈A
  · rw [Set.indicator_of_mem hx,abs_le]
    constructor <;> linarith
  · rw [Set.indicator_of_notMem hx,abs_le]
    constructor <;> linarith

theorem haarCenteredEvent_squared_integral (A : Set Cantor) (hA : MeasurableSet A) :
    (∫ x,haarCenteredEvent A x ^ 2 ∂fairHaar)=
      fairHaar.real A*(1-fairHaar.real A) := by
  let q := fairHaar.real A
  have he (x : Cantor) : haarCenteredEvent A x ^ 2=
      A.indicator (fun _=>(1-2*q:ℝ)) x+q^2 := by
    by_cases hx : x∈A
    · simp [haarCenteredEvent,q,hx]
      ring
    · simp [haarCenteredEvent,q,hx]
  simp_rw [he]
  rw [integral_add ((integrable_const _).indicator hA) (integrable_const _),
    integral_indicator hA,integral_const,integral_const,smul_eq_mul,smul_eq_mul,
    measureReal_restrict_apply_univ]
  simp [q]
  ring

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.haarCenteredPrefix_mean
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.haarCenteredEvent_squared_integral

open Set Filter Topology Function MeasureTheory
open scoped Classical BigOperators ENNReal Topology
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.JPCube (Cantor fairHaar)
open FreeGroupColumn

def physicalRowOnly (e : ℕ≃ℤ×Γ) : Cantor→Cantor :=
  physicalTapePermute (physicalAddressReindex e physicalRowAddress)

theorem physicalChild_average_row (e : ℕ≃ℤ×Γ) (f : Cantor→ℝ) (x : Cantor) :
    finiteObservableAverage (physicalFreeGroupChild e) f x =
      physicalColumnAverage e f (physicalRowOnly e x) := by
  have hcard : Fintype.card Letter=64 := by simp [Letter,Fintype.card_prod]
  unfold finiteObservableAverage physicalColumnAverage
  rw [hcard,Nat.cast_ofNat]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  funext n
  simp [physicalFreeGroupChild,physicalRowOnly,physicalColumnOnly,physicalColumnReindexing,
    physicalTapePermute,physicalAddressReindex,physicalRowAddress,physicalColumnAddress,
    Equiv.prodCongr_apply,Prod.map,signed,physicalLetterGenerator]

theorem physicalChild_finiteCentered_energy (e : ℕ≃ℤ×Γ) (u : NonemptyWalshCoefficients) :
    (∫ x,finiteObservableAverage (physicalFreeGroupChild e) (nonemptyWalshEval u) x ^ 2 ∂fairHaar)
      ≤(∫ x, nonemptyWalshEval u x ^ 2 ∂fairHaar)/16 := by
  simp_rw [physicalChild_average_row]
  rw [show (∫ x,physicalColumnAverage e (nonemptyWalshEval u) (physicalRowOnly e x)^2 ∂fairHaar)=
      (∫ x,physicalColumnAverage e (nonemptyWalshEval u) x^2 ∂fairHaar) from
    (physicalTapePermute_preserves (physicalAddressReindex e physicalRowAddress)).integral_comp
      (physicalTapePermuteEquiv (physicalAddressReindex e physicalRowAddress)).measurableEmbedding
      (fun x=>physicalColumnAverage e (nonemptyWalshEval u) x^2)]
  exact physicalColumnAverage_walsh_energy e u

theorem physicalChild_centered_event_energy (e : ℕ≃ℤ×Γ) (A : Set Cantor) (hA : MeasurableSet A) :
    (∫ x,finiteObservableAverage (physicalFreeGroupChild e) (haarCenteredEvent A) x ^ 2 ∂fairHaar)
      ≤fairHaar.real A/16 := by
  have h := finiteObservableAverage_energy_limit (physicalFreeGroupChild e)
    (physicalFreeGroupChild_preserves e) (haarCenteredPrefix_measurable A hA)
    (haarCenteredPrefix_abs_le_one A) (haarCenteredPrefix_tendsto A hA) (1/16:ℝ) ?_
  · rw [haarCenteredEvent_squared_integral A hA] at h
    have hq : 0≤fairHaar.real A := ENNReal.toReal_nonneg
    nlinarith only [h,sq_nonneg (fairHaar.real A)]
  · intro n
    obtain ⟨u,hu⟩ := nonemptyWalshEval_of_mean_zero (haarCenteredPrefix A n)
      (physicalWalshEval_of_finitePrefix n _ (haarCenteredPrefix_read A n))
      (haarCenteredPrefix_mean A hA n)
    rw [←hu]
    linarith only [physicalChild_finiteCentered_energy e u]

/-- The physical shift-roster estimate used by the published
decoding recurrence, for every Borel event of original mass ≤ 1/8. -/
theorem printed_physical_free_group_expansion_831 (e : ℕ≃ℤ×Γ)
    (A : Set Cantor) (hA : MeasurableSet A) (hq : fairHaar A≤1/8) :
    fairHaar {x | 32≤childOccupancy (physicalFreeGroupChild e) A x}≤fairHaar A/2 := by
  have hcard : Fintype.card PhysicalLetter=64 := by simp [PhysicalLetter,Fintype.card_prod]
  have hq' : fairHaar.real A≤1/8 := by
    rw [measureReal_def]
    rw [show (1/8:ℝ)=(1/8:ℝ≥0∞).toReal by norm_num]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by norm_num)).mpr hq
  have hC := physicalFreeGroupChild_preserves e
  have hInt := finiteObservableAverage_energy_integrable (physicalFreeGroupChild e) hC
    (haarCenteredEvent_measurable A hA) (haarCenteredEvent_abs_le_one A)
  have h := roster_half_small_event_of_energy fairHaar (physicalFreeGroupChild e) hcard
    (fun s=>(hC s).measurable) A hA hq' hInt (physicalChild_centered_event_energy e A hA)
  have hTop : fairHaar A/2≠⊤ := by
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (by norm_num)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hTop).mp
  simpa [measureReal_def,ENNReal.toReal_div] using h

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.printed_physical_free_group_expansion_831


open Set Function MeasureTheory
open scoped Classical ENNReal BigOperators
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.JPCube (Cantor fairHaar)
open FreeGroupColumn

theorem childOccupancy_reindex {X L S : Type*} [Fintype L] [Fintype S]
    (r : L≃S) (T : S→X→X) (A : Set X) (x : X) :
    childOccupancy (fun j=>T (r j)) A x=childOccupancy T A x := by
  unfold childOccupancy
  have he : (Finset.univ.filter (fun j : L=>T (r j) x∈A)).map r.toEmbedding =
      Finset.univ.filter (fun j : S=>T j x∈A) := by
    ext y
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro h
      exact Finset.mem_map.mpr ⟨r.symm y,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using (Finset.mem_filter.mp h).2⟩,
        r.apply_symm_apply y⟩
  exact ((Finset.card_map _).symm.trans (congrArg Finset.card he))

/-- Change only the order of the 64 genuine physical slots. Its event
is the literal threshold event fed to the fixed-mask recurrence. -/
theorem printed_physical_free_group_expansion_fin64_831 (e : ℕ≃ℤ×Γ)
    (r : Fin 64≃PhysicalLetter) (A : Set Cantor) (hA : MeasurableSet A) (hq : fairHaar A≤1/8) :
    fairHaar {x | 32≤childOccupancy (fun j=>physicalFreeGroupChild e (r j)) A x}≤fairHaar A/2 := by
  simp_rw [childOccupancy_reindex r]
  exact printed_physical_free_group_expansion_831 e A hA hq

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.printed_physical_free_group_expansion_fin64_831


section ActualOperationalAndArithmetic
section
open Part
def PFun (α β : Type*) :=
  α → Part β

/-- `α →. β` is notation for the type `PFun α β` of partial functions from `α` to `β`. -/
infixr:25 " →. " => PFun


namespace PFun
variable {α β : Type*}
@[coe]
protected def lift (f : α → β) : α →. β := fun a => Part.some (f a)
instance coe : Coe (α → β) (α →. β) := ⟨PFun.lift⟩
end PFun

namespace Nat

section Rfind

variable (p : ℕ →. Bool)

private def lbp (m n : ℕ) : Prop :=
  m = n + 1 ∧ ∀ k ≤ n, false ∈ p k

private theorem wf_lbp (H : ∃ n, true ∈ p n ∧ ∀ k < n, (p k).Dom) : WellFounded (lbp p) :=
  ⟨by
    let ⟨n, pn⟩ := H
    suffices ∀ m k, n ≤ k + m → Acc (lbp p) k by exact fun a => this _ _ (Nat.le_add_left _ _)
    intro m k kn
    induction m generalizing k with (refine ⟨_, fun y r => ?_⟩; rcases r with ⟨rfl, a⟩)
    | zero => injection mem_unique pn.1 (a _ kn)
    | succ m IH => exact IH _ (by rw [Nat.add_right_comm]; exact kn)⟩

variable (H : ∃ n, true ∈ p n ∧ ∀ k < n, (p k).Dom)

/-- Find the smallest `n` satisfying `p n`, where all `p k` for `k < n` are defined as false.
Returns a subtype. -/
def rfindX : { n // true ∈ p n ∧ ∀ m < n, false ∈ p m } :=
  suffices ∀ k, (∀ n < k, false ∈ p n) → { n // true ∈ p n ∧ ∀ m < n, false ∈ p m } from
    this 0 fun _ => (Nat.not_lt_zero _).elim
  @WellFounded.fix _ _ (lbp p) (wf_lbp p H)
    (by
      intro m IH al
      have pm : (p m).Dom := by
        rcases H with ⟨n, h₁, h₂⟩
        rcases lt_trichotomy m n with (h₃ | h₃ | h₃)
        · exact h₂ _ h₃
        · rw [h₃]
          exact h₁.fst
        · injection mem_unique h₁ (al _ h₃)
      cases e : (p m).get pm
      · suffices ∀ᵉ k ≤ m, false ∈ p k from IH _ ⟨rfl, this⟩ fun n h => this _ (le_of_lt_succ h)
        intro n h
        rcases h.lt_or_eq_dec with h | h
        · exact al _ h
        · rw [h]
          exact ⟨_, e⟩
      · exact ⟨m, ⟨_, e⟩, al⟩)

end Rfind

/-- Find the smallest `n` satisfying `p n`, where all `p k` for `k < n` are defined as false.
Returns a `Part`. -/
def rfind (p : ℕ →. Bool) : Part ℕ :=
  ⟨_, fun h => (rfindX p h).1⟩

theorem rfind_spec {p : ℕ →. Bool} {n : ℕ} (h : n ∈ rfind p) : true ∈ p n :=
  h.snd ▸ (rfindX p h.fst).2.1

theorem rfind_min {p : ℕ →. Bool} {n : ℕ} (h : n ∈ rfind p) : ∀ {m : ℕ}, m < n → false ∈ p m :=
  @(h.snd ▸ @((rfindX p h.fst).2.2))

@[simp]
theorem rfind_dom {p : ℕ →. Bool} :
    (rfind p).Dom ↔ ∃ n, true ∈ p n ∧ ∀ {m : ℕ}, m < n → (p m).Dom :=
  Iff.rfl

theorem rfind_dom' {p : ℕ →. Bool} :
    (rfind p).Dom ↔ ∃ n, true ∈ p n ∧ ∀ {m : ℕ}, m ≤ n → (p m).Dom :=
  exists_congr fun _ =>
    and_congr_right fun pn =>
      ⟨fun H _ h => (Decidable.eq_or_lt_of_le h).elim (fun e => e.symm ▸ pn.fst) (H _), fun H _ h =>
        H (le_of_lt h)⟩

@[simp]
theorem mem_rfind {p : ℕ →. Bool} {n : ℕ} :
    n ∈ rfind p ↔ true ∈ p n ∧ ∀ {m : ℕ}, m < n → false ∈ p m :=
  ⟨fun h => ⟨rfind_spec h, @rfind_min _ _ h⟩, fun ⟨h₁, h₂⟩ => by
    let ⟨m, hm⟩ := dom_iff_mem.1 <| (@rfind_dom p).2 ⟨_, h₁, fun {m} mn => (h₂ mn).fst⟩
    rcases lt_trichotomy m n with (h | h | h)
    · injection mem_unique (h₂ h) (rfind_spec hm)
    · rwa [← h]
    · injection mem_unique h₁ (rfind_min hm h)⟩

end Nat

namespace Nat

/--
The type of partial functions recursive in a set of oracles `O` is the smallest type containing
the constant zero, the successor, left and right projections, each oracle `g ∈ O`,
and is closed under pairing, composition, primitive recursion, and μ-recursion.
-/
protected inductive RecursiveIn (O : Set (ℕ →. ℕ)) : (ℕ →. ℕ) → Prop
  | zero : Nat.RecursiveIn O fun _ => 0
  | succ : Nat.RecursiveIn O Nat.succ
  | left : Nat.RecursiveIn O fun n => (Nat.unpair n).1
  | right : Nat.RecursiveIn O fun n => (Nat.unpair n).2
  | oracle : ∀ g ∈ O, Nat.RecursiveIn O g
  | pair {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun n => (Nat.pair <$> f n <*> h n)
  | comp {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun n => h n >>= f
  | prec {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun p =>
        let (a, n) := Nat.unpair p
        n.rec (f a) fun y IH => do
          let i ← IH
          h (Nat.pair a (Nat.pair y i))
  | rfind {f : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) :
      Nat.RecursiveIn O fun a =>
        Nat.rfind fun n => (fun m => m = 0) <$> f (Nat.pair a n)

end Nat

end

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
abbrev Baire := ℕ → ℕ
end InvariantsUniversality.CompactIncompatibility.TreeLower

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function

/-- Syntax for one fixed numerical oracle, pairing, composition,
primitive recursion, and partial minimization. The clocked evaluator
below is a new explicit arithmetic intermediate language; it is not
identified with the earlier register-machine bank. -/
inductive Expr where
  | zero | succ | left | right | oracle
  | pair : Expr → Expr → Expr
  | comp : Expr → Expr → Expr
  | prim : Expr → Expr → Expr
  | mu : Expr → Expr

def SuccessExtends {A : Type} (u v : Option A) : Prop :=
  ∀ a, u=some a → v=some a

theorem extends_refl {A : Type} (a : Option A) : SuccessExtends a a := fun _ h => h

theorem extends_bind {A B : Type} {u v : Option A} (h : SuccessExtends u v)
    {f g : A → Option B} (h' : ∀ a, SuccessExtends (f a) (g a)) :
    SuccessExtends (u.bind f) (v.bind g) := by
  intro b hb
  cases hu : u with
  | none => rw [hu] at hb; contradiction
  | some a =>
    rw [h a hu]
    rw [hu] at hb
    exact h' a b hb

/-- A known positive result permits continuing. An undefined earlier
test cannot be skipped when certifying a later zero. -/
def boundedSearch (f : ℕ → Option ℕ) : ℕ → ℕ → Option ℕ
  | 0,_ => none
  | N+1,i =>
    match f i with
    | none => none
    | some 0 => some i
    | some (_+1) => boundedSearch f N (i+1)

theorem boundedSearch_extends {f g : ℕ → Option ℕ}
    (h : ∀ i, SuccessExtends (f i) (g i)) {m N : ℕ} (hN : m≤N) (i : ℕ) :
    SuccessExtends (boundedSearch f m i) (boundedSearch g N i) := by
  induction m generalizing N i with
  | zero => intro a ha; contradiction
  | succ m ih =>
    cases N with
    | zero => omega
    | succ N =>
      intro a ha
      cases hf : f i with
      | none => rw [boundedSearch,hf] at ha; contradiction
      | some z =>
        have hg := h i z hf
        cases z with
        | zero => simpa only [boundedSearch,hf,hg] using ha
        | succ z =>
          rw [boundedSearch,hf] at ha
          rw [boundedSearch,hg]
          exact ih (Nat.le_of_succ_le_succ hN) (i+1) a ha

def evalFuel (p : Baire) : ℕ → Expr → ℕ → Option ℕ
  | 0,_,_ => none
  | F+1,c,i =>
    match c with
    | .zero => some 0
    | .succ => some (i+1)
    | .left => some (Nat.unpair i).1
    | .right => some (Nat.unpair i).2
    | .oracle => some (p i)
    | .pair a b => (evalFuel p F a i).bind fun m =>
      (evalFuel p F b i).bind fun n => some (Nat.pair m n)
    | .comp a b => (evalFuel p F b i).bind (evalFuel p F a)
    | .prim a b =>
      let (x,n) := Nat.unpair i
      match n with
      | 0 => evalFuel p F a x
      | n+1 => (evalFuel p F (.prim a b) (Nat.pair x n)).bind fun r =>
        evalFuel p F b (Nat.pair x (Nat.pair n r))
    | .mu a => boundedSearch (fun n => evalFuel p F a (Nat.pair i n)) (F+1) 0

theorem evalFuel_succ_extends (p : Baire) (F : ℕ) :
    ∀ c i, SuccessExtends (evalFuel p F c i) (evalFuel p (F+1) c i) := by
  induction F with
  | zero => intro c i a ha; contradiction
  | succ F ih =>
    intro c i
    cases c with
    | zero | succ | left | right | oracle => exact extends_refl _
    | pair a b =>
      exact extends_bind (ih a i) (fun _ => extends_bind (ih b i) (fun _ => extends_refl _))
    | comp a b =>
      exact extends_bind (ih b i) (ih a)
    | prim a b =>
      simp only [evalFuel]
      rcases Nat.unpair i with ⟨x,n⟩
      cases n with
      | zero => exact ih a x
      | succ n => exact extends_bind (ih (.prim a b) (Nat.pair x n)) (fun r => ih b _)
    | mu a =>
      exact boundedSearch_extends (fun n => ih a (Nat.pair i n)) (Nat.le_succ _) 0

theorem evalFuel_extends (p : Baire) {F G : ℕ} (h : F≤G) (c : Expr) (i : ℕ) :
    SuccessExtends (evalFuel p F c i) (evalFuel p G c i) := by
  induction G,h using Nat.le_induction with
  | base => exact extends_refl _
  | succ G h ih =>
    intro a ha
    exact evalFuel_succ_extends p G c i a (ih a ha)

def Evaluates (p : Baire) (c : Expr) (i a : ℕ) : Prop := ∃ F, evalFuel p F c i=some a

theorem evaluates_unique {p : Baire} {c : Expr} {i a b : ℕ}
    (ha : Evaluates p c i a) (hb : Evaluates p c i b) : a=b := by
  obtain ⟨F,hF⟩ := ha
  obtain ⟨G,hG⟩ := hb
  exact Option.some.inj ((evalFuel_extends p (le_max_left F G) c i a hF).symm.trans
    (evalFuel_extends p (le_max_right F G) c i b hG))

theorem evaluates_comp {p : Baire} {a b : Expr} {i z : ℕ} :
    Evaluates p (.comp a b) i z ↔ ∃ y, Evaluates p b i y ∧ Evaluates p a y z := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · cases he : evalFuel p F b i with
      | none => rw [evalFuel,he] at h; contradiction
      | some y =>
        rw [evalFuel,he] at h
        exact ⟨y,⟨F,he⟩,⟨F,h⟩⟩
  · rintro ⟨y,⟨F,hF⟩,⟨G,hG⟩⟩
    refine ⟨max F G+1,?_⟩
    rw [evalFuel,evalFuel_extends p (le_max_left F G) b i y hF]
    exact evalFuel_extends p (le_max_right F G) a y z hG

theorem evaluates_prim_zero {p : Baire} {a b : Expr} {x z : ℕ} :
    Evaluates p (.prim a b) (Nat.pair x 0) z ↔ Evaluates p a x z := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · exact ⟨F,by simpa only [evalFuel,Nat.unpair_pair] using h⟩
  · rintro ⟨F,h⟩
    exact ⟨F+1,by simpa only [evalFuel,Nat.unpair_pair] using h⟩

theorem evaluates_prim_succ {p : Baire} {a b : Expr} {x n z : ℕ} :
    Evaluates p (.prim a b) (Nat.pair x (n+1)) z ↔
      ∃ y, Evaluates p (.prim a b) (Nat.pair x n) y ∧ Evaluates p b (Nat.pair x (Nat.pair n y)) z := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · simp only [evalFuel,Nat.unpair_pair] at h
      cases he : evalFuel p F (.prim a b) (Nat.pair x n) with
      | none => rw [he] at h; contradiction
      | some y => rw [he] at h; exact ⟨y,⟨F,he⟩,⟨F,h⟩⟩
  · rintro ⟨y,⟨F,hF⟩,⟨G,hG⟩⟩
    refine ⟨max F G+1,?_⟩
    simp only [evalFuel,Nat.unpair_pair]
    rw [evalFuel_extends p (le_max_left F G) (.prim a b) (Nat.pair x n) y hF]
    exact evalFuel_extends p (le_max_right F G) b (Nat.pair x (Nat.pair n y)) z hG

#print axioms evalFuel_extends
#print axioms evaluates_unique
#print axioms evaluates_comp
#print axioms evaluates_prim_succ
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic



open Set
open scoped Classical
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

def visibleVotes (v : Fin 64→Option Bool) (b : Bool) : Finset (Fin 64) :=
  Finset.univ.filter (fun i=>v i=some b)

theorem mem_visibleVotes (v : Fin 64→Option Bool) (b : Bool) (i : Fin 64) :
    i∈visibleVotes v b ↔ v i=some b := by simp [visibleVotes]

theorem visibleVotes_incompatible (v : Fin 64→Option Bool) :
    ¬(33≤(visibleVotes v false).card ∧ 33≤(visibleVotes v true).card) := by
  have hd : Disjoint (visibleVotes v false) (visibleVotes v true) := by
    apply Finset.disjoint_left.mpr
    intro i hf ht
    have h := ((mem_visibleVotes v false i).mp hf).symm.trans ((mem_visibleVotes v true i).mp ht)
    cases h
  have h := Finset.card_le_card
    (Finset.subset_univ (visibleVotes v false ∪ visibleVotes v true))
  rw [Finset.card_union_of_disjoint hd,Finset.card_univ,Fintype.card_fin] at h
  omega

/-- A finite clock instant returns an opinion only with 33 matching
actual answers. Neither an unfinished reply nor a hypothesis about
termination counts as a vote. -/
def majorityVote (v : Fin 64→Option Bool) : Option Bool :=
  if 33≤(visibleVotes v true).card then some true
  else if 33≤(visibleVotes v false).card then some false else none

theorem majorityVote_exact (v : Fin 64→Option Bool) (b : Bool) :
    majorityVote v=some b ↔ 33≤(visibleVotes v b).card := by
  cases b with
  | true =>
    by_cases ht : 33≤(visibleVotes v true).card
    · simp [majorityVote,ht]
    · by_cases hf : 33≤(visibleVotes v false).card <;> simp [majorityVote,ht,hf]
  | false =>
    by_cases hf : 33≤(visibleVotes v false).card
    · have ht : ¬33≤(visibleVotes v true).card :=
        fun ht=>visibleVotes_incompatible v ⟨hf,ht⟩
      simp [majorityVote,ht,hf]
    · by_cases ht : 33≤(visibleVotes v true).card <;> simp [majorityVote,ht,hf]

theorem majorityVote_extends {v w : Fin 64→Option Bool}
    (h : ∀ i b,v i=some b→w i=some b) (b : Bool) :
    majorityVote v=some b→majorityVote w=some b := by
  intro hv
  apply (majorityVote_exact w b).mpr
  refine ((majorityVote_exact v b).mp hv).trans (Finset.card_le_card ?_)
  intro i hi
  exact (mem_visibleVotes w b i).mpr (h i b ((mem_visibleVotes v b i).mp hi))

noncomputable def eventualVotes (v : ℕ→Fin 64→Option Bool) (b : Bool) : Finset (Fin 64) :=
  Finset.univ.filter (fun i=>∃ F,v F i=some b)

theorem finite_dovetail_vote_exact (v : ℕ→Fin 64→Option Bool)
    (stable : ∀ {F G : ℕ},F≤G→∀ i b,v F i=some b→v G i=some b) (b : Bool) :
    (∃ F,majorityVote (v F)=some b) ↔ 33≤(eventualVotes v b).card := by
  constructor
  · rintro ⟨F,hF⟩
    refine ((majorityVote_exact _ _).mp hF).trans (Finset.card_le_card ?_)
    intro i hi
    simp only [eventualVotes,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨F,(mem_visibleVotes _ _ _).mp hi⟩
  · intro hv
    let witness (i : Fin 64) :=
      if h : ∃ F,v F i=some b then Nat.find h else 0
    let F := (eventualVotes v b).sup witness
    refine ⟨F,(majorityVote_exact _ _).mpr (hv.trans (Finset.card_le_card ?_))⟩
    intro i hi
    have he : ∃ G,v G i=some b :=
      (Finset.mem_filter.mp (show i∈Finset.univ.filter (fun i=>∃ G,v G i=some b) from hi)).2
    have hW : v (witness i) i=some b := by
      rw [show witness i=Nat.find he from dite_eq_left he]
      exact Nat.find_spec he
    exact (mem_visibleVotes _ _ _).mpr (stable (Finset.le_sup hi) i b hW)

/-- One partial bit, defined by the successes of the same executable
finite-fuel search. The chosen witness only presents its partial graph;
finite evaluation itself is majorityVote and never tests totality. -/
noncomputable def partialMajorityVote (v : ℕ→Fin 64→Option Bool) : Part Bool :=
  ⟨∃ F b,majorityVote (v F)=some b,fun h=>h.choose_spec.choose⟩

theorem partialMajorityVote_at_fuel (v : ℕ→Fin 64→Option Bool)
    (stable : ∀ {F G : ℕ},F≤G→∀ i b,v F i=some b→v G i=some b)
    (b : Bool) : b∈partialMajorityVote v ↔ ∃ F,majorityVote (v F)=some b := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h.choose,h.choose_spec.choose_spec⟩
  · rintro ⟨G,hG⟩
    have h : ∃ F a,majorityVote (v F)=some a := ⟨G,b,hG⟩
    refine ⟨h,?_⟩
    have h₁ := majorityVote_extends (stable (le_max_left h.choose G))
      h.choose_spec.choose h.choose_spec.choose_spec
    have h₂ := majorityVote_extends (stable (le_max_right h.choose G)) b hG
    exact Option.some.inj (h₁.symm.trans h₂)

theorem partialMajorityVote_exact (v : ℕ→Fin 64→Option Bool)
    (stable : ∀ {F G : ℕ},F≤G→∀ i b,v F i=some b→v G i=some b)
    (b : Bool) : b∈partialMajorityVote v ↔ 33≤(eventualVotes v b).card :=
  (partialMajorityVote_at_fuel v stable b).trans (finite_dovetail_vote_exact v stable b)

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_dovetail_vote_exact
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.partialMajorityVote_exact


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

/-- Only actual bit values count toward a vote. Malformed numerical
answers and undefined subqueries are both ignored. -/
def binaryOracleAnswer : Option ℕ→Option Bool
  | some 0 => some false
  | some 1 => some true
  | _ => none

theorem binaryOracleAnswer_eq (r : Option ℕ) (b : Bool) :
    binaryOracleAnswer r=some b ↔ r=some b.toNat := by
  cases r with
  | none => cases b <;> simp [binaryOracleAnswer]
  | some t =>
    cases t with
    | zero => cases b <;> simp [binaryOracleAnswer]
    | succ t =>
      cases t with
      | zero => cases b <;> simp [binaryOracleAnswer]
      | succ t => cases b <;> simp [binaryOracleAnswer]

def arithmeticVoterReplies (p : Baire) (code : Fin 64→Expr)
    (n fuel : ℕ) (s : Fin 64) : Option Bool :=
  binaryOracleAnswer (evalFuel p fuel (code s) n)

theorem arithmeticVoterReplies_extends (p : Baire) (code : Fin 64→Expr) (n : ℕ)
    {F G : ℕ} (h : F≤G) (s : Fin 64) (b : Bool) :
    arithmeticVoterReplies p code n F s=some b→arithmeticVoterReplies p code n G s=some b := by
  intro hb
  apply (binaryOracleAnswer_eq _ _).mpr
  exact evalFuel_extends p h (code s) n b.toNat ((binaryOracleAnswer_eq _ _).mp hb)

noncomputable def partialArithmeticMajority (p : Baire) (code : Fin 64→Expr) (n : ℕ) : Part Bool :=
  partialMajorityVote (arithmeticVoterReplies p code n)

theorem partialArithmeticMajority_exact (p : Baire) (code : Fin 64→Expr) (n : ℕ) (b : Bool) :
    b∈partialArithmeticMajority p code n ↔
      33≤(Finset.univ.filter (fun s : Fin 64=>Evaluates p (code s) n b.toNat)).card := by
  rw [partialArithmeticMajority,partialMajorityVote_exact _
    (fun h=>arithmeticVoterReplies_extends p code n h)]
  have e : eventualVotes (arithmeticVoterReplies p code n) b=
      Finset.univ.filter (fun s : Fin 64=>Evaluates p (code s) n b.toNat) := by
    ext s
    constructor
    · intro hs
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ s,?_⟩
      obtain ⟨F,hF⟩ := (Finset.mem_filter.mp
        (show s∈Finset.univ.filter (fun i=>∃ F,arithmeticVoterReplies p code n F i=some b)
          from hs)).2
      exact ⟨F,(binaryOracleAnswer_eq _ _).mp hF⟩
    · intro hs
      obtain ⟨F,hF⟩ := (Finset.mem_filter.mp
        (show s∈Finset.univ.filter (fun i=>Evaluates p (code i) n b.toNat) from hs)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ s,⟨F,(binaryOracleAnswer_eq _ _).mpr hF⟩⟩
  rw [e]

/-- Clocked ordinary oracle arithmetic, now asking only for those
coordinates of a potentially partial child record which are actually
queried. In particular a child need not pass a totality test. -/
def evalFuelOnPartialOracle (p : ℕ→Option ℕ) : ℕ→Expr→ℕ→Option ℕ
  | 0,_,_ => none
  | F+1,c,i =>
    match c with
    | .zero => some 0
    | .succ => some (i+1)
    | .left => some (Nat.unpair i).1
    | .right => some (Nat.unpair i).2
    | .oracle => p i
    | .pair a b => (evalFuelOnPartialOracle p F a i).bind fun m=>
      (evalFuelOnPartialOracle p F b i).bind fun n=>some (Nat.pair m n)
    | .comp a b => (evalFuelOnPartialOracle p F b i).bind (evalFuelOnPartialOracle p F a)
    | .prim a b =>
      let (x,n) := Nat.unpair i
      match n with
      | 0 => evalFuelOnPartialOracle p F a x
      | n+1 => (evalFuelOnPartialOracle p F (.prim a b) (Nat.pair x n)).bind fun r=>
        evalFuelOnPartialOracle p F b (Nat.pair x (Nat.pair n r))
    | .mu a => boundedSearch (fun n=>evalFuelOnPartialOracle p F a (Nat.pair i n)) (F+1) 0

theorem evalFuelOnPartialOracle_extends {p q : ℕ→Option ℕ}
    (h : ∀ i,SuccessExtends (p i) (q i)) {F G : ℕ} (hFG : F≤G) (c : Expr) (i : ℕ) :
    SuccessExtends (evalFuelOnPartialOracle p F c i) (evalFuelOnPartialOracle q G c i) := by
  induction F generalizing G c i with
  | zero => intro a ha; contradiction
  | succ F ih =>
    cases G with
    | zero => omega
    | succ G =>
      have hL := Nat.le_of_succ_le_succ hFG
      cases c with
      | zero | succ | left | right => exact extends_refl _
      | oracle => exact h i
      | pair a b =>
        exact extends_bind (ih hL a i) (fun _=>extends_bind (ih hL b i) (fun _=>extends_refl _))
      | comp a b => exact extends_bind (ih hL b i) (fun z=>ih hL a z)
      | prim a b =>
        simp only [evalFuelOnPartialOracle]
        rcases Nat.unpair i with ⟨x,n⟩
        cases n with
        | zero => exact ih hL a x
        | succ n => exact extends_bind (ih hL (.prim a b) (Nat.pair x n)) (fun r=>ih hL b _)
      | mu a =>
        exact boundedSearch_extends (fun n=>ih hL a (Nat.pair i n)) hFG 0

theorem evalFuelOnPartialOracle_total (p : Baire) (F : ℕ) (c : Expr) (i : ℕ) :
    evalFuelOnPartialOracle (fun i=>some (p i)) F c i=evalFuel p F c i := by
  induction F generalizing c i with
  | zero => rfl
  | succ F ih =>
    cases c with
    | zero | succ | left | right | oracle => rfl
    | pair a b => simp only [evalFuelOnPartialOracle,evalFuel,ih]
    | comp a b => simp only [evalFuelOnPartialOracle,evalFuel,ih]
    | prim a b =>
      simp only [evalFuelOnPartialOracle,evalFuel]
      rcases Nat.unpair i with ⟨x,n⟩
      cases n <;> simp only [ih]
    | mu a => simp only [evalFuelOnPartialOracle,evalFuel,ih]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.partialArithmeticMajority_exact
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.evalFuelOnPartialOracle_extends
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.evalFuelOnPartialOracle_total


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

def ClockStable {A : Type} (q : ℕ→Option A) : Prop :=
  ∀ ⦃F G⦄,F≤G→SuccessExtends (q F) (q G)

theorem clockStable_const {A : Type} (u : Option A) : ClockStable (fun _=>u) :=
  fun {_F _G} _=>extends_refl u

def ClockCovers {A : Type} (q : ℕ→Option A) (x : Option A) : Prop :=
  ∀ a,x=some a→∃ F,q F=some a

theorem ClockCovers.bind {A B : Type}
    {m : Option A} {k : A→Option B} {R : ℕ→Option A} {S : ℕ→A→Option B}
    (hR : ClockStable R) (hS : ∀ a,ClockStable (fun F=>S F a))
    (hm : ClockCovers R m) (hk : ∀ a,ClockCovers (fun F=>S F a) (k a)) :
    ClockCovers (fun F=>(R F).bind (S F)) (m.bind k) := by
  intro z hz
  cases m with
  | none => contradiction
  | some a =>
    obtain ⟨F,hF⟩:=hm a rfl
    obtain ⟨G,hG⟩:=hk a z hz
    refine ⟨max F G,?_⟩
    change (R (max F G)).bind (S (max F G))=some z
    rw [hR (le_max_left F G) a hF]
    exact hS a (le_max_right F G) z hG

theorem boundedSearch_clockCovers {q : ℕ→ℕ→Option ℕ} {p : ℕ→Option ℕ}
    (hs : ∀ i,ClockStable (fun F=>q F i)) (hc : ∀ i,ClockCovers (fun F=>q F i) (p i))
    (N i : ℕ) :
    ClockCovers (fun F=>boundedSearch (q F) N i) (boundedSearch p N i) := by
  induction N generalizing i with
  | zero => intro z hz; contradiction
  | succ N ih =>
    intro z hz
    cases hp : p i with
    | none => rw [boundedSearch,hp] at hz; contradiction
    | some a =>
      obtain ⟨F,hF⟩:=hc i a hp
      cases a with
      | zero =>
        exact ⟨F,by simpa only [boundedSearch,hF,hp] using hz⟩
      | succ a =>
        rw [boundedSearch,hp] at hz
        obtain ⟨G,hG⟩:=ih (i+1) z hz
        refine ⟨max F G,?_⟩
        change boundedSearch (q (max F G)) (N+1) i=some z
        have hQ : q (max F G) i=some (a+1) := hs i (le_max_left F G) (a+1) hF
        rw [boundedSearch,hQ]
        exact boundedSearch_extends
          (fun j=>hs j (le_max_right F G)) (le_refl N) (i+1) z hG

abbrev ClockedOracle := ℕ→ℕ→Option ℕ

def OracleClockStable (v : ClockedOracle) : Prop := ∀ i,ClockStable (fun F=>v F i)

def OracleClockCovers (v : ClockedOracle) (p : Baire) : Prop :=
  ∀ i,ClockCovers (fun F=>v F i) (some (p i))

theorem partialOracle_fixed_eval_clockStable {v : ClockedOracle} (hv : OracleClockStable v)
    (F : ℕ) (c : Expr) (i : ℕ) :
    ClockStable (fun G=>evalFuelOnPartialOracle (v G) F c i) :=
  fun {_G _H} h=>evalFuelOnPartialOracle_extends (fun j=>hv j h) (le_refl F) c i

/-- Every actual bounded evaluation on a total oracle depends on
finitely many successful demand reads. Replacing the oracle by an
increasing sequence of partial records that eventually gives each
true bit preserves all such successes at some finite clock. -/
theorem partialOracle_fixed_eval_clockCovers {v : ClockedOracle} {p : Baire}
    (hs : OracleClockStable v) (hc : OracleClockCovers v p)
    (F : ℕ) (c : Expr) (i : ℕ) :
    ClockCovers (fun G=>evalFuelOnPartialOracle (v G) F c i) (evalFuel p F c i) := by
  induction F generalizing c i with
  | zero => intro a ha; contradiction
  | succ F ih =>
    have hh := partialOracle_fixed_eval_clockStable hs F
    cases c with
    | zero | succ | left | right => exact fun _ h=>⟨0,h⟩
    | oracle => exact hc i
    | pair a b =>
      exact ClockCovers.bind (hh a i)
        (fun _=>fun {_G _H} h=>extends_bind (hh b i h) (fun _=>extends_refl _)) (ih a i)
        (fun _=>ClockCovers.bind (hh b i) (fun _=>clockStable_const _)
          (ih b i) (fun _ _ h=>⟨0,h⟩))
    | comp a b =>
      exact ClockCovers.bind (hh b i) (hh a) (ih b i) (ih a)
    | prim a b =>
      simp only [evalFuel,evalFuelOnPartialOracle]
      rcases Nat.unpair i with ⟨x,n⟩
      cases n with
      | zero => exact ih a x
      | succ n =>
        exact ClockCovers.bind (hh (.prim a b) (Nat.pair x n))
          (fun r=>hh b (Nat.pair x (Nat.pair n r))) (ih (.prim a b) (Nat.pair x n))
          (fun r=>ih b (Nat.pair x (Nat.pair n r)))
    | mu a =>
      exact boundedSearch_clockCovers (fun j=>hh a (Nat.pair i j))
        (fun j=>ih a (Nat.pair i j)) (F+1) 0

def clockedChildRecord (c : Expr) (s : Fin 64) (v : ClockedOracle) : ClockedOracle :=
  fun F i=>evalFuelOnPartialOracle (v F) F c (Nat.pair s.val i)

theorem clockedChildRecord_stable (c : Expr) (s : Fin 64) {v : ClockedOracle}
    (hv : OracleClockStable v) : OracleClockStable (clockedChildRecord c s v) :=
  fun i {_F _G} h=>evalFuelOnPartialOracle_extends (fun j=>hv j h) h c (Nat.pair s.val i)

theorem clockedChildRecord_covers (c : Expr) (s : Fin 64) {v : ClockedOracle} {p q : Baire}
    (hs : OracleClockStable v) (hc : OracleClockCovers v p)
    (hProgram : ∀ i,Evaluates p c (Nat.pair s.val i) (q i)) :
    OracleClockCovers (clockedChildRecord c s v) q := by
  intro i z hz
  obtain ⟨F,hF⟩:=hProgram i
  obtain ⟨G,hG⟩:=partialOracle_fixed_eval_clockCovers hs hc F c (Nat.pair s.val i) _ hF
  refine ⟨max F G,?_⟩
  rw [←Option.some.inj hz]
  exact evalFuelOnPartialOracle_extends (fun j=>hs j (le_max_right F G)) (le_max_left F G)
    c (Nat.pair s.val i) (q i) hG

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.partialOracle_fixed_eval_clockCovers
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.clockedChildRecord_covers


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

theorem binaryOracleAnswer_extends {r s : Option ℕ} (h : SuccessExtends r s) :
    SuccessExtends (binaryOracleAnswer r) (binaryOracleAnswer s) := by
  intro b hb
  exact (binaryOracleAnswer_eq _ _).mpr (h b.toNat ((binaryOracleAnswer_eq _ _).mp hb))

/-- A single serial finite-fuel algorithm for every requested bit. The
same table expression reads the appropriate child of either record,
and its output is used as a queried partial record at the next level. -/
def twoRecordDecodeFuel (code : Expr) (F : ℕ) :
    ℕ→ClockedOracle→ClockedOracle→Option Bool
  | 0,l,r => (binaryOracleAnswer (l F 0)).bind fun a=>
      (binaryOracleAnswer (r F 0)).bind fun b=>some (Bool.xor a b)
  | n+1,l,r =>
      majorityVote (fun s=>twoRecordDecodeFuel code F n
        (clockedChildRecord code s l) (clockedChildRecord code s r))

theorem twoRecordDecodeFuel_stable (code : Expr) (n : ℕ) {l r : ClockedOracle}
    (hl : OracleClockStable l) (hr : OracleClockStable r) :
    ClockStable (fun F=>twoRecordDecodeFuel code F n l r) := by
  induction n generalizing l r with
  | zero =>
    intro F G h
    exact extends_bind (binaryOracleAnswer_extends (hl 0 h)) (fun a=>
      extends_bind (binaryOracleAnswer_extends (hr 0 h)) (fun _=>extends_refl _))
  | succ n ih =>
    intro F G h b hb
    exact majorityVote_extends (fun s=>ih (clockedChildRecord_stable code s hl)
      (clockedChildRecord_stable code s hr) h) b hb

/-- Calibration of one bit against genuine records. At every internal
node only 33 valid witnesses matter; the other 31 child computations
are not required to define a single digit. -/
noncomputable def CertifiedTwoRecordBit (code : Expr) : ℕ→Baire→Baire→Bool→Prop
  | 0,p,q,b =>
      ∃ a c : Bool,p 0=a.toNat∧q 0=c.toNat∧b=Bool.xor a c
  | n+1,p,q,b =>
      33≤(Finset.univ.filter (fun s : Fin 64=>∃ a d : Baire,
        (∀ i,Evaluates p code (Nat.pair s.val i) (a i)) ∧
        (∀ i,Evaluates q code (Nat.pair s.val i) (d i)) ∧
        CertifiedTwoRecordBit code n a d b)).card

/-- A genuine calibrated finite-depth query is decided at some finite
fuel, irrespective of the contents or divergence of unneeded children.
The two parent records may themselves initially be partly undefined. -/
theorem twoRecordDecodeFuel_of_certificate (code : Expr) (n : ℕ) {l r : ClockedOracle}
    {p q : Baire} {b : Bool} (hl : OracleClockStable l) (hr : OracleClockStable r)
    (hpl : OracleClockCovers l p) (hqr : OracleClockCovers r q)
    (hcert : CertifiedTwoRecordBit code n p q b) :
    ∃ F,twoRecordDecodeFuel code F n l r=some b := by
  induction n generalizing l r p q b with
  | zero =>
    obtain ⟨a,d,ha,hd,hb⟩:=hcert
    obtain ⟨F,hF⟩:=hpl 0 a.toNat (congrArg some ha)
    obtain ⟨G,hG⟩:=hqr 0 d.toNat (congrArg some hd)
    refine ⟨max F G,?_⟩
    rw [twoRecordDecodeFuel,
      (binaryOracleAnswer_eq _ _).mpr (hl 0 (le_max_left F G) _ hF),
      show (some a).bind (fun a=> (binaryOracleAnswer (r (max F G) 0)).bind
        fun d=>some (Bool.xor a d)) =
        (binaryOracleAnswer (r (max F G) 0)).bind (fun d=>some (Bool.xor a d)) from rfl,
      (binaryOracleAnswer_eq _ _).mpr (hr 0 (le_max_right F G) _ hG)]
    exact congrArg some hb.symm
  | succ n ih =>
    let active : Fin 64→Prop := fun s=>∃ a d : Baire,
      (∀ i,Evaluates p code (Nat.pair s.val i) (a i)) ∧
      (∀ i,Evaluates q code (Nat.pair s.val i) (d i)) ∧ CertifiedTwoRecordBit code n a d b
    let marked := Finset.univ.filter active
    have hMarks : 33≤marked.card := hcert
    let V (F : ℕ) (s : Fin 64) := twoRecordDecodeFuel code F n
      (clockedChildRecord code s l) (clockedChildRecord code s r)
    have hInc : marked⊆eventualVotes V b := by
      intro s hs
      obtain ⟨a,d,ha,hd,hb⟩ := (Finset.mem_filter.mp (show s∈Finset.univ.filter active from hs)).2
      have h := ih (clockedChildRecord_stable code s hl) (clockedChildRecord_stable code s hr)
        (clockedChildRecord_covers code s hl hpl ha) (clockedChildRecord_covers code s hr hqr hd) hb
      change s∈Finset.univ.filter (fun i=>∃ F,V F i=some b)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ s,h⟩
    have hV {F G : ℕ} (h : F≤G) (s : Fin 64) :
        SuccessExtends (V F s) (V G s) :=
      twoRecordDecodeFuel_stable code n (clockedChildRecord_stable code s hl)
        (clockedChildRecord_stable code s hr) h
    exact (finite_dovetail_vote_exact V (fun h=>hV h) b).mpr
      (hMarks.trans (Finset.card_le_card hInc))

def wholeRecordClock (p : Baire) : ClockedOracle := fun _ i=>some (p i)

theorem wholeRecordClock_stable (p : Baire) : OracleClockStable (wholeRecordClock p) :=
  fun i=>clockStable_const (some (p i))

theorem wholeRecordClock_covers (p : Baire) : OracleClockCovers (wholeRecordClock p) p :=
  fun _ _ h=>⟨0,h⟩

noncomputable def twoRecordPartialDecode (code : Expr) (p q : Baire) (n : ℕ) : Part Bool :=
  ⟨∃ F b,twoRecordDecodeFuel code F n (wholeRecordClock p) (wholeRecordClock q)=some b,
    fun h=>h.choose_spec.choose⟩

theorem twoRecordPartialDecode_at_fuel (code : Expr) (p q : Baire) (n : ℕ) (b : Bool) :
    b∈twoRecordPartialDecode code p q n ↔
    ∃ F,twoRecordDecodeFuel code F n (wholeRecordClock p) (wholeRecordClock q)=some b := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h.choose,h.choose_spec.choose_spec⟩
  · rintro ⟨G,hG⟩
    have h : ∃ F a,twoRecordDecodeFuel code F n (wholeRecordClock p) (wholeRecordClock q)=some a :=
      ⟨G,b,hG⟩
    refine ⟨h,?_⟩
    have hs := twoRecordDecodeFuel_stable code n (wholeRecordClock_stable p) (wholeRecordClock_stable q)
    have h₁ := hs (le_max_left h.choose G) _ h.choose_spec.choose_spec
    have h₂ := hs (le_max_right h.choose G) _ hG
    exact Option.some.inj (h₁.symm.trans h₂)

theorem twoRecordPartialDecode_correct (code : Expr) (p q : Baire) (n : ℕ) (b : Bool)
    (hcert : CertifiedTwoRecordBit code n p q b) : b∈twoRecordPartialDecode code p q n :=
  (twoRecordPartialDecode_at_fuel code p q n b).mpr
    (twoRecordDecodeFuel_of_certificate code n (wholeRecordClock_stable p) (wholeRecordClock_stable q)
      (wholeRecordClock_covers p) (wholeRecordClock_covers q) hcert)

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.twoRecordDecodeFuel_of_certificate
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.twoRecordPartialDecode_correct

section

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices


private theorem recursiveIn_pointwise_eq {O : Set (ℕ →. ℕ)} {f g : ℕ→.ℕ}
    (h : Nat.RecursiveIn O f) (he : ∀ n, f n=g n) : Nat.RecursiveIn O g :=
  (funext he : f=g) ▸ h

private theorem recursiveIn_id {O : Set (ℕ →. ℕ)} :
    Nat.RecursiveIn O (fun n=>Part.some n) := by
  apply recursiveIn_pointwise_eq (Nat.RecursiveIn.pair (O:=O) Nat.RecursiveIn.left Nat.RecursiveIn.right)
  intro n
  simp [Seq.seq,Functor.map,Nat.pair_unpair]

/-- Compiles an actual numerical clock register of the form
`n ↦ (input,time)`, whose infinite repetitions are never certified
by a totality test. -/
theorem recursiveIn_iterated_step {O : Set (ℕ →. ℕ)} {step : ℕ→ℕ}
    (hstep : Nat.RecursiveIn O (fun n=>Part.some (step n))) :
    Nat.RecursiveIn O (fun n=>Part.some ((step^[n.unpair.2]) n.unpair.1)) := by
  let h : ℕ→.ℕ := fun n=>Part.some (step n.unpair.2.unpair.2)
  have hr : Nat.RecursiveIn O h := by
    exact recursiveIn_pointwise_eq
      (Nat.RecursiveIn.comp hstep (Nat.RecursiveIn.comp Nat.RecursiveIn.right Nat.RecursiveIn.right)) (fun n=>by simp [h,Bind.bind,Part.bind_some])
  have he (a n : ℕ) :
      Nat.rec (motive:=fun _=>Part ℕ) (Part.some a)
        (fun y IH=>IH.bind (fun i=>h (Nat.pair a (Nat.pair y i)))) n =
        Part.some ((step^[n]) a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (Nat.rec (motive:=fun _=>Part ℕ) (Part.some a)
        (fun y IH=>IH.bind (fun i=>h (Nat.pair a (Nat.pair y i)))) n).bind
        (fun i=>h (Nat.pair a (Nat.pair n i))) = _
      rw [ih]
      simp [h,Function.iterate_succ_apply']
  apply recursiveIn_pointwise_eq (Nat.RecursiveIn.prec recursiveIn_id hr)
  intro p
  rcases p.unpair with ⟨a,n⟩
  exact he a n

/-- Least finite success, with an output reader at that very stage.
Status is zero precisely for acceptance; every stage itself is total. -/
def relativeLeastSuccess (status output : ℕ→ℕ) (n : ℕ) : Part ℕ :=
  (Nat.rfind fun t=>Part.some (status (Nat.pair n t)=0)).bind
    (fun t=>Part.some (output (Nat.pair n t)))

theorem relativeLeastSuccess_recursiveIn {O : Set (ℕ →. ℕ)} {status output : ℕ→ℕ}
    (hs : Nat.RecursiveIn O (fun p=>Part.some (status p)))
    (ho : Nat.RecursiveIn O (fun p=>Part.some (output p))) :
    Nat.RecursiveIn O (relativeLeastSuccess status output) := by
  apply recursiveIn_pointwise_eq (Nat.RecursiveIn.comp ho
    (Nat.RecursiveIn.pair recursiveIn_id (Nat.RecursiveIn.rfind hs)))
  intro n
  simp [relativeLeastSuccess,Seq.seq,Functor.map,Bind.bind,Part.bind_map]

theorem relativeLeastSuccess_mem_iff {status output : ℕ→ℕ}
    (hUnique : ∀ n t u,status (Nat.pair n t)=0→status (Nat.pair n u)=0→
      output (Nat.pair n t)=output (Nat.pair n u)) (n a : ℕ) :
    a∈relativeLeastSuccess status output n ↔
      ∃ t,status (Nat.pair n t)=0 ∧ output (Nat.pair n t)=a := by
  constructor
  · intro h
    obtain ⟨t,ht,ha⟩:=Part.mem_bind_iff.mp h
    exact ⟨t,(by simpa using (Nat.rfind_spec ht)), (Part.mem_some_iff.mp ha).symm⟩
  · rintro ⟨t,ht,ha⟩
    have he : ∃ t,status (Nat.pair n t)=0 := ⟨t,ht⟩
    have hs : Nat.find he∈Nat.rfind (fun j=>Part.some (status (Nat.pair n j)=0)) := by
      apply Nat.mem_rfind.mpr
      exact ⟨Part.mem_some_iff.mpr (by simp [Nat.find_spec he]),fun {_} h=>
        Part.mem_some_iff.mpr (by simp [Nat.find_min he h])⟩
    exact Part.mem_bind_iff.mpr ⟨Nat.find he,hs,Part.mem_some_iff.mpr
      (((hUnique n _ _ (Nat.find_spec he) ht).trans ha).symm)⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.recursiveIn_iterated_step
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.relativeLeastSuccess_recursiveIn
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.relativeLeastSuccess_mem_iff

end


open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

def twoRecordNumericStatus (code : Expr) (p q : Baire) (a : ℕ) : ℕ :=
  if (twoRecordDecodeFuel code a.unpair.2 a.unpair.1 (wholeRecordClock p) (wholeRecordClock q)).isSome
  then 0 else 1

def twoRecordNumericOutput (code : Expr) (p q : Baire) (a : ℕ) : ℕ :=
  ((twoRecordDecodeFuel code a.unpair.2 a.unpair.1 (wholeRecordClock p) (wholeRecordClock q)).getD false).toNat

theorem twoRecordNumericSuccess_iff (code : Expr) (p q : Baire) (n t a : ℕ) :
    twoRecordNumericStatus code p q (Nat.pair n t)=0 ∧
      twoRecordNumericOutput code p q (Nat.pair n t)=a ↔
      ∃ b,twoRecordDecodeFuel code t n (wholeRecordClock p) (wholeRecordClock q)=Option.some b ∧ b.toNat=a := by
  simp only [twoRecordNumericStatus,twoRecordNumericOutput,Nat.unpair_pair]
  cases twoRecordDecodeFuel code t n (wholeRecordClock p) (wholeRecordClock q) <;> simp

theorem twoRecordNumericOutput_stable (code : Expr) (p q : Baire) (n t u : ℕ)
    (ht : twoRecordNumericStatus code p q (Nat.pair n t)=0)
    (hu : twoRecordNumericStatus code p q (Nat.pair n u)=0) :
    twoRecordNumericOutput code p q (Nat.pair n t)=twoRecordNumericOutput code p q (Nat.pair n u) := by
  obtain ⟨a,ha,ha'⟩ := (twoRecordNumericSuccess_iff code p q n t _).mp ⟨ht,rfl⟩
  obtain ⟨b,hb,hb'⟩ := (twoRecordNumericSuccess_iff code p q n u _).mp ⟨hu,rfl⟩
  have hab : a=b := Part.mem_unique
    ((twoRecordPartialDecode_at_fuel code p q n a).mpr ⟨t,ha⟩)
    ((twoRecordPartialDecode_at_fuel code p q n b).mpr ⟨u,hb⟩)
  rw [←ha',←hb',hab]

theorem twoRecordDecoder_as_relativeLeastSuccess (code : Expr) (p q : Baire) (n : ℕ) :
    relativeLeastSuccess (twoRecordNumericStatus code p q) (twoRecordNumericOutput code p q) n =
      (twoRecordPartialDecode code p q n).map Bool.toNat := by
  apply Part.ext
  intro a
  rw [relativeLeastSuccess_mem_iff (twoRecordNumericOutput_stable code p q),Part.mem_map_iff]
  simp_rw [twoRecordNumericSuccess_iff,twoRecordPartialDecode_at_fuel]
  exact ⟨fun ⟨t,b,hb,ha⟩=>⟨b,⟨t,hb⟩,ha⟩,fun ⟨b,⟨t,hb⟩,ha⟩=>⟨t,b,hb,ha⟩⟩

/-- Exact numerical endpoint for the already checked partial
two-record decoder. The separate finite-step realizers are explicit
parameters; no totality of the decoded stream is required. -/
theorem twoRecordDecoder_recursiveIn_of_finite_clock {O : Set (ℕ→.ℕ)}
    (code : Expr) (p q : Baire)
    (hStatus : Nat.RecursiveIn O (fun a=>Part.some (twoRecordNumericStatus code p q a)))
    (hOutput : Nat.RecursiveIn O (fun a=>Part.some (twoRecordNumericOutput code p q a))) :
    Nat.RecursiveIn O (fun n=>(twoRecordPartialDecode code p q n).map Bool.toNat) :=
  recursiveIn_pointwise_eq (relativeLeastSuccess_recursiveIn hStatus hOutput)
    (twoRecordDecoder_as_relativeLeastSuccess code p q)

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.twoRecordDecoder_recursiveIn_of_finite_clock

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

abbrev PhysicalDecoderPath := List (Fin 64)

/-- The path stores the most recent child first. Each query to a
derived record uses the same genuine clock and finite read table. -/
def pointReadAlong (code : Expr) (p : Baire) (F : ℕ) :
    PhysicalDecoderPath→ℕ→Option ℕ
  | [],i => some (p i)
  | s::path,i => evalFuelOnPartialOracle (pointReadAlong code p F path) F code (Nat.pair s.val i)

def clockReadAlong (code : Expr) (p : Baire) (path : PhysicalDecoderPath) : ClockedOracle :=
  fun F i=>pointReadAlong code p F path i

@[simp] theorem clockReadAlong_nil (code : Expr) (p : Baire) :
    clockReadAlong code p []=wholeRecordClock p := rfl

@[simp] theorem clockReadAlong_cons (code : Expr) (p : Baire)
    (s : Fin 64) (path : PhysicalDecoderPath) :
    clockReadAlong code p (s::path)=clockedChildRecord code s (clockReadAlong code p path) := rfl

theorem clockReadAlong_stable (code : Expr) (p : Baire) (path : PhysicalDecoderPath) :
    OracleClockStable (clockReadAlong code p path) := by
  induction path with
  | nil => exact wholeRecordClock_stable p
  | cons s path ih => exact clockedChildRecord_stable code s ih

/-- Defunctionalized query state on numerical lineage and depth; it
is literally the original clocked two-record decoder. -/
def twoRecordDecodeAlong (code : Expr) (p q : Baire) (F n : ℕ) (path : PhysicalDecoderPath) :
    Option Bool := twoRecordDecodeFuel code F n (clockReadAlong code p path) (clockReadAlong code q path)

@[simp] theorem twoRecordDecodeAlong_nil (code : Expr) (p q : Baire) (F n : ℕ) :
    twoRecordDecodeAlong code p q F n []=twoRecordDecodeFuel code F n (wholeRecordClock p) (wholeRecordClock q) := rfl

@[simp] theorem twoRecordDecodeAlong_zero (code : Expr) (p q : Baire) (F : ℕ) (path : PhysicalDecoderPath) :
    twoRecordDecodeAlong code p q F 0 path=
      (binaryOracleAnswer (pointReadAlong code p F path 0)).bind fun a=>
        (binaryOracleAnswer (pointReadAlong code q F path 0)).bind fun b=>some (Bool.xor a b) := rfl

@[simp] theorem twoRecordDecodeAlong_succ (code : Expr) (p q : Baire) (F n : ℕ)
    (path : PhysicalDecoderPath) :
    twoRecordDecodeAlong code p q F (n+1) path=
      majorityVote (fun s=>twoRecordDecodeAlong code p q F n (s::path)) := rfl

/-- The verifier only has to certify 33 successful child conclusions.
It must neither certify divergence nor evaluate the other 31. -/
theorem twoRecordDecodeAlong_vote_witness (code : Expr) (p q : Baire)
    (F n : ℕ) (path : PhysicalDecoderPath) (b : Bool) :
    twoRecordDecodeAlong code p q F (n+1) path=some b ↔
      33≤(Finset.univ.filter (fun s : Fin 64=>twoRecordDecodeAlong code p q F n (s::path)=some b)).card :=
  majorityVote_exact _ _

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.twoRecordDecodeAlong_succ
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.twoRecordDecodeAlong_vote_witness

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

/-- Finite demanded reads approximate even an already partial
intermediate record: no fictitious value fills its unreturned slots. -/
theorem partialOracle_clockCovers_partial {v : ClockedOracle} {p : ℕ→Option ℕ}
    (hs : OracleClockStable v) (hc : ∀ i,ClockCovers (fun F=>v F i) (p i))
    (F : ℕ) (c : Expr) (i : ℕ) :
    ClockCovers (fun G=>evalFuelOnPartialOracle (v G) F c i) (evalFuelOnPartialOracle p F c i) := by
  induction F generalizing c i with
  | zero => intro a ha; contradiction
  | succ F ih =>
    have hh := partialOracle_fixed_eval_clockStable hs F
    cases c with
    | zero | succ | left | right => exact fun _ h=>⟨0,h⟩
    | oracle => exact hc i
    | pair a b =>
      exact ClockCovers.bind (hh a i)
        (fun _=>fun {_G _H} h=>extends_bind (hh b i h) (fun _=>extends_refl _)) (ih a i)
        (fun _=>ClockCovers.bind (hh b i) (fun _=>clockStable_const _)
          (ih b i) (fun _ _ h=>⟨0,h⟩))
    | comp a b =>
      exact ClockCovers.bind (hh b i) (hh a) (ih b i) (ih a)
    | prim a b =>
      simp only [evalFuelOnPartialOracle]
      rcases Nat.unpair i with ⟨x,n⟩
      cases n with
      | zero => exact ih a x
      | succ n =>
        exact ClockCovers.bind (hh (.prim a b) (Nat.pair x n))
          (fun r=>hh b (Nat.pair x (Nat.pair n r))) (ih (.prim a b) (Nat.pair x n))
          (fun r=>ih b (Nat.pair x (Nat.pair n r)))
    | mu a =>
      exact boundedSearch_clockCovers (fun j=>hh a (Nat.pair i j))
        (fun j=>ih a (Nat.pair i j)) (F+1) 0

/-- Independent physical root window K, separated from execution
clock F. The finite evaluator has no access to roots beyond K. -/
def finiteReadAlong (code : Expr) (p : Baire) (F K : ℕ) :
    PhysicalDecoderPath→ℕ→Option ℕ
  | [],i => if i<K then some (p i) else none
  | s::path,i => evalFuelOnPartialOracle (finiteReadAlong code p F K path) F code (Nat.pair s.val i)

theorem finiteReadAlong_stable (code : Expr) (p : Baire) (F : ℕ) (path : PhysicalDecoderPath) :
    OracleClockStable (fun K=>finiteReadAlong code p F K path) := by
  induction path with
  | nil =>
    intro i J K hJK a ha
    change (if i<J then some (p i) else none)=some a at ha
    by_cases hi : i<J
    · simpa [finiteReadAlong,hi.trans_le hJK,hi] using ha
    · simp [hi] at ha
  | cons s path ih => exact fun i=>partialOracle_fixed_eval_clockStable ih F code _

theorem finiteReadAlong_extends (code : Expr) (p : Baire) (F K : ℕ) (path : PhysicalDecoderPath) (i : ℕ) :
    SuccessExtends (finiteReadAlong code p F K path i) (pointReadAlong code p F path i) := by
  induction path generalizing i with
  | nil =>
    intro a ha
    by_cases hi : i<K
    · simpa [finiteReadAlong,pointReadAlong,hi] using ha
    · simp [finiteReadAlong,hi] at ha
  | cons s path ih =>
    exact evalFuelOnPartialOracle_extends ih (le_refl F) code (Nat.pair s.val i)

theorem finiteReadAlong_covers (code : Expr) (p : Baire) (F : ℕ) (path : PhysicalDecoderPath) (i : ℕ) :
    ClockCovers (fun K=>finiteReadAlong code p F K path i) (pointReadAlong code p F path i) := by
  induction path generalizing i with
  | nil =>
    intro a ha
    refine ⟨i+1,?_⟩
    simpa [finiteReadAlong,pointReadAlong,Nat.lt_succ_self] using ha
  | cons s path ih =>
    exact partialOracle_clockCovers_partial (finiteReadAlong_stable code p F path) ih F code _

def finiteTwoRecordDecodeAlong (code : Expr) (p q : Baire) (F K : ℕ) :
    ℕ→PhysicalDecoderPath→Option Bool
  | 0,path =>
    (binaryOracleAnswer (finiteReadAlong code p F K path 0)).bind fun a=>
      (binaryOracleAnswer (finiteReadAlong code q F K path 0)).bind fun b=>some (Bool.xor a b)
  | n+1,path =>
    majorityVote (fun s=>finiteTwoRecordDecodeAlong code p q F K n (s::path))

theorem finiteTwoRecordDecodeAlong_stable (code : Expr) (p q : Baire) (F n : ℕ)
    (path : PhysicalDecoderPath) :
    ClockStable (fun K=>finiteTwoRecordDecodeAlong code p q F K n path) := by
  induction n generalizing path with
  | zero =>
    intro J K hJK
    exact extends_bind (binaryOracleAnswer_extends (finiteReadAlong_stable code p F path 0 hJK))
      (fun a=>extends_bind (binaryOracleAnswer_extends (finiteReadAlong_stable code q F path 0 hJK))
        (fun _=>extends_refl _))
  | succ n ih =>
    intro J K hJK
    exact majorityVote_extends (fun s=>ih (s::path) hJK)

theorem finiteTwoRecordDecodeAlong_extends (code : Expr) (p q : Baire) (F K n : ℕ)
    (path : PhysicalDecoderPath) :
    SuccessExtends (finiteTwoRecordDecodeAlong code p q F K n path) (twoRecordDecodeAlong code p q F n path) := by
  induction n generalizing path with
  | zero =>
    exact extends_bind (binaryOracleAnswer_extends (finiteReadAlong_extends code p F K path 0))
      (fun a=>extends_bind (binaryOracleAnswer_extends (finiteReadAlong_extends code q F K path 0))
        (fun _=>extends_refl _))
  | succ n ih =>
    exact majorityVote_extends (fun s=>ih (s::path))

theorem finiteTwoRecordDecodeAlong_covers (code : Expr) (p q : Baire) (F n : ℕ)
    (path : PhysicalDecoderPath) :
    ClockCovers (fun K=>finiteTwoRecordDecodeAlong code p q F K n path) (twoRecordDecodeAlong code p q F n path) := by
  induction n generalizing path with
  | zero =>
    intro b hb
    simp only [twoRecordDecodeAlong_zero] at hb
    cases hp : binaryOracleAnswer (pointReadAlong code p F path 0) with
    | none => rw [hp] at hb; contradiction
    | some a =>
      cases hq : binaryOracleAnswer (pointReadAlong code q F path 0) with
      | none => rw [hp,hq] at hb; contradiction
      | some c =>
        obtain ⟨J,hJ⟩ := finiteReadAlong_covers code p F path 0 a.toNat
          ((binaryOracleAnswer_eq _ _).mp hp)
        obtain ⟨K,hK⟩ := finiteReadAlong_covers code q F path 0 c.toNat
          ((binaryOracleAnswer_eq _ _).mp hq)
        have h1 := finiteReadAlong_stable code p F path 0 (le_max_left J K) _ hJ
        have h2 := finiteReadAlong_stable code q F path 0 (le_max_right J K) _ hK
        refine ⟨max J K,?_⟩
        simp only [finiteTwoRecordDecodeAlong,
          (binaryOracleAnswer_eq _ _).mpr h1,(binaryOracleAnswer_eq _ _).mpr h2]
        simpa only [hp,hq] using hb
  | succ n ih =>
    intro b hb
    have hB := (twoRecordDecodeAlong_vote_witness code p q F n path b).mp hb
    let v (K : ℕ) (s : Fin 64) := finiteTwoRecordDecodeAlong code p q F K n (s::path)
    have hIn : (Finset.univ.filter (fun s : Fin 64=>twoRecordDecodeAlong code p q F n (s::path)=some b))
        ⊆ eventualVotes v b := by
      intro s hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ih (s::path) b (Finset.mem_filter.mp hs).2⟩
    exact (finite_dovetail_vote_exact v (fun h s=>finiteTwoRecordDecodeAlong_stable code p q F n _ h) b).mpr
      (hB.trans (Finset.card_le_card hIn))

theorem twoRecordPartialDecode_finite_root_window (code : Expr) (p q : Baire) (n : ℕ) (b : Bool) :
    b∈twoRecordPartialDecode code p q n ↔
      ∃ F K,finiteTwoRecordDecodeAlong code p q F K n []=some b := by
  rw [twoRecordPartialDecode_at_fuel]
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨K,hK⟩ := finiteTwoRecordDecodeAlong_covers code p q F n [] b hF
    exact ⟨F,K,hK⟩
  · rintro ⟨F,K,hK⟩
    exact ⟨F,finiteTwoRecordDecodeAlong_extends code p q F K n [] b hK⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.twoRecordPartialDecode_finite_root_window

section

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

/-- One numerical register carries all genuinely queried data of both
root prefixes, in oldest-to-newest nested-pair order. -/
def pairedRootPrefixPack (p q : ℕ→ℕ) : ℕ→ℕ
  | 0 => 0
  | n+1 => Nat.pair (pairedRootPrefixPack p q n) (Nat.pair (p n) (q n))

def rootPairOracleBank (p q : ℕ→ℕ) : Set (ℕ→.ℕ) :=
  {fun i=>Part.some (p i), fun i=>Part.some (q i)}

theorem pairedRootPrefixPack_recursiveIn (p q : ℕ→ℕ) :
    Nat.RecursiveIn (rootPairOracleBank p q) (fun n=>Part.some (pairedRootPrefixPack p q n)) := by
  let O := rootPairOracleBank p q
  have hp : Nat.RecursiveIn O (fun n=>Part.some (p n)) :=
    .oracle _ (show (fun n=>Part.some (p n))∈O from Or.inl rfl)
  have hq : Nat.RecursiveIn O (fun n=>Part.some (q n)) :=
    .oracle _ (show (fun n=>Part.some (q n))∈O from Or.inr rfl)
  let body : ℕ→.ℕ := fun a=>
    Part.some (Nat.pair a.unpair.2.unpair.2 (Nat.pair (p a.unpair.2.unpair.1) (q a.unpair.2.unpair.1)))
  have hBody : Nat.RecursiveIn O body := by
    apply recursiveIn_pointwise_eq (Nat.RecursiveIn.pair
      (Nat.RecursiveIn.comp Nat.RecursiveIn.right Nat.RecursiveIn.right)
      (Nat.RecursiveIn.comp (Nat.RecursiveIn.pair hp hq)
        (Nat.RecursiveIn.comp Nat.RecursiveIn.left Nat.RecursiveIn.right)))
    intro n
    simp [body,Seq.seq,Functor.map,Bind.bind]
  have hZ : Nat.RecursiveIn O (fun _=>Part.some 0) := Nat.RecursiveIn.zero
  let g : ℕ→.ℕ := fun n=>Part.some (Nat.pair 0 n)
  have hG : Nat.RecursiveIn O g := by
    apply recursiveIn_pointwise_eq (Nat.RecursiveIn.pair hZ recursiveIn_id)
    intro n
    simp [g,Seq.seq,Functor.map]
  apply recursiveIn_pointwise_eq
    (Nat.RecursiveIn.comp (Nat.RecursiveIn.prec hZ hBody) hG)
  intro n
  have hh (a n : ℕ) :
      Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
          (fun y IH=>IH.bind (fun i=>body (Nat.pair a (Nat.pair y i)))) n =
        Part.some (pairedRootPrefixPack p q n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
        (fun y IH=>IH.bind (fun i=>body (Nat.pair a (Nat.pair y i)))) n).bind
          (fun i=>body (Nat.pair a (Nat.pair n i))) = _
      rw [ih]
      simp [body,pairedRootPrefixPack]
  simpa [g,Bind.bind] using hh 0 n

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.pairedRootPrefixPack_recursiveIn

end

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

def pairedRootPackRead (K data i : ℕ) : ℕ :=
  Nat.unpair (((fun n : ℕ=>n.unpair.1)^[K-(i+1)]) data) |>.2

theorem pairedRootPackRead_exact (p q : Baire) (K i : ℕ) (hi : i<K) :
    pairedRootPackRead K (pairedRootPrefixPack p q K) i=Nat.pair (p i) (q i) := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases h : i=K
    · subst i
      simp [pairedRootPackRead,pairedRootPrefixPack]
    · have h' : i<K := by omega
      have he : K+1-(i+1)=K-(i+1)+1 := by omega
      simpa only [pairedRootPackRead,he,Function.iterate_succ_apply,pairedRootPrefixPack,
        Nat.unpair_pair] using ih h'

theorem finiteReadAlong_root_prefix (code : Expr) (p q : Baire) (F K : ℕ)
    (h : ∀ i<K,p i=q i) (path : PhysicalDecoderPath) (i : ℕ) :
    finiteReadAlong code p F K path i=finiteReadAlong code q F K path i := by
  induction path generalizing i with
  | nil =>
    by_cases hi : i<K
    · simp [finiteReadAlong,hi,h i hi]
    · simp [finiteReadAlong,hi]
  | cons s path ih =>
    have he : finiteReadAlong code p F K path=finiteReadAlong code q F K path := funext ih
    rw [finiteReadAlong,finiteReadAlong,he]

theorem finiteTwoRecordDecodeAlong_root_prefix (code : Expr) (p q p' q' : Baire) (F K n : ℕ)
    (hp : ∀ i<K,p i=p' i) (hq : ∀ i<K,q i=q' i) (path : PhysicalDecoderPath) :
    finiteTwoRecordDecodeAlong code p q F K n path=finiteTwoRecordDecodeAlong code p' q' F K n path := by
  induction n generalizing path with
  | zero =>
    rw [finiteTwoRecordDecodeAlong,finiteTwoRecordDecodeAlong,
      finiteReadAlong_root_prefix code p p' F K hp,finiteReadAlong_root_prefix code q q' F K hq]
  | succ n ih =>
    have he : (fun s : Fin 64=>finiteTwoRecordDecodeAlong code p q F K n (s::path))=
        (fun s : Fin 64=>finiteTwoRecordDecodeAlong code p' q' F K n (s::path)) := funext (fun s=>ih _)
    rw [finiteTwoRecordDecodeAlong,finiteTwoRecordDecodeAlong,he]

/-- Entire remaining finite decoding operation is now oracle-free.
The input consists only of the two prefetched finite root records,
the clock, the requested depth, and one fixed program. -/
def packedSnapshotDecode (code : Expr) (F K n data : ℕ) : Option Bool :=
  finiteTwoRecordDecodeAlong code (fun i=>(pairedRootPackRead K data i).unpair.1)
    (fun i=>(pairedRootPackRead K data i).unpair.2) F K n []

theorem packedSnapshotDecode_exact (code : Expr) (p q : Baire) (F K n : ℕ) :
    packedSnapshotDecode code F K n (pairedRootPrefixPack p q K)=
      finiteTwoRecordDecodeAlong code p q F K n [] := by
  unfold packedSnapshotDecode
  apply finiteTwoRecordDecodeAlong_root_prefix
  · intro i hi
    rw [pairedRootPackRead_exact p q K i hi,Nat.unpair_pair]
  · intro i hi
    rw [pairedRootPackRead_exact p q K i hi,Nat.unpair_pair]

theorem twoRecordPartialDecode_packed_snapshot (code : Expr) (p q : Baire) (n : ℕ) (b : Bool) :
    b∈twoRecordPartialDecode code p q n ↔
      ∃ F K,packedSnapshotDecode code F K n (pairedRootPrefixPack p q K)=some b := by
  simp_rw [packedSnapshotDecode_exact]
  exact twoRecordPartialDecode_finite_root_window code p q n b

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.twoRecordPartialDecode_packed_snapshot

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

def pureSnapshotResult (code : Expr) (input : ℕ) : Option Bool :=
  let (stage,data) := input.unpair
  let (n,clocks) := stage.unpair
  let (F,K) := clocks.unpair
  packedSnapshotDecode code F K n data

def pureSnapshotStatus (code : Expr) (input : ℕ) : ℕ :=
  if (pureSnapshotResult code input).isSome then 0 else 1
def pureSnapshotOutput (code : Expr) (input : ℕ) : ℕ :=
  ((pureSnapshotResult code input).getD false).toNat

def executeSnapshotInput (p q : Baire) (stage : ℕ) : ℕ :=
  Nat.pair stage (pairedRootPrefixPack p q stage.unpair.2.unpair.2)

theorem executeSnapshotInput_recursiveIn (p q : Baire) :
    Nat.RecursiveIn (rootPairOracleBank p q) (fun n=>Part.some (executeSnapshotInput p q n)) := by
  apply recursiveIn_pointwise_eq (Nat.RecursiveIn.pair recursiveIn_id
    (Nat.RecursiveIn.comp (pairedRootPrefixPack_recursiveIn p q)
      (Nat.RecursiveIn.comp Nat.RecursiveIn.right Nat.RecursiveIn.right)))
  intro n
  simp [executeSnapshotInput,Seq.seq,Functor.map,Bind.bind]

private theorem recursiveIn_noOracle_mono {f : ℕ→.ℕ} (h : Nat.RecursiveIn ∅ f)
    (O : Set (ℕ→.ℕ)) : Nat.RecursiveIn O f := by
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle g h => exact False.elim h
  | pair _ _ ihf ihg => exact .pair ihf ihg
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | prec _ _ ihf ihg => exact .prec ihf ihg
  | rfind _ ih => exact .rfind ih

theorem pureSnapshotResult_actual_iff (code : Expr) (p q : Baire) (n : ℕ) (b : Bool) :
    b∈twoRecordPartialDecode code p q n ↔
      ∃ t,pureSnapshotResult code (executeSnapshotInput p q (Nat.pair n t))=some b := by
  rw [twoRecordPartialDecode_packed_snapshot]
  constructor
  · rintro ⟨F,K,h⟩
    exact ⟨Nat.pair F K,by simpa [pureSnapshotResult,executeSnapshotInput] using h⟩
  · intro h
    obtain ⟨t,ht⟩:=h
    cases hT : t.unpair with
    | mk F K =>
      refine ⟨F,K,?_⟩
      simpa [pureSnapshotResult,executeSnapshotInput,hT] using ht

theorem pureSnapshot_register_success (code : Expr) (p q : Baire) (n t a : ℕ) :
    pureSnapshotStatus code (executeSnapshotInput p q (Nat.pair n t))=0 ∧
      pureSnapshotOutput code (executeSnapshotInput p q (Nat.pair n t))=a ↔
      ∃ b,pureSnapshotResult code (executeSnapshotInput p q (Nat.pair n t))=some b ∧ b.toNat=a := by
  simp only [pureSnapshotStatus,pureSnapshotOutput]
  cases pureSnapshotResult code (executeSnapshotInput p q (Nat.pair n t)) <;> simp

/-- All genuine oracle logic is discharged. The only hypothesis left
for the literal Turing program is ordinary, no-oracle execution of
the finite packed snapshot's status and numerical output. -/
theorem twoRecordDecoder_recursiveIn_of_ordinary_snapshot (code : Expr) (p q : Baire)
    (hStatus : Nat.RecursiveIn ∅ (fun r=>Part.some (pureSnapshotStatus code r)))
    (hOutput : Nat.RecursiveIn ∅ (fun r=>Part.some (pureSnapshotOutput code r))) :
    Nat.RecursiveIn (rootPairOracleBank p q) (fun n=>(twoRecordPartialDecode code p q n).map Bool.toNat) := by
  let status n := pureSnapshotStatus code (executeSnapshotInput p q n)
  let output n := pureSnapshotOutput code (executeSnapshotInput p q n)
  have hs : Nat.RecursiveIn (rootPairOracleBank p q) (fun r=>Part.some (status r)) :=
    recursiveIn_pointwise_eq
      (Nat.RecursiveIn.comp (recursiveIn_noOracle_mono hStatus _) (executeSnapshotInput_recursiveIn p q))
      (fun n=>by simp [status,Bind.bind])
  have ho : Nat.RecursiveIn (rootPairOracleBank p q) (fun r=>Part.some (output r)) :=
    recursiveIn_pointwise_eq
      (Nat.RecursiveIn.comp (recursiveIn_noOracle_mono hOutput _) (executeSnapshotInput_recursiveIn p q))
      (fun n=>by simp [output,Bind.bind])
  apply recursiveIn_pointwise_eq (relativeLeastSuccess_recursiveIn hs ho)
  intro n
  apply Part.ext
  intro a
  have hUnique (n t u : ℕ) (ht : status (Nat.pair n t)=0) (hu : status (Nat.pair n u)=0) :
      output (Nat.pair n t)=output (Nat.pair n u) := by
    obtain ⟨b,hb,hbo⟩ := (pureSnapshot_register_success code p q n t _).mp ⟨ht,rfl⟩
    obtain ⟨d,hd,hdo⟩ := (pureSnapshot_register_success code p q n u _).mp ⟨hu,rfl⟩
    have e : b=d := Part.mem_unique ((pureSnapshotResult_actual_iff code p q n b).mpr ⟨t,hb⟩)
      ((pureSnapshotResult_actual_iff code p q n d).mpr ⟨u,hd⟩)
    change pureSnapshotOutput code (executeSnapshotInput p q (Nat.pair n t))=
      pureSnapshotOutput code (executeSnapshotInput p q (Nat.pair n u))
    rw [←hbo,←hdo,e]
  rw [relativeLeastSuccess_mem_iff hUnique,Part.mem_map_iff]
  simp only [status,output,pureSnapshot_register_success,pureSnapshotResult_actual_iff]
  exact ⟨fun ⟨t,b,hb,ha⟩=>⟨b,⟨t,hb⟩,ha⟩,fun ⟨b,⟨t,hb⟩,ha⟩=>⟨t,b,hb,ha⟩⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.twoRecordDecoder_recursiveIn_of_ordinary_snapshot

section

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

abbrev ActualTotalRecursiveIn (O : Set (ℕ→.ℕ)) (f : ℕ→ℕ) : Prop :=
  Nat.RecursiveIn O (fun n=>Part.some (f n))

namespace ActualTotalRecursiveIn

variable {O : Set (ℕ→.ℕ)}

theorem id : ActualTotalRecursiveIn O (fun n=>n) := recursiveIn_id
theorem left : ActualTotalRecursiveIn O (fun a=>a.unpair.1) := Nat.RecursiveIn.left
theorem right : ActualTotalRecursiveIn O (fun a=>a.unpair.2) := Nat.RecursiveIn.right
theorem zero : ActualTotalRecursiveIn O (fun _=>0) := Nat.RecursiveIn.zero
theorem succ : ActualTotalRecursiveIn O Nat.succ := Nat.RecursiveIn.succ

theorem comp {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (f ∘ g) :=
  recursiveIn_pointwise_eq (Nat.RecursiveIn.comp hf hg) (fun x=>by simp [Bind.bind])

theorem pair {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>Nat.pair (f n) (g n)) :=
  recursiveIn_pointwise_eq (Nat.RecursiveIn.pair hf hg) (fun x=>by simp [Seq.seq,Functor.map])

theorem const (a : ℕ) : ActualTotalRecursiveIn O (fun _=>a) := by
  induction a with
  | zero => exact zero
  | succ a ih =>
    change ActualTotalRecursiveIn O (Nat.succ ∘ (fun _ : ℕ=>a))
    exact comp succ ih

theorem pred : ActualTotalRecursiveIn O Nat.pred := by
  have hJ : ActualTotalRecursiveIn O (fun n=>Nat.pair 0 n) := pair zero id
  have hStep : ActualTotalRecursiveIn O (fun n=>n.unpair.2.unpair.1) := comp left right
  apply recursiveIn_pointwise_eq (Nat.RecursiveIn.comp (Nat.RecursiveIn.prec zero hStep) hJ)
  intro n
  have he (a n : ℕ) :
      Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
        (fun y IH=>IH.bind (fun i=>Part.some (Nat.pair a (Nat.pair y i)).unpair.2.unpair.1)) n =
      Part.some n.pred := by
    cases n with
    | zero => rfl
    | succ n =>
      change (Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
        (fun y IH=>IH.bind (fun i=>Part.some (Nat.pair a (Nat.pair y i)).unpair.2.unpair.1)) n).bind
        (fun i=>Part.some (Nat.pair a (Nat.pair n i)).unpair.2.unpair.1) = _
      have hd (n : ℕ) : (Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
          (fun y IH=>IH.bind (fun i=>Part.some (Nat.pair a (Nat.pair y i)).unpair.2.unpair.1)) n).Dom := by
        induction n with
        | zero => trivial
        | succ n ih => exact ⟨ih,trivial⟩
      have h : (Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
        (fun y IH=>IH.bind (fun i=>Part.some (Nat.pair a (Nat.pair y i)).unpair.2.unpair.1)) n).bind
          (fun _=>Part.some n) = Part.some n := by
        apply Part.eq_some_iff.mpr
        obtain ⟨i,hi⟩ := Part.dom_iff_mem.mp (hd n)
        exact Part.mem_bind_iff.mpr ⟨i,hi,Part.mem_some _⟩
      simpa only [Nat.unpair_pair,Nat.pred_succ] using h
  simpa [Bind.bind] using he 0 n

theorem sub : ActualTotalRecursiveIn O (fun a=>a.unpair.1-a.unpair.2) := by
  apply recursiveIn_pointwise_eq (recursiveIn_iterated_step pred)
  intro a
  have he (first second : ℕ) : (Nat.pred^[second]) first=first-second := by
    induction second with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      change (first-n)-1=first-(n+1)
      omega
  exact congrArg Part.some (he a.unpair.1 a.unpair.2)

/-- Numeric lookup in the prefetched stack, entirely oracle-free.
Input is (window K, data, position i), nested with the outer K first. -/
theorem packedRootRegisterLookup {lookup : ℕ→ℕ→ℕ→ℕ}
    (hLookup : ∀ K data i,lookup K data i=
      (((fun n : ℕ=>n.unpair.1)^[K-(i+1)]) data).unpair.2) :
    ActualTotalRecursiveIn O (fun a=>lookup a.unpair.1 a.unpair.2.unpair.1 a.unpair.2.unpair.2) := by
  let r (a : ℕ) := (((fun n : ℕ=>n.unpair.1)^[a.unpair.1-(a.unpair.2.unpair.2+1)])
    a.unpair.2.unpair.1).unpair.2
  have hSub : ActualTotalRecursiveIn O (fun a=>a.unpair.1-(a.unpair.2.unpair.2+1)) := by
    apply recursiveIn_pointwise_eq (comp (O:=O) sub (pair left (comp succ (comp right right))))
    intro n
    simp [Function.comp_def]
  have hPrefix : ActualTotalRecursiveIn O r := by
    apply recursiveIn_pointwise_eq
      (comp right (comp (recursiveIn_iterated_step left) (pair (comp left right) hSub)))
    intro n
    simp [r,Function.comp_def]
  exact recursiveIn_pointwise_eq hPrefix (fun n=>congrArg Part.some (hLookup _ _ _).symm)

end ActualTotalRecursiveIn
end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn.packedRootRegisterLookup

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn

variable {O : Set (ℕ→.ℕ)}

/-- Total arithmetic branch, choosing the first of two numeric
registers iff the independent test register is zero. -/
theorem chooseZero : ActualTotalRecursiveIn O
    (fun n=>if n.unpair.2=0 then n.unpair.1.unpair.1 else n.unpair.1.unpair.2) := by
  have hStep : ActualTotalRecursiveIn O (fun n=>n.unpair.1.unpair.2) := comp right left
  have hPrec := Nat.RecursiveIn.prec (show ActualTotalRecursiveIn O _ from left) hStep
  have he (a n : ℕ) :
      Nat.rec (motive:=fun _=>Part ℕ) (Part.some a.unpair.1)
          (fun _ IH=>IH.bind (fun _=>Part.some a.unpair.2)) n =
        Part.some (if n=0 then a.unpair.1 else a.unpair.2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      change (Nat.rec (motive:=fun _=>Part ℕ) (Part.some a.unpair.1)
          (fun _ IH=>IH.bind (fun _=>Part.some a.unpair.2)) n).bind
          (fun _=>Part.some a.unpair.2) = _
      simp [ih]
  apply recursiveIn_pointwise_eq hPrec
  intro z
  cases hz : z.unpair with
  | mk a n =>
    simp only [hz]
    simpa only [Bind.bind,Nat.unpair_pair] using he a n

theorem branchZero {test f g : ℕ→ℕ} (ht : ActualTotalRecursiveIn O test)
    (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>if test n=0 then f n else g n) := by
  apply recursiveIn_pointwise_eq (comp chooseZero (pair (pair hf hg) ht))
  intro n
  simp

theorem lessThan {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>if f n<g n then 1 else 0) := by
  have hsub : ActualTotalRecursiveIn O (fun n=>g n-f n) := by
    apply recursiveIn_pointwise_eq (comp sub (pair hg hf))
    intro n
    simp
  apply recursiveIn_pointwise_eq (branchZero hsub zero (const 1))
  intro n
  by_cases h : f n<g n
  · have hne : g n-f n≠0 := by omega
    simp [h,hne]
  · have he : g n-f n=0 := by omega
    simp [h,he]

end InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn.branchZero
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn.lessThan

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

/-- Exact terminal data after a finite number of ordinary register
steps. The second coordinate is the clock, not an alleged proof of
termination. -/
def finiteRegisterClock (initial step : ℕ→ℕ) (a : ℕ) : ℕ :=
  (step^[a.unpair.2]) (initial a.unpair.1)

def finiteRegisterResult (initial step status output : ℕ→ℕ) (n : ℕ) : Part ℕ :=
  relativeLeastSuccess (status ∘ finiteRegisterClock initial step)
    (output ∘ finiteRegisterClock initial step) n

theorem finiteRegisterResult_recursiveIn {O : Set (ℕ→.ℕ)}
    {initial step status output : ℕ→ℕ}
    (hi : ActualTotalRecursiveIn O initial) (hs : ActualTotalRecursiveIn O step)
    (ht : ActualTotalRecursiveIn O status) (ho : ActualTotalRecursiveIn O output) :
    Nat.RecursiveIn O (finiteRegisterResult initial step status output) := by
  have hClock : ActualTotalRecursiveIn O (finiteRegisterClock initial step) := by
    apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp
      (recursiveIn_iterated_step hs) (ActualTotalRecursiveIn.pair
        (ActualTotalRecursiveIn.comp hi ActualTotalRecursiveIn.left) ActualTotalRecursiveIn.right))
    intro a
    simp [finiteRegisterClock]
  exact relativeLeastSuccess_recursiveIn (ActualTotalRecursiveIn.comp ht hClock)
    (ActualTotalRecursiveIn.comp ho hClock)

theorem finiteRegisterResult_exact {initial step status output : ℕ→ℕ}
    (hFreeze : ∀ x,status x=0→step x=x) (n a : ℕ) :
    a∈finiteRegisterResult initial step status output n ↔
      ∃ k,status ((step^[k]) (initial n))=0 ∧ output ((step^[k]) (initial n))=a := by
  unfold finiteRegisterResult
  rw [relativeLeastSuccess_mem_iff]
  · simp [finiteRegisterClock]
  · intro m t u ht hu
    have freeze {k j : ℕ} (hkj : k≤j) (hk : status ((step^[k]) (initial m))=0) :
        (step^[j]) (initial m)=(step^[k]) (initial m) := by
      have hm (c : ℕ) : (step^[c]) ((step^[k]) (initial m))=(step^[k]) (initial m) := by
        induction c with
        | zero => rfl
        | succ c ih => rw [Function.iterate_succ_apply',ih,hFreeze _ hk]
      calc
        _ = (step^[j-k+k]) (initial m) := by rw [Nat.sub_add_cancel hkj]
        _ = (step^[j-k]) ((step^[k]) (initial m)) := by rw [Function.iterate_add_apply]
        _ = _ := hm _
    simp only [finiteRegisterClock,Function.comp_def,Nat.unpair_pair] at ht hu ⊢
    rcases le_total t u with h|h
    · rw [freeze h ht]
    · rw [freeze h hu]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finiteRegisterResult_recursiveIn
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finiteRegisterResult_exact

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn

variable {O : Set (ℕ→.ℕ)}

def constDivModStep (base x : ℕ) : ℕ :=
  let (q,r) := x.unpair
  if r+1<base then Nat.pair q (r+1) else Nat.pair (q+1) 0

theorem constDivModStep_recursive (base : ℕ) :
    ActualTotalRecursiveIn O (constDivModStep base) := by
  have hSuccL : ActualTotalRecursiveIn O (fun n=>n.unpair.1+1) := comp succ left
  have hSuccR : ActualTotalRecursiveIn O (fun n=>n.unpair.2+1) := comp succ right
  apply recursiveIn_pointwise_eq
    (branchZero (lessThan hSuccR (const base)) (pair hSuccL zero) (pair left hSuccR))
  intro x
  cases h : x.unpair with
  | mk q r =>
    by_cases hh : r+1<base
    · simp [constDivModStep,h,hh]
    · simp [constDivModStep,h,hh]

theorem constDivModStep_exact {base : ℕ} (hb : 0<base) (n : ℕ) :
    ((constDivModStep base)^[n]) (Nat.pair 0 0)=Nat.pair (n/base) (n%base) := by
  induction n with
  | zero => simp [Function.iterate_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    have h := Nat.mod_add_div n base
    have hr := Nat.mod_lt n hb
    have he : n+1=(n%base+1)+base*(n/base) := by omega
    by_cases ht : n%base+1<base
    · have hm : (n+1)%base=n%base+1 := by
        rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
      have hq : (n+1)/base=n/base := by
        rw [he,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt ht,Nat.zero_add]
      simp [constDivModStep,ht,hm,hq]
    · have hh : n%base+1=base := by omega
      have hN : n+1=0+base*(n/base+1) := by
        rw [he,hh,Nat.mul_add,Nat.mul_one,Nat.zero_add,Nat.add_comm]
      have hm : (n+1)%base=0 := by rw [hN,Nat.add_mul_mod_self_left,Nat.zero_mod]
      have hq : (n+1)/base=n/base+1 := by rw [hN,Nat.add_mul_div_left _ _ hb,Nat.zero_div,Nat.zero_add]
      simp [constDivModStep,ht,hm,hq]

theorem constDivMod {base : ℕ} (h : 0<base) :
    ActualTotalRecursiveIn O (fun n=>Nat.pair (n/base) (n%base)) := by
  apply recursiveIn_pointwise_eq (comp (recursiveIn_iterated_step (constDivModStep_recursive base))
    (pair (const (Nat.pair 0 0)) id))
  intro n
  simp only [Function.comp_def,Nat.unpair_pair]
  exact congrArg Part.some (constDivModStep_exact h n)

theorem divideConst {base : ℕ} (h : 0<base) :
    ActualTotalRecursiveIn O (fun n=>n/base) := by
  apply recursiveIn_pointwise_eq (comp left (constDivMod h))
  intro n
  simp

theorem modConst {base : ℕ} (h : 0<base) :
    ActualTotalRecursiveIn O (fun n=>n%base) := by
  apply recursiveIn_pointwise_eq (comp right (constDivMod h))
  intro n
  simp

end InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn.divideConst
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn.modConst

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn
variable {O : Set (ℕ→.ℕ)}

theorem add : ActualTotalRecursiveIn O (fun n=>n.unpair.1+n.unpair.2) := by
  apply recursiveIn_pointwise_eq (recursiveIn_iterated_step succ)
  intro n
  have hh (a k : ℕ) : (Nat.succ^[k]) a=a+k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl
  exact congrArg Part.some (hh _ _)

theorem sum {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>f n+g n) := by
  apply recursiveIn_pointwise_eq (comp add (pair hf hg))
  intro n
  simp

theorem diff {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>f n-g n) := by
  apply recursiveIn_pointwise_eq (comp sub (pair hf hg))
  intro n
  simp

theorem mulConst (a : ℕ) : ActualTotalRecursiveIn O (fun n=>a*n) := by
  have ht := sum (const (O:=O) a) id
  apply recursiveIn_pointwise_eq (comp (recursiveIn_iterated_step ht) (pair zero id))
  intro n
  have hh (k : ℕ) : ((fun n=>a+n)^[k]) 0=a*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,Nat.mul_succ,Nat.add_comm]
  simp only [Function.comp_def,Nat.unpair_pair]
  exact congrArg Part.some (hh _)

theorem branchEqConst {test f g : ℕ→ℕ} (a : ℕ) (ht : ActualTotalRecursiveIn O test)
    (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>if test n=a then f n else g n) := by
  apply recursiveIn_pointwise_eq
    (branchZero (sum (diff ht (const a)) (diff (const a) ht)) hf hg)
  intro n
  by_cases h : test n=a
  · simp [h]
  · have hh : test n-a+(a-test n)≠0 := by omega
    change Part.some (if test n-a+(a-test n)=0 then f n else g n)=
      Part.some (if test n=a then f n else g n)
    rw [ite_eq_right hh,ite_eq_right h]

end InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn.mulConst
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn.branchEqConst

open Part Function
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

/-- Total single-register terms. Their only free variable is the
literal numerical machine state. The language is independent of
any external oracle. -/
inductive RegTerm : Type
  | input
  | const (n : ℕ)
  | left (e : RegTerm)
  | right (e : RegTerm)
  | pair (e f : RegTerm)
  | succ (e : RegTerm)
  | pred (e : RegTerm)
  | add (e f : RegTerm)
  | sub (e f : RegTerm)
  | divide (base : ℕ) (h : 0<base) (e : RegTerm)
  | modulus (base : ℕ) (h : 0<base) (e : RegTerm)
  | snapshotLookup (window data pos : RegTerm)
  | branchZero (test yes no : RegTerm)
  | branchEq (e f yes no : RegTerm)
  | branchLt (e f yes no : RegTerm)

namespace RegTerm

def val : RegTerm→ℕ→ℕ
  | .input,n=>n
  | .const c,_=>c
  | .left e,n=>(e.val n).unpair.1
  | .right e,n=>(e.val n).unpair.2
  | .pair e f,n=>Nat.pair (e.val n) (f.val n)
  | .succ e,n=>e.val n+1
  | .pred e,n=>e.val n-1
  | .add e f,n=>e.val n+f.val n
  | .sub e f,n=>e.val n-f.val n
  | .divide b _ e,n=>e.val n/b
  | .modulus b _ e,n=>e.val n%b
  | .snapshotLookup window data pos,n=>
    (((fun x : ℕ=>x.unpair.1)^[window.val n-(pos.val n+1)]) (data.val n)).unpair.2
  | .branchZero test yes no,n=>if test.val n=0 then yes.val n else no.val n
  | .branchEq e f yes no,n=>if e.val n=f.val n then yes.val n else no.val n
  | .branchLt e f yes no,n=>if e.val n<f.val n then yes.val n else no.val n

theorem val_recursive {O : Set (ℕ→.ℕ)} (e : RegTerm) : ActualTotalRecursiveIn O e.val := by
  induction e with
  | input => exact ActualTotalRecursiveIn.id
  | const a => exact ActualTotalRecursiveIn.const a
  | left _ ih => exact ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.left ih
  | right _ ih => exact ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.right ih
  | pair _ _ ih ih' => exact ActualTotalRecursiveIn.pair ih ih'
  | succ _ ih => exact ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.succ ih
  | pred _ ih => exact ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.pred ih
  | add _ _ ih ih' => exact ActualTotalRecursiveIn.sum ih ih'
  | sub _ _ ih ih' => exact ActualTotalRecursiveIn.diff ih ih'
  | divide _ h _ ih => exact ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.divideConst h) ih
  | modulus _ h _ ih => exact ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.modConst h) ih
  | snapshotLookup window data pos hw hd hp =>
    let read (a d j : ℕ) := (((fun x : ℕ=>x.unpair.1)^[a-(j+1)]) d).unpair.2
    apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp
      (ActualTotalRecursiveIn.packedRootRegisterLookup (lookup:=read) (fun _ _ _=>rfl))
      (ActualTotalRecursiveIn.pair hw (ActualTotalRecursiveIn.pair hd hp)))
    intro n
    simp [read,val]
  | branchZero _ _ _ ht hy hn => exact ActualTotalRecursiveIn.branchZero ht hy hn
  | branchEq e f y n he hf hy hn =>
    apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.branchZero (ActualTotalRecursiveIn.sum (ActualTotalRecursiveIn.diff he hf) (ActualTotalRecursiveIn.diff hf he)) hy hn)
    intro u
    change Part.some (if e.val u-f.val u+(f.val u-e.val u)=0 then y.val u else n.val u)=
      Part.some (if e.val u=f.val u then y.val u else n.val u)
    have hh : e.val u-f.val u+(f.val u-e.val u)=0 ↔ e.val u=f.val u := by omega
    rw [if_congr hh rfl rfl]
  | branchLt e f y n he hf hy hn =>
    apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.branchZero (ActualTotalRecursiveIn.lessThan he hf) hn hy)
    intro u
    change Part.some (if (if e.val u<f.val u then 1 else 0)=0 then n.val u else y.val u)=
      Part.some (if e.val u<f.val u then y.val u else n.val u)
    by_cases h : e.val u<f.val u <;> simp [h]

abbrev lit := RegTerm.const
abbrev N := RegTerm.input
abbrev p₁ := RegTerm.left
abbrev p₂ := RegTerm.right
abbrev vPair := RegTerm.pair
abbrev eq := RegTerm.branchEq
abbrev lt := RegTerm.branchLt
abbrev z := RegTerm.branchZero

/-- A finite selector compiles to nested tests; invalid tags are
sent to one explicit default. -/
def select (tag : RegTerm) (xs : List (ℕ×RegTerm)) (fallback : RegTerm) : RegTerm :=
  xs.foldr (fun x out=>.branchEq tag (.const x.1) x.2 out) fallback

@[simp] theorem val_select_nil (tag fallback : RegTerm) (n : ℕ) :
    (select tag [] fallback).val n=fallback.val n := rfl

@[simp] theorem val_select_cons (tag fallback : RegTerm) (k : ℕ) (e : RegTerm) (rest : List (ℕ×RegTerm))
    (n : ℕ) :
    (select tag ((k,e)::rest) fallback).val n=
      if tag.val n=k then e.val n else (select tag rest fallback).val n := rfl

end RegTerm

theorem registerTermProgram_recursive (init step status output : RegTerm) :
    Nat.RecursiveIn ∅ (finiteRegisterResult init.val step.val status.val output.val) :=
  finiteRegisterResult_recursiveIn init.val_recursive step.val_recursive status.val_recursive output.val_recursive

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.RegTerm.val_recursive
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.registerTermProgram_recursive

open Part Function
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
namespace SnapshotRegister

open RegTerm (lit N p₁ p₂ vPair eq lt z)

def pack : List ℕ→ℕ
  | []=>0
  | a::l=>Nat.pair a (pack l)

def termPack : List RegTerm→RegTerm
  | []=>lit 0
  | a::l=>vPair a (termPack l)

@[simp] theorem termPack_val (l : List RegTerm) (n : ℕ) :
    (termPack l).val n=pack (l.map (fun r=>r.val n)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [termPack,pack,RegTerm.val,ih]

def field (e : RegTerm) : ℕ→RegTerm
  | 0 => p₁ e
  | k+1 => field (p₂ e) k

def job (tag : ℕ) (payload : List ℕ) : ℕ := Nat.pair tag (pack payload)
def tJob (tag : ℕ) (payload : List RegTerm) : RegTerm := vPair (lit tag) (termPack payload)
def ret (r : ℕ) : ℕ := Nat.pair 0 r
def tRet (r : RegTerm) : RegTerm := vPair (lit 0) r
def push (d stack : ℕ) : ℕ := (Nat.pair d stack)+1
def tPush (d stack : RegTerm) : RegTerm := .succ (vPair d stack)
def cfg (env stack ctrl : ℕ) : ℕ := Nat.pair (Nat.pair env stack) ctrl
def tCfg (env stack ctrl : RegTerm) : RegTerm := vPair (vPair env stack) ctrl

abbrev env : RegTerm := p₁ (p₁ N)
abbrev stk : RegTerm := p₂ (p₁ N)
abbrev ctrl : RegTerm := p₂ N
abbrev tag : RegTerm := p₁ ctrl
abbrev payload : RegTerm := p₂ ctrl
abbrev arg (j : ℕ) : RegTerm := field payload j
abbrev fuel0 : RegTerm := p₁ (p₂ (p₁ env))
abbrev cap : RegTerm := p₂ (p₂ (p₁ env))
abbrev snapshot : RegTerm := p₂ env
abbrev stackTop : RegTerm := p₁ (.pred stk)
abbrev stackTail : RegTerm := p₂ (.pred stk)
abbrev frameTag : RegTerm := p₁ stackTop
abbrev frameArg (j : ℕ) : RegTerm := field (p₂ stackTop) j
abbrev reply : RegTerm := payload

abbrev go (cmd : RegTerm) : RegTerm := tCfg env stk cmd
abbrev await (cmd fr : RegTerm) : RegTerm := tCfg env (tPush fr stk) cmd
abbrev resumeWith (cmd : RegTerm) : RegTerm := tCfg env stackTail cmd
abbrev resumeAwait (cmd fr : RegTerm) : RegTerm := tCfg env (tPush fr stackTail) cmd

abbrev R (side path i : ℕ) : ℕ := job 1 [side,path,i]
abbrev E (side path fuel expr i : ℕ) : ℕ := job 2 [side,path,fuel,expr,i]
abbrev S (side path fuel expr i start count : ℕ) : ℕ := job 3 [side,path,fuel,expr,i,start,count]
abbrev D (n path : ℕ) : ℕ := job 4 [n,path]
abbrev V (n path count f t : ℕ) : ℕ := job 5 [n,path,count,f,t]

abbrev tRead (side path i : RegTerm) : RegTerm := tJob 1 [side,path,i]
abbrev tEval (side path fuel expr i : RegTerm) : RegTerm := tJob 2 [side,path,fuel,expr,i]
abbrev tSearch (side path fuel expr i start count : RegTerm) : RegTerm :=
  tJob 3 [side,path,fuel,expr,i,start,count]
abbrev tDecode (n path : RegTerm) : RegTerm := tJob 4 [n,path]
abbrev tVote (n path count f t : RegTerm) : RegTerm := tJob 5 [n,path,count,f,t]

/-- Read-only ground-side instruction. Shifted tapes extend a
reversed path code, never an implicit higher-order oracle. -/
def readStep (expr : ℕ) : RegTerm :=
  let side := arg 0
  let path := arg 1
  let i := arg 2
  z path
    (go (tRet (lt i cap
      (.succ (z side (p₁ (.snapshotLookup cap snapshot i)) (p₂ (.snapshotLookup cap snapshot i))))
      (lit 0))))
    (go (tEval side (p₂ (.pred path)) fuel0 (lit expr) (vPair (p₁ (.pred path)) i)))

/-- Instruction dispatch for the literal finite-clock arithmetic
expression, with its syntax tagged as an ordinary numerical tree. -/
def evalStep : RegTerm :=
  let side := arg 0
  let path := arg 1
  let clock := arg 2
  let expr := arg 3
  let i := arg 4
  let k := .pred clock
  let leftExpr := p₁ (p₂ expr)
  let rightExpr := p₂ (p₂ expr)
  z clock (go (tRet (lit 0))) (RegTerm.select (p₁ expr)
    [ (0,go (tRet (lit 1))),
      (1,go (tRet (.succ (.succ i)))),
      (2,go (tRet (.succ (p₁ i)))),
      (3,go (tRet (.succ (p₂ i)))),
      (4,go (tRead side path i)),
      (5,await (tEval side path k leftExpr i) (tJob 1 [side,path,k,rightExpr,i])),
      (6,await (tEval side path k rightExpr i) (tJob 3 [side,path,k,leftExpr])),
      (7,z (p₂ i)
          (go (tEval side path k leftExpr (p₁ i)))
          (await (tEval side path k expr (vPair (p₁ i) (.pred (p₂ i))))
            (tJob 4 [side,path,k,rightExpr,p₁ i,.pred (p₂ i)]))),
      (8,go (tSearch side path k (p₂ expr) i (lit 0) clock)) ]
    (go (tRet (lit 0))))

def searchStep : RegTerm :=
  let side := arg 0
  let path := arg 1
  let fuel := arg 2
  let expr := arg 3
  let i := arg 4
  let start := arg 5
  let count := arg 6
  z count (go (tRet (lit 0)))
    (await (tEval side path fuel expr (vPair i start))
      (tJob 5 [side,path,fuel,expr,i,start,.pred count]))

def decodeStep : RegTerm :=
  let n := arg 0
  let path := arg 1
  z n (await (tRead (lit 0) path (lit 0)) (tJob 6 [path]))
      (go (tVote (.pred n) path (lit 64) (lit 0) (lit 0)))

def voteStep : RegTerm :=
  let n := arg 0
  let path := arg 1
  let count := arg 2
  let f := arg 3
  let t := arg 4
  z count (go (tRet (lt t (lit 33) (lt f (lit 33) (lit 0) (lit 1)) (lit 2))))
    (await (tDecode n (tPush (.pred count) path)) (tJob 8 [n,path,.pred count,f,t]))

def finishWith (term : RegTerm) : RegTerm := resumeWith (tRet term)
def isBinary (q yes no : RegTerm) : RegTerm := eq q (lit 1) yes (eq q (lit 2) yes no)

def returnStep : RegTerm :=
  z stk N (RegTerm.select frameTag
   [ (1,z reply (finishWith (lit 0))
       (resumeAwait
         (tEval (frameArg 0) (frameArg 1) (frameArg 2) (frameArg 3) (frameArg 4))
         (tJob 2 [reply]))),
     (2,z reply (finishWith (lit 0)) (finishWith (.succ (vPair (.pred (frameArg 0)) (.pred reply))))),
     (3,z reply (finishWith (lit 0))
       (resumeWith (tEval (frameArg 0) (frameArg 1) (frameArg 2) (frameArg 3) (.pred reply)))),
     (4,z reply (finishWith (lit 0))
       (resumeWith (tEval (frameArg 0) (frameArg 1) (frameArg 2) (frameArg 3)
         (vPair (frameArg 4) (vPair (frameArg 5) (.pred reply)))))),
     (5,z reply (finishWith (lit 0)) (eq reply (lit 1)
       (finishWith (.succ (frameArg 5)))
       (resumeWith (tSearch (frameArg 0) (frameArg 1) (frameArg 2) (frameArg 3) (frameArg 4)
         (.succ (frameArg 5)) (frameArg 6))))),
     (6,isBinary reply
       (resumeAwait (tRead (lit 1) (frameArg 0) (lit 0)) (tJob 7 [reply]))
       (finishWith (lit 0))),
     (7,isBinary reply (finishWith (eq reply (frameArg 0) (lit 1) (lit 2))) (finishWith (lit 0))),
     (8,resumeWith (tVote (frameArg 0) (frameArg 1) (frameArg 2)
       (eq reply (lit 1) (.succ (frameArg 3)) (frameArg 3))
       (eq reply (lit 2) (.succ (frameArg 4)) (frameArg 4)))) ]
   (finishWith (lit 0)))

def stepTerm (expr : ℕ) : RegTerm :=
  RegTerm.select tag
    [(0,returnStep),(1,readStep expr),(2,evalStep),(3,searchStep),(4,decodeStep),(5,voteStep)]
    (go (tRet (lit 0)))

def initialTerm : RegTerm := tCfg N (lit 0) (tDecode (p₁ (p₁ N)) (lit 0))
def statusTerm : RegTerm := z stk (z tag (lit 0) (lit 1)) (lit 1)
def outputTerm : RegTerm := payload

def step (expr : ℕ) : ℕ→ℕ := (stepTerm expr).val

theorem machineResult_recursive (expr : ℕ) :
    Nat.RecursiveIn ∅ (finiteRegisterResult initialTerm.val (step expr) statusTerm.val outputTerm.val) :=
  registerTermProgram_recursive initialTerm (stepTerm expr) statusTerm outputTerm

end SnapshotRegister
end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister.machineResult_recursive

open Part Function
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister

def inputCode (n F K data : ℕ) : ℕ := Nat.pair (Nat.pair n (Nat.pair F K)) data
def groundRead (K data sd i : ℕ) : ℕ :=
  if i<K then
    let v := (((fun x : ℕ=>x.unpair.1)^[K-(i+1)]) data).unpair.2
    (if sd=0 then v.unpair.1 else v.unpair.2)+1
  else 0
abbrev leaf (k : ℕ) : ℕ := Nat.pair k 0
abbrev node (k a b : ℕ) : ℕ := Nat.pair k (Nat.pair a b)
abbrev muNode (a : ℕ) : ℕ := Nat.pair 8 a

section MachineStepEquations

set_option linter.unusedSimpArgs false

macro "machine_simp" : tactic =>
  `(tactic| simp [step,stepTerm,readStep,evalStep,searchStep,decodeStep,voteStep,returnStep,
      initialTerm,statusTerm,outputTerm,cfg,job,ret,push,pack,tCfg,tJob,tRet,tPush,field,
      RegTerm.val,inputCode,groundRead,isBinary,finishWith,Nat.succ_eq_add_one])

@[simp] theorem step_read_base (m n F K data stk sd i : ℕ) :
    step m (cfg (inputCode n F K data) stk (R sd 0 i)) =
      cfg (inputCode n F K data) stk (ret (groundRead K data sd i)) := by machine_simp

@[simp] theorem step_read_extend (m n F K data stk sd i s p : ℕ) :
    step m (cfg (inputCode n F K data) stk (R sd (push s p) i)) =
      cfg (inputCode n F K data) stk (E sd p F m (Nat.pair s i)) := by machine_simp

@[simp] theorem step_eval_fuel_zero (m g stk sd p c i : ℕ) :
    step m (cfg g stk (E sd p 0 c i))=cfg g stk (ret 0) := by machine_simp

theorem step_eval_leaf_zero (m g stk sd p k i : ℕ) :
    step m (cfg g stk (E sd p (k+1) (leaf 0) i))=cfg g stk (ret 1) := by machine_simp

theorem step_eval_leaf_succ (m g stk sd p k i : ℕ) :
    step m (cfg g stk (E sd p (k+1) (leaf 1) i))=cfg g stk (ret (i+1+1)) := by machine_simp

theorem step_eval_leaf_left (m g stk sd p k i : ℕ) :
    step m (cfg g stk (E sd p (k+1) (leaf 2) i))=cfg g stk (ret (i.unpair.1+1)) := by machine_simp

theorem step_eval_leaf_right (m g stk sd p k i : ℕ) :
    step m (cfg g stk (E sd p (k+1) (leaf 3) i))=cfg g stk (ret (i.unpair.2+1)) := by machine_simp

theorem step_eval_leaf_read (m g stk sd p k i : ℕ) :
    step m (cfg g stk (E sd p (k+1) (leaf 4) i))=cfg g stk (R sd p i) := by machine_simp

theorem step_eval_pair (m g stk sd p k a b i : ℕ) :
    step m (cfg g stk (E sd p (k+1) (node 5 a b) i))=
      cfg g (push (job 1 [sd,p,k,b,i]) stk) (E sd p k a i) := by machine_simp

theorem step_eval_comp (m g stk sd p k a b i : ℕ) :
    step m (cfg g stk (E sd p (k+1) (node 6 a b) i))=
      cfg g (push (job 3 [sd,p,k,a]) stk) (E sd p k b i) := by machine_simp

theorem step_eval_prim_zero (m g stk sd p k a b x : ℕ) :
    step m (cfg g stk (E sd p (k+1) (node 7 a b) (Nat.pair x 0)))=
      cfg g stk (E sd p k a x) := by machine_simp

theorem step_eval_prim_succ (m g stk sd p k a b x n : ℕ) :
    step m (cfg g stk (E sd p (k+1) (node 7 a b) (Nat.pair x (n+1))))=
      cfg g (push (job 4 [sd,p,k,b,x,n]) stk) (E sd p k (node 7 a b) (Nat.pair x n)) := by machine_simp

theorem step_eval_mu (m g stk sd p k a i : ℕ) :
    step m (cfg g stk (E sd p (k+1) (muNode a) i))=
      cfg g stk (S sd p k a i 0 (k+1)) := by machine_simp

theorem step_search_zero (m g stk sd p k a i j : ℕ) :
    step m (cfg g stk (S sd p k a i j 0))=cfg g stk (ret 0) := by machine_simp

theorem step_search_succ (m g stk sd p k a i j r : ℕ) :
    step m (cfg g stk (S sd p k a i j (r+1)))=
      cfg g (push (job 5 [sd,p,k,a,i,j,r]) stk) (E sd p k a (Nat.pair i j)) := by machine_simp

theorem step_pair_left (m g stk sd p k b i u : ℕ) :
    step m (cfg g (push (job 1 [sd,p,k,b,i]) stk) (ret u))=
      if u=0 then cfg g stk (ret 0)
      else cfg g (push (job 2 [u]) stk) (E sd p k b i) := by machine_simp

theorem step_pair_right (m g stk u v : ℕ) :
    step m (cfg g (push (job 2 [u]) stk) (ret v))=
      if v=0 then cfg g stk (ret 0)
      else cfg g stk (ret (Nat.pair (u-1) (v-1)+1)) := by machine_simp

theorem step_comp_resume (m g stk sd p k a u : ℕ) :
    step m (cfg g (push (job 3 [sd,p,k,a]) stk) (ret u))=
      if u=0 then cfg g stk (ret 0)
      else cfg g stk (E sd p k a (u-1)) := by machine_simp

theorem step_prim_resume (m g stk sd p k b x n u : ℕ) :
    step m (cfg g (push (job 4 [sd,p,k,b,x,n]) stk) (ret u))=
      if u=0 then cfg g stk (ret 0)
      else cfg g stk (E sd p k b (Nat.pair x (Nat.pair n (u-1)))) := by machine_simp

theorem step_search_resume (m g stk sd p k a i j r u : ℕ) :
    step m (cfg g (push (job 5 [sd,p,k,a,i,j,r]) stk) (ret u))=
      if u=0 then cfg g stk (ret 0)
      else if u=1 then cfg g stk (ret (j+1))
      else cfg g stk (S sd p k a i (j+1) r) := by machine_simp

theorem step_decode_zero (m g stk p : ℕ) :
    step m (cfg g stk (D 0 p))=cfg g (push (job 6 [p]) stk) (R 0 p 0) := by machine_simp

theorem step_decode_succ (m g stk n p : ℕ) :
    step m (cfg g stk (D (n+1) p))=cfg g stk (V n p 64 0 0) := by machine_simp

theorem step_leaf_left (m g stk p u : ℕ) :
    step m (cfg g (push (job 6 [p]) stk) (ret u))=
      if u=1 ∨ u=2 then cfg g (push (job 7 [u]) stk) (R 1 p 0)
      else cfg g stk (ret 0) := by
  machine_simp
  by_cases h1 : u=1 <;> by_cases h2 : u=2 <;> simp [h1,h2]

theorem step_leaf_right (m g stk u v : ℕ) :
    step m (cfg g (push (job 7 [u]) stk) (ret v))=
      if v=1 ∨ v=2 then cfg g stk (ret (if v=u then 1 else 2))
      else cfg g stk (ret 0) := by
  machine_simp
  by_cases h1 : v=1 <;> by_cases h2 : v=2 <;> simp [h1,h2]

theorem step_vote_zero (m g stk n p f t : ℕ) :
    step m (cfg g stk (V n p 0 f t))=
      cfg g stk (ret (if t<33 then (if f<33 then 0 else 1) else 2)) := by machine_simp

theorem step_vote_succ (m g stk n p k f t : ℕ) :
    step m (cfg g stk (V n p (k+1) f t))=
      cfg g (push (job 8 [n,p,k,f,t]) stk) (D n (push k p)) := by machine_simp

theorem step_vote_resume (m g stk n p k f t u : ℕ) :
    step m (cfg g (push (job 8 [n,p,k,f,t]) stk) (ret u))=
      cfg g stk (V n p k (if u=1 then f+1 else f) (if u=2 then t+1 else t)) := by machine_simp

theorem step_return_terminal (m g u : ℕ) :
    step m (cfg g 0 (ret u))=cfg g 0 (ret u) := by machine_simp

theorem initialTerm_exact (n F K data : ℕ) :
    initialTerm.val (inputCode n F K data)=cfg (inputCode n F K data) 0 (D n 0) := by machine_simp

theorem statusTerm_exact (g stk c : ℕ) :
    statusTerm.val (cfg g stk c)=0 ↔ stk=0∧c.unpair.1=0 := by
  machine_simp
  by_cases h : stk=0 <;> by_cases ha : c.unpair.1=0 <;> simp [h,ha]

theorem outputTerm_exact (g stk r : ℕ) :
    outputTerm.val (cfg g stk (ret r))=r := by machine_simp

theorem terminal_freezes (m x : ℕ) (h : statusTerm.val x=0) : step m x=x := by
  have hx : x=cfg x.unpair.1.unpair.1 x.unpair.1.unpair.2 x.unpair.2 := by simp [cfg,Nat.pair_unpair]
  have hC : x.unpair.1.unpair.2=0∧x.unpair.2.unpair.1=0 :=
    (statusTerm_exact _ _ _).mp (hx ▸ h)
  have hU : x.unpair.2=ret x.unpair.2.unpair.2 := by
    simp only [ret,←hC.2,Nat.pair_unpair]
  have hX : x=cfg x.unpair.1.unpair.1 0 (ret x.unpair.2.unpair.2) := by
    calc
      x=cfg x.unpair.1.unpair.1 x.unpair.1.unpair.2 x.unpair.2 := hx
      _=_ := congrArg₂ (cfg x.unpair.1.unpair.1) hC.1 hU
  calc
    step m x=step m (cfg x.unpair.1.unpair.1 0 (ret x.unpair.2.unpair.2)) := congrArg (step m) hX
    _=cfg x.unpair.1.unpair.1 0 (ret x.unpair.2.unpair.2) := step_return_terminal _ _ _
    _=x := hX.symm

end MachineStepEquations
end InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister.terminal_freezes
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister.step_eval_prim_succ
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister.step_vote_resume

end

open Function
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister
set_option linter.unusedSimpArgs false

def Reach (m a b : ℕ) : Prop := ∃ k,(step m)^[k] a=b

theorem Reach.stay (m a : ℕ) : Reach m a a := ⟨0,rfl⟩

theorem Reach.one {m a b : ℕ} (h : step m a=b) : Reach m a b :=
  ⟨1,by simpa using h⟩

theorem Reach.trans {m a b c : ℕ} (h : Reach m a b) (k : Reach m b c) : Reach m a c := by
  obtain ⟨i,hi⟩:=h
  obtain ⟨j,hj⟩:=k
  exact ⟨j+i,by rw [Function.iterate_add_apply,hi,hj]⟩

def exprCode : Expr→ℕ
  | .zero=>leaf 0
  | .succ=>leaf 1
  | .left=>leaf 2
  | .right=>leaf 3
  | .oracle=>leaf 4
  | .pair a b=>node 5 (exprCode a) (exprCode b)
  | .comp a b=>node 6 (exprCode a) (exprCode b)
  | .prim a b=>node 7 (exprCode a) (exprCode b)
  | .mu a=>muNode (exprCode a)

def pathCode : PhysicalDecoderPath→ℕ
  | []=>0
  | s::p=>push s.val (pathCode p)

def optionNatCode : Option ℕ→ℕ
  | none=>0
  | some n=>n+1

def optionBitCode (v : Option Bool) : ℕ := optionNatCode (v.map Bool.toNat)

theorem reachSearch
    (m g sd p k c i : ℕ) (oracleResult : ℕ→Option ℕ)
    (h : ∀ j stk, Reach m (cfg g stk (E sd p k c (Nat.pair i j)))
      (cfg g stk (ret (optionNatCode (oracleResult j))))) :
    ∀ j r stk, Reach m (cfg g stk (S sd p k c i j r))
      (cfg g stk (ret (optionNatCode (boundedSearch oracleResult r j)))) := by
  intro j r
  induction r generalizing j with
  | zero => intro stk; exact Reach.one (step_search_zero _ _ _ _ _ _ _ _ _)
  | succ r ih =>
    intro stk
    refine (Reach.one (step_search_succ m g stk sd p k c i j r)).trans ((h j _).trans ?_)
    cases he : oracleResult j with
    | none =>
      simp only [boundedSearch,he,optionNatCode]
      apply Reach.one
      simpa using step_search_resume m g stk sd p k c i j r 0
    | some a =>
      cases a with
      | zero =>
        simp only [boundedSearch,he,optionNatCode]
        apply Reach.one
        simpa using step_search_resume m g stk sd p k c i j r 1
      | succ a =>
        simp only [boundedSearch,he,optionNatCode]
        refine (Reach.one ?_).trans (ih (j+1) stk)
        simpa using step_search_resume m g stk sd p k c i j r (a+1+1)

/-- Exact arithmetic machine simulation for a fixed lineage whose
read requests have already been discharged. The stack is an
arbitrary parameter and is preserved until the answer is returned. -/
theorem reachEval_from_read (m g sd p : ℕ) (oracle : ℕ→Option ℕ)
    (h : ∀ i stk, Reach m (cfg g stk (R sd p i))
      (cfg g stk (ret (optionNatCode (oracle i))))) :
    ∀ k c i stk, Reach m (cfg g stk (E sd p k (exprCode c) i))
      (cfg g stk (ret (optionNatCode (evalFuelOnPartialOracle oracle k c i)))) := by
  intro k
  induction k with
  | zero =>
    intro c i stk
    exact Reach.one (step_eval_fuel_zero _ _ _ _ _ _ _)
  | succ k ih =>
    intro c i stk
    cases c with
    | zero => exact Reach.one (step_eval_leaf_zero _ _ _ _ _ _ _)
    | succ => exact Reach.one (step_eval_leaf_succ _ _ _ _ _ _ _)
    | left => exact Reach.one (step_eval_leaf_left _ _ _ _ _ _ _)
    | right => exact Reach.one (step_eval_leaf_right _ _ _ _ _ _ _)
    | oracle => exact (Reach.one (step_eval_leaf_read _ _ _ _ _ _ _)).trans (h i stk)
    | pair a b =>
      let K := push (job 1 [sd,p,k,exprCode b,i]) stk
      refine (Reach.one (step_eval_pair m g stk sd p k (exprCode a) (exprCode b) i)).trans
        ((ih a i K).trans ?_)
      cases ha : evalFuelOnPartialOracle oracle k a i with
      | none =>
        simp only [ha,evalFuelOnPartialOracle,Option.bind,optionNatCode]
        exact Reach.one (by simpa [K] using step_pair_left m g stk sd p k (exprCode b) i 0)
      | some u =>
        simp only [ha,evalFuelOnPartialOracle,Option.bind,optionNatCode]
        have hs : Reach m (cfg g K (ret (u+1)))
            (cfg g (push (job 2 [u+1]) stk) (E sd p k (exprCode b) i)) :=
          Reach.one (by simpa [K] using step_pair_left m g stk sd p k (exprCode b) i (u+1))
        refine hs.trans ((ih b i _).trans ?_)
        cases hb : evalFuelOnPartialOracle oracle k b i with
        | none =>
          simp only [hb,Option.bind,optionNatCode]
          exact Reach.one (by simpa using step_pair_right m g stk (u+1) 0)
        | some v =>
          simp only [hb,Option.bind,optionNatCode]
          exact Reach.one (by simpa using step_pair_right m g stk (u+1) (v+1))
    | comp a b =>
      let K := push (job 3 [sd,p,k,exprCode a]) stk
      refine (Reach.one (step_eval_comp m g stk sd p k (exprCode a) (exprCode b) i)).trans
        ((ih b i K).trans ?_)
      cases hb : evalFuelOnPartialOracle oracle k b i with
      | none =>
        simp only [hb,evalFuelOnPartialOracle,Option.bind,optionNatCode]
        exact Reach.one (by simpa [K] using step_comp_resume m g stk sd p k (exprCode a) 0)
      | some u =>
        simp only [hb,evalFuelOnPartialOracle,Option.bind,optionNatCode]
        have hs : Reach m (cfg g K (ret (u+1))) (cfg g stk (E sd p k (exprCode a) u)) :=
          Reach.one (by simpa [K] using step_comp_resume m g stk sd p k (exprCode a) (u+1))
        exact hs.trans (ih a u stk)
    | prim a b =>
      obtain ⟨⟨x,n⟩,rfl⟩ := Nat.pairEquiv.surjective i
      cases n with
      | zero =>
        simp only [evalFuelOnPartialOracle,Nat.pairEquiv_apply,Function.uncurry,Prod.fst,Prod.snd,Nat.unpair_pair]
        exact (Reach.one (step_eval_prim_zero m g stk sd p k (exprCode a) (exprCode b) x)).trans
          (ih a x stk)
      | succ n =>
        let K := push (job 4 [sd,p,k,exprCode b,x,n]) stk
        simp only [evalFuelOnPartialOracle,Nat.pairEquiv_apply,Function.uncurry,Prod.fst,Prod.snd,Nat.unpair_pair]
        simp only [exprCode]
        refine (Reach.one (step_eval_prim_succ m g stk sd p k (exprCode a) (exprCode b) x n)).trans
          ((ih (.prim a b) (Nat.pair x n) K).trans ?_)
        cases hb : evalFuelOnPartialOracle oracle k (.prim a b) (Nat.pair x n) with
        | none =>
          simp only [hb,Option.bind,optionNatCode]
          exact Reach.one (by simpa [K] using step_prim_resume m g stk sd p k (exprCode b) x n 0)
        | some u =>
          simp only [hb,Option.bind,optionNatCode]
          have hs : Reach m (cfg g K (ret (u+1)))
              (cfg g stk (E sd p k (exprCode b) (Nat.pair x (Nat.pair n u)))) :=
            Reach.one (by simpa [K] using step_prim_resume m g stk sd p k (exprCode b) x n (u+1))
          exact hs.trans (ih b _ _)
    | mu a =>
      refine (Reach.one (step_eval_mu m g stk sd p k (exprCode a) i)).trans ?_
      exact reachSearch m g sd p k (exprCode a) i
        (fun j=>evalFuelOnPartialOracle oracle k a (Nat.pair i j))
        (fun j stk=>ih a _ stk) 0 (k+1) stk

end InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister.reachEval_from_read

open Function
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister
set_option linter.unusedSimpArgs false

def snapshotRoot (K data sd : ℕ) : Baire :=
  fun i=>if sd=0 then (pairedRootPackRead K data i).unpair.1
      else (pairedRootPackRead K data i).unpair.2

theorem groundRead_eq_snapshot (K data sd i : ℕ) :
    groundRead K data sd i=optionNatCode (finiteReadAlong .zero (snapshotRoot K data sd) 0 K [] i) := by
  by_cases h : i<K <;> simp [groundRead,finiteReadAlong,optionNatCode,h,pairedRootPackRead,snapshotRoot]

theorem reachReadEval_packed (code : Expr) (n F K data : ℕ) :
    ∀ path : PhysicalDecoderPath,
      (∀ sd i stk, Reach (exprCode code)
        (cfg (inputCode n F K data) stk (R sd (pathCode path) i))
        (cfg (inputCode n F K data) stk
          (ret (optionNatCode (finiteReadAlong code (snapshotRoot K data sd) F K path i))))) ∧
      (∀ sd k expr i stk, Reach (exprCode code)
        (cfg (inputCode n F K data) stk (E sd (pathCode path) k (exprCode expr) i))
        (cfg (inputCode n F K data) stk
          (ret (optionNatCode (evalFuelOnPartialOracle (finiteReadAlong code
            (snapshotRoot K data sd) F K path) k expr i))))) := by
  intro path
  induction path with
  | nil =>
    have hR (sd i stk : ℕ) : Reach (exprCode code)
        (cfg (inputCode n F K data) stk (R sd 0 i))
        (cfg (inputCode n F K data) stk
          (ret (optionNatCode (finiteReadAlong code (snapshotRoot K data sd) F K [] i)))) := by
      apply Reach.one
      rw [step_read_base,groundRead_eq_snapshot]
      rfl
    exact ⟨hR,fun sd=>reachEval_from_read _ _ sd 0 _ (hR sd)⟩
  | cons s p ih =>
    have hR (sd i stk : ℕ) : Reach (exprCode code)
        (cfg (inputCode n F K data) stk (R sd (pathCode (s::p)) i))
        (cfg (inputCode n F K data) stk
          (ret (optionNatCode (finiteReadAlong code (snapshotRoot K data sd) F K (s::p) i)))) :=
      (Reach.one (step_read_extend _ _ _ _ _ _ sd i s (pathCode p))).trans
        (ih.2 sd F code (Nat.pair s.val i) stk)
    exact ⟨hR,fun sd=>reachEval_from_read _ _ sd (pathCode (s::p)) _ (hR sd)⟩

def extendSlotVote (v : Fin 64→Option Bool) (j : ℕ) : Option Bool :=
  if hj : j<64 then v ⟨j,hj⟩ else none

def voteCount (v : ℕ→Option Bool) (b : Bool) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j=>v j=some b)).card

theorem voteCount_succ (v : ℕ→Option Bool) (b : Bool) (k : ℕ) :
    voteCount v b (k+1)=voteCount v b k+(if v k=some b then 1 else 0) := by
  unfold voteCount
  rw [Finset.range_add_one,Finset.filter_insert]
  by_cases h : v k=some b
  · have hn : k∉(Finset.range k).filter (fun j=>v j=some b) := by simp [Finset.mem_range]
    simp [h,Finset.card_insert_of_notMem hn]
  · simp [h]

theorem voteCount_extend64 (v : Fin 64→Option Bool) (b : Bool) :
    voteCount (extendSlotVote v) b 64=(visibleVotes v b).card := by
  let l : Fin 64↪ℕ := ⟨Fin.val,Fin.val_injective⟩
  have he : (visibleVotes v b).map l =
        (Finset.range 64).filter (fun j=>extendSlotVote v j=some b) := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,by
        simpa [extendSlotVote,l] using (Finset.mem_filter.mp hi).2⟩
    · intro hj
      obtain ⟨hr,hm⟩:=Finset.mem_filter.mp hj
      have ht:=Finset.mem_range.mp hr
      exact Finset.mem_map.mpr ⟨⟨j,ht⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [extendSlotVote,ht] using hm⟩,rfl⟩
  unfold voteCount
  rw [←he,Finset.card_map]

def finishedVote (f t : ℕ) : ℕ := if t<33 then (if f<33 then 0 else 1) else 2

theorem finishedVote_extend64 (v : Fin 64→Option Bool) :
    finishedVote (voteCount (extendSlotVote v) false 64) (voteCount (extendSlotVote v) true 64)=
      optionBitCode (majorityVote v) := by
  unfold finishedVote majorityVote
  rw [voteCount_extend64,voteCount_extend64]
  by_cases hT : 33≤(visibleVotes v true).card
  · simp [hT,not_lt_of_ge hT,optionBitCode,optionNatCode]
  · by_cases hF : 33≤(visibleVotes v false).card
    · simp [hT,hF,lt_of_not_ge hT,not_lt_of_ge hF,optionBitCode,optionNatCode]
    · simp [hT,hF,lt_of_not_ge hT,lt_of_not_ge hF,optionBitCode,optionNatCode]

theorem reachVote {m g n p : ℕ} (v : ℕ→Option Bool)
    (hv : ∀ j, j<64→∀ stk, Reach m (cfg g stk (D n (push j p)))
      (cfg g stk (ret (optionBitCode (v j))))) :
    ∀ k, k≤64→∀ f t stk, Reach m (cfg g stk (V n p k f t))
      (cfg g stk (ret (finishedVote (f+voteCount v false k) (t+voteCount v true k)))) := by
  intro k
  induction k with
  | zero =>
    intro hk f t stk
    apply Reach.one
    simpa [finishedVote,voteCount] using step_vote_zero m g stk n p f t
  | succ k ih =>
    intro hk f t stk
    refine (Reach.one (step_vote_succ m g stk n p k f t)).trans
      ((hv k (by omega) _).trans ((Reach.one (step_vote_resume m g stk n p k f t _)).trans ?_))
    let f' := if optionBitCode (v k)=1 then f+1 else f
    let t' := if optionBitCode (v k)=2 then t+1 else t
    have hf : f'+voteCount v false k=f+voteCount v false (k+1) := by
      rw [voteCount_succ]
      cases hvk : v k with
      | none => simp [f',hvk,optionBitCode,optionNatCode]
      | some b => cases b <;> simp [f',hvk,optionBitCode,optionNatCode]; omega
    have ht : t'+voteCount v true k=t+voteCount v true (k+1) := by
      rw [voteCount_succ]
      cases hvk : v k with
      | none => simp [t',hvk,optionBitCode,optionNatCode]
      | some b => cases b <;> simp [t',hvk,optionBitCode,optionNatCode]; omega
    simpa only [hf,ht] using ih (by omega) f' t' stk

end InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister.reachReadEval_packed
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister.reachVote

open Function
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister
set_option linter.unusedSimpArgs false

theorem binaryOracle_numeric (x : Option ℕ) (b : Bool) :
    binaryOracleAnswer x=some b ↔ optionNatCode x=b.toNat+1 := by
  cases x with
  | none => cases b <;> simp [binaryOracleAnswer,optionNatCode]
  | some n =>
    cases n with
    | zero => cases b <;> simp [binaryOracleAnswer,optionNatCode]
    | succ n =>
      cases n with
      | zero => cases b <;> simp [binaryOracleAnswer,optionNatCode]
      | succ n => cases b <;> simp [binaryOracleAnswer,optionNatCode]

theorem binaryOracle_numeric_none (x : Option ℕ) (h : binaryOracleAnswer x=none) :
    ¬(optionNatCode x=1∨optionNatCode x=2) := by
  rintro (h₀|h₁)
  · have hb := (binaryOracle_numeric x false).mpr h₀
    rw [h] at hb
    contradiction
  · have hb := (binaryOracle_numeric x true).mpr h₁
    rw [h] at hb
    contradiction

set_option maxHeartbeats 500000 in
theorem reachDecode_packed (code : Expr) (n F K data : ℕ) :
    ∀ depth path stk, Reach (exprCode code)
      (cfg (inputCode n F K data) stk (D depth (pathCode path)))
      (cfg (inputCode n F K data) stk (ret (optionBitCode
        (finiteTwoRecordDecodeAlong code (snapshotRoot K data 0)
          (snapshotRoot K data 1) F K depth path)))) := by
  intro depth
  induction depth with
  | zero =>
    intro path stk
    let m := exprCode code
    let g := inputCode n F K data
    let p := pathCode path
    let r₀ := finiteReadAlong code (snapshotRoot K data 0) F K path 0
    let r₁ := finiteReadAlong code (snapshotRoot K data 1) F K path 0
    refine (Reach.one (step_decode_zero m g stk p)).trans
      (((reachReadEval_packed code n F K data path).1 0 0 _).trans ?_)
    change Reach m (cfg g (push (job 6 [p]) stk) (ret (optionNatCode r₀)))
      (cfg g stk (ret (optionBitCode ((binaryOracleAnswer r₀).bind fun a=>
        (binaryOracleAnswer r₁).bind fun b=>some (Bool.xor a b)))))
    cases ha : binaryOracleAnswer r₀ with
    | none =>
      have h' := step_leaf_left m g stk p (optionNatCode r₀)
      rw [ite_eq_right (binaryOracle_numeric_none r₀ ha)] at h'
      simpa [ha,Option.bind,optionBitCode,optionNatCode] using Reach.one h'
    | some a =>
      have ha' := (binaryOracle_numeric r₀ a).mp ha
      have ha'' : optionNatCode r₀=1∨optionNatCode r₀=2 := by cases a <;> simp [ha']
      have hL := step_leaf_left m g stk p (optionNatCode r₀)
      rw [ite_eq_left ha''] at hL
      refine (Reach.one hL).trans (((reachReadEval_packed code n F K data path).1 1 0 _).trans ?_)
      change Reach m (cfg g (push (job 7 [optionNatCode r₀]) stk) (ret (optionNatCode r₁))) _
      cases hb : binaryOracleAnswer r₁ with
      | none =>
        have h' := step_leaf_right m g stk (optionNatCode r₀) (optionNatCode r₁)
        rw [ite_eq_right (binaryOracle_numeric_none r₁ hb)] at h'
        simpa [ha,hb,Option.bind,optionBitCode,optionNatCode] using Reach.one h'
      | some b =>
        have hb' := (binaryOracle_numeric r₁ b).mp hb
        have hb'' : optionNatCode r₁=1∨optionNatCode r₁=2 := by cases b <;> simp [hb']
        have hR := step_leaf_right m g stk (optionNatCode r₀) (optionNatCode r₁)
        rw [ite_eq_left hb'',ha',hb'] at hR
        have hCode : optionBitCode (some (Bool.xor a b)) =
            (if b.toNat+1=a.toNat+1 then 1 else 2) := by cases a <;> cases b <;> rfl
        simp only [ha,hb,Option.bind,ha',hb',hCode]
        exact Reach.one hR
  | succ depth ih =>
    intro path stk
    let m := exprCode code
    let g := inputCode n F K data
    let p := pathCode path
    let v (s : Fin 64) :=
      finiteTwoRecordDecodeAlong code (snapshotRoot K data 0) (snapshotRoot K data 1) F K depth (s::path)
    have hv (j : ℕ) (hj : j<64) (stk : ℕ) :
        Reach m (cfg g stk (D depth (push j p)))
        (cfg g stk (ret (optionBitCode (extendSlotVote v j)))) := by
      simpa [extendSlotVote,hj,v,p,pathCode] using ih (⟨j,hj⟩::path) stk
    refine (Reach.one (step_decode_succ m g stk depth p)).trans ?_
    change Reach m (cfg g stk (V depth p 64 0 0)) (cfg g stk (ret (optionBitCode (majorityVote v))))
    simpa only [Nat.zero_add,finishedVote_extend64] using reachVote (m:=m) (g:=g) (n:=depth)
      (p:=p) (extendSlotVote v) hv 64 le_rfl 0 0 stk

theorem pureSnapshotResult_inputCode (code : Expr) (n F K data : ℕ) :
    pureSnapshotResult code (inputCode n F K data)=
      finiteTwoRecordDecodeAlong code (snapshotRoot K data 0) (snapshotRoot K data 1) F K n [] := by
  rw [show snapshotRoot K data 0 = (fun i=>(pairedRootPackRead K data i).unpair.1) from rfl,
    show snapshotRoot K data 1 = (fun i=>(pairedRootPackRead K data i).unpair.2) from rfl]
  simp [pureSnapshotResult,inputCode,packedSnapshotDecode]

theorem machineResult_hits_pure (code : Expr) (input : ℕ) :
    optionBitCode (pureSnapshotResult code input)∈
      finiteRegisterResult initialTerm.val (step (exprCode code)) statusTerm.val outputTerm.val input := by
  rcases Nat.pairEquiv.surjective input with ⟨⟨a,data⟩,rfl⟩
  rcases Nat.pairEquiv.surjective a with ⟨⟨n,l⟩,rfl⟩
  rcases Nat.pairEquiv.surjective l with ⟨⟨F,K⟩,rfl⟩
  let input := inputCode n F K data
  let c := optionBitCode (pureSnapshotResult code input)
  change c∈finiteRegisterResult initialTerm.val (step (exprCode code)) statusTerm.val outputTerm.val input
  have hr : Reach (exprCode code) (initialTerm.val input) (cfg input 0 (ret c)) := by
    simpa only [input,c,pureSnapshotResult_inputCode,initialTerm_exact,pathCode] using
      reachDecode_packed code n F K data n [] 0
  obtain ⟨k,hk⟩:=hr
  apply (finiteRegisterResult_exact (terminal_freezes (exprCode code)) _ _).mpr
  refine ⟨k,?_⟩
  rw [hk,outputTerm_exact,statusTerm_exact]
  exact ⟨⟨rfl,by simp [ret]⟩,rfl⟩

theorem pureSnapshotResult_code_recursive (code : Expr) :
    ActualTotalRecursiveIn ∅ (fun input=>optionBitCode (pureSnapshotResult code input)) :=
  recursiveIn_pointwise_eq (machineResult_recursive (exprCode code))
    (fun n=>Part.eq_some_iff.mpr (machineResult_hits_pure code n))

theorem pureSnapshotStatus_recursive (code : Expr) :
    ActualTotalRecursiveIn ∅ (pureSnapshotStatus code) := by
  apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.branchZero
    (pureSnapshotResult_code_recursive code) (ActualTotalRecursiveIn.const 1) ActualTotalRecursiveIn.zero)
  intro n
  cases h : pureSnapshotResult code n <;> simp [pureSnapshotStatus,h,optionBitCode,optionNatCode]

theorem pureSnapshotOutput_recursive (code : Expr) :
    ActualTotalRecursiveIn ∅ (pureSnapshotOutput code) := by
  apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.branchEqConst 2
    (pureSnapshotResult_code_recursive code) (ActualTotalRecursiveIn.const 1) ActualTotalRecursiveIn.zero)
  intro n
  cases h : pureSnapshotResult code n with
  | none => simp [pureSnapshotOutput,h,optionBitCode,optionNatCode]
  | some b => cases b <;> simp [pureSnapshotOutput,h,optionBitCode,optionNatCode]

end InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister.reachDecode_packed
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister.pureSnapshotStatus_recursive
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister.pureSnapshotOutput_recursive

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

/-- The checked operational two-record decoder is a genuine
Turing computation in exactly its original two input records. -/
theorem twoRecordDecoder_recursiveIn_actual (code : Expr) (p q : Baire) :
    Nat.RecursiveIn (rootPairOracleBank p q) (fun n=>(twoRecordPartialDecode code p q n).map Bool.toNat) :=
  twoRecordDecoder_recursiveIn_of_ordinary_snapshot code p q
    (SnapshotRegister.pureSnapshotStatus_recursive code) (SnapshotRegister.pureSnapshotOutput_recursive code)

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.twoRecordDecoder_recursiveIn_actual

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

/-- Omit exactly one forbidden index from the later-letter alphabet. -/
def freeWordGapRank (forbidden a : ℕ) : ℕ := if a<forbidden then a else a-1
def freeWordGapUnrank (forbidden a : ℕ) : ℕ := if a<forbidden then a else a+1

theorem freeWordGapRank_lt {f a : ℕ} (hf : f<64) (ha : a<64) :
    freeWordGapRank f a<63 := by
  unfold freeWordGapRank
  split <;> omega

theorem freeWordGapUnrank_lt {f a : ℕ} (ha : a<63) :
    freeWordGapUnrank f a<64 := by
  unfold freeWordGapUnrank
  split <;> omega

theorem freeWordGapUnrank_ne {f a : ℕ} : freeWordGapUnrank f a≠f := by
  unfold freeWordGapUnrank
  split <;> omega

@[simp] theorem freeWordGapRank_unrank (f a : ℕ) :
    freeWordGapRank f (freeWordGapUnrank f a)=a := by
  unfold freeWordGapRank freeWordGapUnrank
  split
  · rfl
  · split <;> omega

theorem freeWordGapUnrank_rank {f a : ℕ} (h : a≠f) :
    freeWordGapUnrank f (freeWordGapRank f a)=a := by
  unfold freeWordGapRank freeWordGapUnrank
  split
  · rfl
  · split <;> omega

def freeWordRootDigit (d tail : ℕ) : ℕ := 1+d+64*tail
def freeWordTailDigit (d tail : ℕ) : ℕ := 1+d+63*tail

@[simp] theorem freeWordRootDigit_head {d : ℕ} (tail : ℕ) (hd : d<64) :
    (freeWordRootDigit d tail-1)%64=d := by
  unfold freeWordRootDigit
  omega

@[simp] theorem freeWordRootDigit_tail {d : ℕ} (tail : ℕ) (hd : d<64) :
    (freeWordRootDigit d tail-1)/64=tail := by
  unfold freeWordRootDigit
  omega

@[simp] theorem freeWordTailDigit_head {d : ℕ} (tail : ℕ) (hd : d<63) :
    (freeWordTailDigit d tail-1)%63=d := by
  unfold freeWordTailDigit
  omega

@[simp] theorem freeWordTailDigit_tail {d : ℕ} (tail : ℕ) (hd : d<63) :
    (freeWordTailDigit d tail-1)/63=tail := by
  unfold freeWordTailDigit
  omega

theorem freeWordRootDigit_split {n : ℕ} (hn : n≠0) :
    freeWordRootDigit ((n-1)%64) ((n-1)/64)=n := by
  unfold freeWordRootDigit
  omega

theorem freeWordTailDigit_split {n : ℕ} (hn : n≠0) :
    freeWordTailDigit ((n-1)%63) ((n-1)/63)=n := by
  unfold freeWordTailDigit
  omega

def freeWordRebaseTail (forbidden n : ℕ) : ℕ :=
  if n=0 then 0 else freeWordTailDigit (freeWordGapRank forbidden ((n-1)%64)) ((n-1)/64)

def freeWordRebaseRoot (forbidden n : ℕ) : ℕ :=
  if n=0 then 0 else freeWordRootDigit (freeWordGapUnrank forbidden ((n-1)%63)) ((n-1)/63)

@[simp] theorem freeWordRebaseRoot_cancel (f n : ℕ) :
    freeWordRebaseTail f (freeWordRebaseRoot f n)=n := by
  by_cases hn : n=0
  · simp [hn,freeWordRebaseRoot,freeWordRebaseTail]
  · simp only [freeWordRebaseRoot,ite_eq_right hn]
    unfold freeWordRebaseTail
    rw [ite_eq_right (by simp [freeWordRootDigit]),
      freeWordRootDigit_head _ (freeWordGapUnrank_lt (Nat.mod_lt _ (by decide))),
      freeWordRootDigit_tail _ (freeWordGapUnrank_lt (Nat.mod_lt _ (by decide))),
      freeWordGapRank_unrank,freeWordTailDigit_split hn]

theorem freeWordRebaseTail_cancel {f n : ℕ} (hf : f<64)
    (hnf : n≠0→(n-1)%64≠f) :
    freeWordRebaseRoot f (freeWordRebaseTail f n)=n := by
  by_cases hn : n=0
  · simp [hn,freeWordRebaseRoot,freeWordRebaseTail]
  · have hh := freeWordGapRank_lt hf (Nat.mod_lt (n-1) (by decide)) 
    simp only [freeWordRebaseTail,ite_eq_right hn]
    unfold freeWordRebaseRoot
    rw [ite_eq_right (by simp [freeWordTailDigit]),freeWordTailDigit_head _ hh,
      freeWordTailDigit_tail _ hh,freeWordGapUnrank_rank (hnf hn),freeWordRootDigit_split hn]

/-- Genuine generator movement will consume only two leading mixed
radix digits. The remaining integer block is unchanged. -/
def freeWordNumericLeftGenerator (reverse : ℕ→ℕ) (s n : ℕ) : ℕ :=
  if n=0 then freeWordRootDigit s 0
  else if (n-1)%64=reverse s then freeWordRebaseRoot s ((n-1)/64)
  else freeWordRootDigit s (freeWordRebaseTail (reverse s) n)

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.freeWordRebaseRoot_cancel
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.freeWordRebaseTail_cancel

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

def reducedWordDigitAfter (rev : Fin 64→Fin 64) (f : Fin 64) : List (Fin 64)→Prop
  | [] => True
  | s::w => s≠f ∧ reducedWordDigitAfter rev (rev s) w

def encodeReducedTailDigit (rev : Fin 64→Fin 64) (f : Fin 64) : List (Fin 64)→ℕ
  | [] => 0
  | s::w => freeWordTailDigit (freeWordGapRank f s) (encodeReducedTailDigit rev (rev s) w)

def encodeReducedWordDigit (rev : Fin 64→Fin 64) : List (Fin 64)→ℕ
  | [] => 0
  | s::w => freeWordRootDigit s (encodeReducedTailDigit rev (rev s) w)

def decodeReducedTailDigit (rev : Fin 64→Fin 64) (f : Fin 64) (n : ℕ) : List (Fin 64) :=
  if hn : n=0 then []
  else
    let s : Fin 64 := ⟨freeWordGapUnrank f ((n-1)%63),freeWordGapUnrank_lt (Nat.mod_lt _ (by decide))⟩
    s::decodeReducedTailDigit rev (rev s) ((n-1)/63)
termination_by n
decreasing_by omega

def decodeReducedWordDigit (rev : Fin 64→Fin 64) (n : ℕ) : List (Fin 64) :=
  if n=0 then [] else
    let s : Fin 64 := ⟨(n-1)%64,Nat.mod_lt _ (by decide)⟩
    s::decodeReducedTailDigit rev (rev s) ((n-1)/64)

theorem decodeReducedTailDigit_reduced (rev : Fin 64→Fin 64) (f : Fin 64) (n : ℕ) :
    reducedWordDigitAfter rev f (decodeReducedTailDigit rev f n) := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rw [decodeReducedTailDigit]
    split
    · exact trivial
    · rw [reducedWordDigitAfter]
      exact ⟨fun he=>freeWordGapUnrank_ne (congrArg Fin.val he),ih _ (by omega) _⟩

theorem encode_decodeReducedTailDigit (rev : Fin 64→Fin 64) (f : Fin 64) (n : ℕ) :
    encodeReducedTailDigit rev f (decodeReducedTailDigit rev f n)=n := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rw [decodeReducedTailDigit]
    split
    · rename_i h
      simpa [encodeReducedTailDigit] using h.symm
    · rw [encodeReducedTailDigit,ih _ (by omega),freeWordGapRank_unrank,freeWordTailDigit_split ‹n≠0›]

theorem decode_encodeReducedTailDigit (rev : Fin 64→Fin 64) (f : Fin 64) (w : List (Fin 64))
    (hw : reducedWordDigitAfter rev f w) :
    decodeReducedTailDigit rev f (encodeReducedTailDigit rev f w)=w := by
  induction w generalizing f with
  | nil => rw [encodeReducedTailDigit,decodeReducedTailDigit]; simp
  | cons d w ih =>
    obtain ⟨hdf,hw⟩ := hw
    have hd := freeWordGapRank_lt f.isLt d.isLt
    have hn : (d:ℕ)≠(f:ℕ) := fun he=>hdf (Fin.ext he)
    let a := freeWordTailDigit (freeWordGapRank f d) (encodeReducedTailDigit rev (rev d) w)
    let s : Fin 64 := ⟨freeWordGapUnrank f ((a-1)%63),freeWordGapUnrank_lt (Nat.mod_lt _ (by decide))⟩
    have hSame : s=d := Fin.ext (by simp [s,a,freeWordTailDigit_head _ hd,freeWordGapUnrank_rank hn])
    rw [encodeReducedTailDigit,decodeReducedTailDigit,dite_eq_right (by simp [freeWordTailDigit])]
    change s::decodeReducedTailDigit rev (rev s) ((a-1)/63)=d::w
    rw [hSame,show (a-1)/63=encodeReducedTailDigit rev (rev d) w from freeWordTailDigit_tail _ hd,ih _ hw]

def ReducedRootDigitWord (rev : Fin 64→Fin 64) :=
  {w : List (Fin 64) // match w with | []=>True | s::tail=>reducedWordDigitAfter rev (rev s) tail}

theorem decodeReducedWordDigit_reduced (rev : Fin 64→Fin 64) (n : ℕ) :
    match decodeReducedWordDigit rev n with
    | [] => True
    | s::w => reducedWordDigitAfter rev (rev s) w := by
  by_cases hn : n=0
  · simp [decodeReducedWordDigit,hn]
  · simp only [decodeReducedWordDigit,ite_eq_right hn]
    exact decodeReducedTailDigit_reduced _ _ _

theorem encode_decodeReducedWordDigit (rev : Fin 64→Fin 64) (n : ℕ) :
    encodeReducedWordDigit rev (decodeReducedWordDigit rev n)=n := by
  unfold decodeReducedWordDigit
  split
  · rename_i h
    simpa [encodeReducedWordDigit] using h.symm
  · rw [encodeReducedWordDigit,encode_decodeReducedTailDigit,freeWordRootDigit_split ‹n≠0›]

theorem decode_encodeReducedWordDigit (rev : Fin 64→Fin 64) (w : ReducedRootDigitWord rev) :
    decodeReducedWordDigit rev (encodeReducedWordDigit rev w.val)=w.val := by
  rcases w with ⟨_|⟨s,tail⟩,hw⟩
  · simp [decodeReducedWordDigit,encodeReducedWordDigit]
  · let a := freeWordRootDigit s (encodeReducedTailDigit rev (rev s) tail)
    let s' : Fin 64 := ⟨(a-1)%64,Nat.mod_lt _ (by decide)⟩
    have hSame : s'=s := Fin.ext (freeWordRootDigit_head _ s.isLt)
    rw [encodeReducedWordDigit,decodeReducedWordDigit,ite_eq_right (by simp [freeWordRootDigit])]
    change s'::decodeReducedTailDigit rev (rev s') ((a-1)/64)=s::tail
    rw [hSame,show (a-1)/64=encodeReducedTailDigit rev (rev s) tail from freeWordRootDigit_tail _ s.isLt,
      decode_encodeReducedTailDigit rev (rev s) tail hw]

def reducedRootDigitWordEquiv (rev : Fin 64→Fin 64) : ℕ≃ReducedRootDigitWord rev where
  toFun n := ⟨decodeReducedWordDigit rev n,decodeReducedWordDigit_reduced rev n⟩
  invFun w := encodeReducedWordDigit rev w.val
  left_inv := encode_decodeReducedWordDigit rev
  right_inv w := Subtype.ext (decode_encodeReducedWordDigit rev w)

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.reducedRootDigitWordEquiv

open Function
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

theorem freeWordRebaseTail_encode (rev : Fin 64→Fin 64) (f : Fin 64) (w : List (Fin 64)) :
    freeWordRebaseTail f (encodeReducedWordDigit rev w)=encodeReducedTailDigit rev f w := by
  cases w with
  | nil => simp [freeWordRebaseTail,encodeReducedWordDigit,encodeReducedTailDigit]
  | cons d w =>
    simp [freeWordRebaseTail,encodeReducedWordDigit,encodeReducedTailDigit,
      show freeWordRootDigit d (encodeReducedTailDigit rev (rev d) w)≠0 by
        simp [freeWordRootDigit],freeWordRootDigit_head _ d.isLt,freeWordRootDigit_tail _ d.isLt]

theorem freeWordRebaseRoot_encode (rev : Fin 64→Fin 64) (f : Fin 64)
    (w : List (Fin 64)) (hw : reducedWordDigitAfter rev f w) :
    freeWordRebaseRoot f (encodeReducedTailDigit rev f w)=encodeReducedWordDigit rev w := by
  cases w with
  | nil => simp [freeWordRebaseRoot,encodeReducedWordDigit,encodeReducedTailDigit]
  | cons d w =>
    obtain ⟨hdf,_⟩ := hw
    have hne : (d:ℕ)≠(f:ℕ) := fun h=>hdf (Fin.ext h)
    have hd := freeWordGapRank_lt f.isLt d.isLt
    simp only [encodeReducedTailDigit,encodeReducedWordDigit,freeWordRebaseRoot,
      ite_eq_right (show freeWordTailDigit (freeWordGapRank f d)
        (encodeReducedTailDigit rev (rev d) w)≠0 from by simp [freeWordTailDigit]),
      freeWordTailDigit_head _ hd,freeWordTailDigit_tail _ hd,freeWordGapUnrank_rank hne]

def reverseDigitNat (rev : Fin 64→Fin 64) (n : ℕ) : ℕ := (rev ⟨n%64,Nat.mod_lt _ (by decide)⟩).val

@[simp] theorem reverseDigitNat_val (rev : Fin 64→Fin 64) (s : Fin 64) :
    reverseDigitNat rev s=(rev s).val := by
  have h : (⟨s.val%64,Nat.mod_lt _ (by decide)⟩ : Fin 64)=s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
  simp only [reverseDigitNat,h]

def reducedDigitLeft (rev : Fin 64→Fin 64) (s : Fin 64) (w : List (Fin 64)) : List (Fin 64) :=
  if w.head?=some (rev s) then w.tail else s::w

theorem freeWordNumericLeftGenerator_encode (rev : Fin 64→Fin 64) (hrev : Involutive rev)
    (s : Fin 64) (w : ReducedRootDigitWord rev) :
    freeWordNumericLeftGenerator (reverseDigitNat rev) s (encodeReducedWordDigit rev w.val)=
      encodeReducedWordDigit rev (reducedDigitLeft rev s w.val) := by
  rcases w with ⟨_|⟨d,tail⟩,hw⟩
  · simp [freeWordNumericLeftGenerator,encodeReducedWordDigit,reducedDigitLeft,encodeReducedTailDigit]
  · have ht : reducedWordDigitAfter rev (rev d) tail := hw
    have hn : freeWordRootDigit d (encodeReducedTailDigit rev (rev d) tail)≠0 := by simp [freeWordRootDigit]
    unfold freeWordNumericLeftGenerator reducedDigitLeft
    simp only [encodeReducedWordDigit,List.head?_cons,Option.some_inj,ite_eq_right hn,
      freeWordRootDigit_head _ d.isLt,reverseDigitNat_val,freeWordRootDigit_tail _ d.isLt]
    by_cases he : d=rev s
    · subst d
      have hh : rev (rev s)=s := hrev s
      rw [hh] at ht
      simpa [hh,encodeReducedWordDigit] using freeWordRebaseRoot_encode rev s tail ht
    · have he' : d.val≠(rev s).val := fun h=>he (Fin.ext h)
      rw [ite_eq_right he',ite_eq_right he]
      change freeWordRootDigit s (freeWordRebaseTail (rev s).val (encodeReducedWordDigit rev (d::tail)))=
        freeWordRootDigit s (encodeReducedTailDigit rev (rev s) (d::tail))
      rw [freeWordRebaseTail_encode]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.freeWordNumericLeftGenerator_encode

open Function
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
open FreeGroupColumn

def physicalLetterDigits : Letter≃Fin 64 where
  toFun s := ⟨2*s.1.val+s.2.toNat,by
    rcases s with ⟨i,b⟩
    have hi:=i.isLt
    cases b <;> simp <;> omega⟩
  invFun k := (⟨k.val/2,by have hk:=k.isLt; omega⟩, if k.val%2=0 then false else true)
  left_inv := by
    rintro ⟨i,b⟩
    apply Prod.ext
    · apply Fin.ext
      cases b with
      | false => simp
      | true => simp; omega
    · cases b <;> simp
  right_inv k := by
    apply Fin.ext
    change 2*(k.val/2)+(if k.val%2=0 then false else true).toNat=k.val
    split <;> simp <;> omega

def physicalDigitReverse (k : Fin 64) : Fin 64 :=
  physicalLetterDigits (reverseLetter (physicalLetterDigits.symm k))

theorem physicalDigitReverse_involutive : Involutive physicalDigitReverse := by
  intro a
  simp only [physicalDigitReverse,Equiv.symm_apply_apply,reverseLetter_involutive _,Equiv.apply_symm_apply]

theorem physicalReducedPair_iff (a b : Letter) :
    (a.1=b.1→a.2=b.2) ↔ b≠reverseLetter a := by
  rcases a with ⟨a,x⟩
  rcases b with ⟨b,y⟩
  cases x <;> cases y <;> simp [reverseLetter,Prod.mk.injEq,eq_comm]

theorem reducedWordDigits_after_iff (a : Fin 64) (w : List (Fin 64)) :
    FreeGroup.IsReduced (physicalLetterDigits.symm a :: w.map physicalLetterDigits.symm) ↔
      reducedWordDigitAfter physicalDigitReverse (physicalDigitReverse a) w := by
  induction w generalizing a with
  | nil => simp [reducedWordDigitAfter]
  | cons d w ih =>
    rw [List.map_cons,FreeGroup.isReduced_cons_cons,ih d,reducedWordDigitAfter,physicalReducedPair_iff]
    apply and_congr_left'
    unfold physicalDigitReverse
    exact not_congr physicalLetterDigits.symm_apply_eq

theorem reducedRootWordDigits_iff (w : List (Fin 64)) :
    FreeGroup.IsReduced (w.map physicalLetterDigits.symm) ↔
      (match w with | []=>True | s::tail=>reducedWordDigitAfter physicalDigitReverse (physicalDigitReverse s) tail) := by
  cases w with
  | nil => simp
  | cons s w => exact reducedWordDigits_after_iff s w

def physicalFreeGroupDigitWord (g : Γ) : ReducedRootDigitWord physicalDigitReverse :=
  ⟨g.toWord.map physicalLetterDigits,
    (reducedRootWordDigits_iff _).mp (by simpa using (FreeGroup.isReduced_toWord (x:=g)))⟩

def physicalFreeGroupReducedWordEquiv : Γ≃ReducedRootDigitWord physicalDigitReverse where
  toFun := physicalFreeGroupDigitWord
  invFun w := FreeGroup.mk (w.val.map physicalLetterDigits.symm)
  left_inv g := by
    change FreeGroup.mk ((g.toWord.map physicalLetterDigits).map physicalLetterDigits.symm)=g
    simpa only [List.map_map,Equiv.symm_comp_self,List.map_id] using (FreeGroup.mk_toWord (x:=g))
  right_inv w := by
    apply Subtype.ext
    have hR := (reducedRootWordDigits_iff w.val).mpr w.property
    have hword : (FreeGroup.mk (w.val.map physicalLetterDigits.symm)).toWord =
        w.val.map physicalLetterDigits.symm := hR.reduce_eq
    change ((FreeGroup.mk (w.val.map physicalLetterDigits.symm)).toWord.map physicalLetterDigits)=w.val
    rw [hword,List.map_map,Equiv.self_comp_symm,List.map_id]

def physicalFreeGroupNumericEquiv : ℕ≃Γ :=
  (reducedRootDigitWordEquiv physicalDigitReverse).trans physicalFreeGroupReducedWordEquiv.symm

theorem physicalFreeGroupDigitWord_move (s : Letter) (g : Γ) :
    (physicalFreeGroupDigitWord (move s g)).val =
      reducedDigitLeft physicalDigitReverse (physicalLetterDigits s) (physicalFreeGroupDigitWord g).val := by
  change (move s g).toWord.map physicalLetterDigits=
    (if (g.toWord.map physicalLetterDigits).head?=some (physicalDigitReverse (physicalLetterDigits s))
      then (g.toWord.map physicalLetterDigits).tail else physicalLetterDigits s::g.toWord.map physicalLetterDigits)
  have he : (g.toWord.map physicalLetterDigits).head?=some (physicalDigitReverse (physicalLetterDigits s)) ↔
      isParentStep g s := by
    unfold isParentStep physicalDigitReverse
    rw [Equiv.symm_apply_apply,List.head?_map]
    change Option.map (⇑physicalLetterDigits) g.toWord.head? =
      Option.map (⇑physicalLetterDigits) (some (reverseLetter s)) ↔ _
    exact Option.map_injective physicalLetterDigits.injective |>.eq_iff
  rw [reducedWord_move]
  by_cases h : isParentStep g s
  · rw [ite_eq_left h,ite_eq_left (he.mpr h)]
    cases g.toWord <;> rfl
  · rw [ite_eq_right h,ite_eq_right (he.not.mpr h),List.map_cons]

theorem physicalFreeGroupNumeric_move (s : Letter) (n : ℕ) :
    move s (physicalFreeGroupNumericEquiv n)=physicalFreeGroupNumericEquiv
      (freeWordNumericLeftGenerator (reverseDigitNat physicalDigitReverse) (physicalLetterDigits s) n) := by
  let g := physicalFreeGroupNumericEquiv n
  have hcode : encodeReducedWordDigit physicalDigitReverse (physicalFreeGroupDigitWord g).val=n :=
    physicalFreeGroupNumericEquiv.symm_apply_apply n
  apply physicalFreeGroupNumericEquiv.symm.injective
  rw [physicalFreeGroupNumericEquiv.symm_apply_apply]
  change encodeReducedWordDigit physicalDigitReverse (physicalFreeGroupDigitWord (move s g)).val=_
  rw [physicalFreeGroupDigitWord_move,←freeWordNumericLeftGenerator_encode physicalDigitReverse
    physicalDigitReverse_involutive (physicalLetterDigits s) (physicalFreeGroupDigitWord g),hcode]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalFreeGroupNumeric_move

open Function
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
open FreeGroupColumn

def encodedPhysicalRowSucc (i : ℕ) : ℕ :=
  if i%2=0 then i+2 else i-2

theorem encodedPhysicalRowSucc_exact (k : ℤ) :
    encodedPhysicalRowSucc (Equiv.intEquivNat k)=Equiv.intEquivNat (k+1) := by
  have h₁ (n : ℕ) : Equiv.intEquivNat (.ofNat n)=2*n := rfl
  have h₂ (n : ℕ) : Equiv.intEquivNat (.negSucc n)=2*n+1 := by
    simp [Equiv.intEquivNat,Equiv.intEquivNatSumNat]
  cases k with
  | ofNat n =>
    have he : (Int.ofNat n)+1=Int.ofNat (n+1) := rfl
    rw [he,h₁,h₁]
    simp [encodedPhysicalRowSucc]
    omega
  | negSucc n =>
    cases n with
    | zero => decide
    | succ n =>
      have he : Int.negSucc (n+1)+1=Int.negSucc n := by omega
      rw [he,h₂,h₂]
      simp [encodedPhysicalRowSucc]
      omega

/-- The literal coordinate enumeration, with arithmetic row encoding
and the reduced mixed-radix group encoding above. -/
def physicalArithmeticAddress : ℕ≃ℤ×Γ :=
  Nat.pairEquiv.symm.trans (Equiv.intEquivNat.symm.prodCongr physicalFreeGroupNumericEquiv)

def encodedPhysicalChild (s : Letter) (n : ℕ) : ℕ :=
  Nat.pair (encodedPhysicalRowSucc n.unpair.1)
    (freeWordNumericLeftGenerator (reverseDigitNat physicalDigitReverse) (physicalLetterDigits s) n.unpair.2)

theorem physicalArithmeticAddress_child (s : Letter) (n : ℕ) :
    physicalArithmeticAddress (encodedPhysicalChild s n) =
      ((physicalArithmeticAddress n).1+1,move s (physicalArithmeticAddress n).2) := by
  apply Prod.ext
  · change Equiv.intEquivNat.symm ((encodedPhysicalChild s n).unpair.1)=
      Equiv.intEquivNat.symm n.unpair.1 + 1
    have hn := encodedPhysicalRowSucc_exact (Equiv.intEquivNat.symm n.unpair.1)
    rw [Equiv.apply_symm_apply] at hn
    rw [encodedPhysicalChild,Nat.unpair_pair,hn,Equiv.symm_apply_apply]
  · change physicalFreeGroupNumericEquiv ((encodedPhysicalChild s n).unpair.2)=
      move s (physicalFreeGroupNumericEquiv n.unpair.2)
    rw [encodedPhysicalChild,Nat.unpair_pair,physicalFreeGroupNumeric_move]

theorem physicalArithmetic_child_value (s : Letter) (x : InvariantsUniversality.JPCube.Cantor) (n : ℕ) :
    physicalFreeGroupChild physicalArithmeticAddress s x n=x (encodedPhysicalChild s n) := by
  cases h : physicalArithmeticAddress n with
  | mk k g =>
    have hn : n=physicalArithmeticAddress.symm (k,g) :=
      physicalArithmeticAddress.injective (h.trans (physicalArithmeticAddress.apply_symm_apply _).symm)
    have hi : encodedPhysicalChild s n=physicalArithmeticAddress.symm (k+1,move s g) := by
      apply physicalArithmeticAddress.injective
      rw [physicalArithmeticAddress_child,h,Equiv.apply_symm_apply]
    rw [hi]
    conv_lhs => rw [hn]
    exact physicalFreeGroupChild_value physicalArithmeticAddress s x k g

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalArithmetic_child_value

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
namespace ActualTotalRecursiveIn
variable {O : Set (ℕ→.ℕ)}

theorem gapRank (f : ℕ) : ActualTotalRecursiveIn O (freeWordGapRank f) := by
  apply recursiveIn_pointwise_eq (branchZero (lessThan id (const f)) pred id)
  intro n
  unfold freeWordGapRank
  by_cases h : n<f <;> simp [h,Nat.pred_eq_sub_one]

theorem gapUnrank (f : ℕ) : ActualTotalRecursiveIn O (freeWordGapUnrank f) := by
  apply recursiveIn_pointwise_eq (branchZero (lessThan id (const f)) succ id)
  intro n
  unfold freeWordGapUnrank
  by_cases h : n<f <;> simp [h,Nat.succ_eq_add_one]

theorem radixDigit {f g : ℕ→ℕ} (a : ℕ)
    (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>1+f n+a*g n) :=
  sum (sum (const 1) hf) (comp (mulConst a) hg)

theorem radixRebaseTail (forbidden : ℕ) : ActualTotalRecursiveIn O (freeWordRebaseTail forbidden) :=
  branchZero id zero (radixDigit 63
    (comp (gapRank forbidden) (comp (modConst (show 0<64 by decide)) pred))
    (comp (divideConst (show 0<64 by decide)) pred))

theorem radixRebaseRoot (forbidden : ℕ) : ActualTotalRecursiveIn O (freeWordRebaseRoot forbidden) :=
  branchZero id zero (radixDigit 64
    (comp (gapUnrank forbidden) (comp (modConst (show 0<63 by decide)) pred))
    (comp (divideConst (show 0<63 by decide)) pred))

theorem freeWordNumericLeftGenerator_recursive (reverse : ℕ→ℕ) (s : ℕ) :
    ActualTotalRecursiveIn O (freeWordNumericLeftGenerator reverse s) :=
  branchZero id (const (freeWordRootDigit s 0)) (branchEqConst (reverse s)
    (comp (modConst (show 0<64 by decide)) pred)
    (comp (radixRebaseRoot s) (comp (divideConst (show 0<64 by decide)) pred))
    (radixDigit 64 (const s) (radixRebaseTail (reverse s))))

theorem encodedPhysicalRowSucc_recursive : ActualTotalRecursiveIn O encodedPhysicalRowSucc :=
  branchZero (modConst (show 0<2 by decide)) (sum id (const 2)) (diff id (const 2))

end ActualTotalRecursiveIn
open FreeGroupColumn

theorem encodedPhysicalChild_recursive {O : Set (ℕ→.ℕ)} (s : Letter) :
    ActualTotalRecursiveIn O (encodedPhysicalChild s) :=
  ActualTotalRecursiveIn.pair
    (ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.encodedPhysicalRowSucc_recursive
      ActualTotalRecursiveIn.left)
    (ActualTotalRecursiveIn.comp
      (ActualTotalRecursiveIn.freeWordNumericLeftGenerator_recursive (reverseDigitNat physicalDigitReverse)
        (physicalLetterDigits s)) ActualTotalRecursiveIn.right)

/-- Any genuine arithmetically indexed permutation has a genuine
numerical recursive inverse: least search tests the actual collision,
not a cardinal bijection or a non-effective witness. -/
theorem actualTotalRecursiveIn_inverse {O : Set (ℕ→.ℕ)} (e : Equiv.Perm ℕ)
    (he : ActualTotalRecursiveIn O e) : ActualTotalRecursiveIn O e.symm := by
  let status (p : ℕ) := (e p.unpair.2-p.unpair.1)+(p.unpair.1-e p.unpair.2)
  let output (p : ℕ) := p.unpair.2
  let H := ActualTotalRecursiveIn.comp he ActualTotalRecursiveIn.right
  have ht : ActualTotalRecursiveIn O status :=
    ActualTotalRecursiveIn.sum (ActualTotalRecursiveIn.diff H ActualTotalRecursiveIn.left)
      (ActualTotalRecursiveIn.diff ActualTotalRecursiveIn.left H)
  have hE (n k : ℕ) : status (Nat.pair n k)=0 ↔ e k=n := by
    simp only [status,Nat.unpair_pair]
    omega
  have hUnique (n t u : ℕ) (ht : status (Nat.pair n t)=0) (hu : status (Nat.pair n u)=0) :
      output (Nat.pair n t)=output (Nat.pair n u) := by
    simp only [output,Nat.unpair_pair]
    exact e.injective (((hE n t).mp ht).trans ((hE n u).mp hu).symm)
  apply recursiveIn_pointwise_eq (relativeLeastSuccess_recursiveIn ht ActualTotalRecursiveIn.right)
  intro n
  apply Part.eq_some_iff.mpr
  exact (relativeLeastSuccess_mem_iff hUnique _ _).mpr ⟨e.symm n,(hE _ _).mpr (e.apply_symm_apply _),by
    simp [output]⟩

theorem physicalArithmeticAddress_bitPerm_recursive {O : Set (ℕ→.ℕ)} (s : Letter) :
    let e := physicalAddressReindex physicalArithmeticAddress
      (physicalRowAddress.trans (physicalColumnAddress (physicalLetterGenerator s)))
    ActualTotalRecursiveIn O e ∧ ActualTotalRecursiveIn O e.symm := by
  intro e
  have he : (e : ℕ→ℕ)=encodedPhysicalChild s := by
    funext n
    apply physicalArithmeticAddress.injective
    rw [physicalArithmeticAddress_child]
    simp [e,physicalAddressReindex,physicalColumnAddress,physicalRowAddress,move,signed,
      physicalLetterGenerator,Equiv.prodCongr_apply,Prod.map]
  exact ⟨he.symm ▸ encodedPhysicalChild_recursive s,
    actualTotalRecursiveIn_inverse e (he.symm ▸ encodedPhysicalChild_recursive s)⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalArithmeticAddress_bitPerm_recursive


open InvariantsUniversality.JPCube (Cantor)
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
open FreeGroupColumn

def physicalTapeOracle (x : Cantor) : ℕ→.ℕ := fun i=>Part.some (x i).toNat

theorem physicalArithmeticShift_mutual_reducibility (s : Letter) (x : Cantor) :
    Nat.RecursiveIn ({physicalTapeOracle x} : Set (ℕ→.ℕ))
      (physicalTapeOracle (physicalFreeGroupChild physicalArithmeticAddress s x)) ∧
    Nat.RecursiveIn ({physicalTapeOracle (physicalFreeGroupChild physicalArithmeticAddress s x)} : Set (ℕ→.ℕ))
      (physicalTapeOracle x) := by
  let e := physicalAddressReindex physicalArithmeticAddress
    (physicalRowAddress.trans (physicalColumnAddress (physicalLetterGenerator s)))
  let y := physicalFreeGroupChild physicalArithmeticAddress s x
  have h (n : ℕ) : y n=x (e n) := rfl
  constructor
  · let O : Set (ℕ→.ℕ) := {physicalTapeOracle x}
    have hx : ActualTotalRecursiveIn O (fun n=>(x n).toNat) := Nat.RecursiveIn.oracle _ rfl
    have he : ActualTotalRecursiveIn O e := (physicalArithmeticAddress_bitPerm_recursive s).1
    exact recursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp hx he)
      (fun n=>congrArg (fun b : Bool=>Part.some b.toNat) (h n).symm)
  · let O : Set (ℕ→.ℕ) := {physicalTapeOracle y}
    have hy : ActualTotalRecursiveIn O (fun n=>(y n).toNat) := Nat.RecursiveIn.oracle _ rfl
    have he : ActualTotalRecursiveIn O e.symm := (physicalArithmeticAddress_bitPerm_recursive s).2
    apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp hy he)
    intro n
    change Part.some (y (e.symm n)).toNat=Part.some (x n).toNat
    rw [h,Equiv.apply_symm_apply]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalArithmeticShift_mutual_reducibility


open Set MeasureTheory
open scoped Classical
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter4.Eggleston
 (cantorXorShift cantorBitXor measurable_cantorXorShift)

abbrev PhysicalRowMask := ℤ→Bool

def physicalRowMaskTape (e : ℕ≃ℤ×PhysicalColumnGroup) (c : PhysicalRowMask) : Cantor :=
  fun n=>c (e n).1

def physicalRosterMask (e : ℕ≃ℤ×PhysicalColumnGroup) (c : PhysicalRowMask) : Cantor→Cantor :=
  cantorXorShift (physicalRowMaskTape e c)

def physicalRosterMaskShift (c : PhysicalRowMask) : PhysicalRowMask := fun k=>c (k+1)
def physicalRosterMaskBit (c : PhysicalRowMask) (n : ℕ) : Bool := c n
def physicalRosterInitialMask (b : Cantor) : PhysicalRowMask :=
  fun k=>if 0≤k then b k.toNat else false

theorem physicalRosterMask_preserves (e : ℕ≃ℤ×PhysicalColumnGroup) (c : PhysicalRowMask) :
    MeasurePreserving (physicalRosterMask e c) fairHaar fairHaar :=
  ⟨measurable_cantorXorShift _,InvariantsUniversality.JPCube.fairHaar_translate _⟩

theorem physicalRosterMask_correct (e : ℕ≃ℤ×PhysicalColumnGroup) (s : PhysicalLetter)
    (x : Cantor) (c : PhysicalRowMask) :
    physicalFreeGroupChild e s (physicalRosterMask e c x)=
      physicalRosterMask e (physicalRosterMaskShift c) (physicalFreeGroupChild e s x) := by
  funext i
  cases he : e i with
  | mk k g =>
    have hi : i=e.symm (k,g) := e.injective (he.trans (e.apply_symm_apply _).symm)
    subst i
    rw [physicalFreeGroupChild_value]
    simp [physicalRosterMask,physicalRowMaskTape,physicalRosterMaskShift,
      cantorXorShift,physicalFreeGroupChild_value]

theorem physicalRosterMaskBit_shift (c : PhysicalRowMask) (n : ℕ) :
    physicalRosterMaskBit (physicalRosterMaskShift c) n=physicalRosterMaskBit c (n+1) := by
  simp [physicalRosterMaskBit,physicalRosterMaskShift]

theorem physicalRosterInitialMask_bits (b : Cantor) (n : ℕ) :
    physicalRosterMaskBit (physicalRosterInitialMask b) n=b n := by
  simp [physicalRosterMaskBit,physicalRosterInitialMask]

theorem physicalRosterInitialMask_negative (b : Cantor) {k : ℤ} (hk : k<0) :
    physicalRosterInitialMask b k=false := by
  simp [physicalRosterInitialMask,not_le_of_gt hk]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalRosterMask_correct
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalRosterMask_preserves

open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter4.Eggleston (cantorXorShift cantorBitXor)
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

def arithmeticMaskDigit (b : Cantor) (n : ℕ) : Bool :=
  if n.unpair.1%2=0 then b (n.unpair.1/2) else false

theorem arithmeticMaskDigit_exact (b : Cantor) (n : ℕ) :
    arithmeticMaskDigit b n=physicalRowMaskTape physicalArithmeticAddress (physicalRosterInitialMask b) n := by
  let k := (physicalArithmeticAddress n).1
  have hk : Equiv.intEquivNat k=n.unpair.1 := Equiv.apply_symm_apply _ _
  change arithmeticMaskDigit b n=physicalRosterInitialMask b k
  unfold arithmeticMaskDigit
  rw [←hk]
  cases k with
  | ofNat k =>
    rw [show Equiv.intEquivNat (.ofNat k)=2*k from rfl]
    simp [physicalRosterInitialMask]
  | negSucc k =>
    rw [show Equiv.intEquivNat (.negSucc k)=2*k+1 from rfl]
    simp [physicalRosterInitialMask]

theorem physicalRosterMask_selfInverse (e : ℕ≃ℤ×PhysicalColumnGroup) (c : PhysicalRowMask)
    (x : Cantor) : physicalRosterMask e c (physicalRosterMask e c x)=x := by
  funext n
  change cantorBitXor (physicalRowMaskTape e c n) (cantorBitXor (physicalRowMaskTape e c n) (x n))=x n
  cases physicalRowMaskTape e c n <;> cases x n <;> rfl

def physicalTwoTapeOracleBank (b x : Cantor) : Set (ℕ→.ℕ) :=
  {physicalTapeOracle b,physicalTapeOracle x}

theorem physicalArithmeticMask_relative_actual (b x : Cantor) :
    Nat.RecursiveIn (physicalTwoTapeOracleBank b x)
      (physicalTapeOracle (physicalRosterMask physicalArithmeticAddress (physicalRosterInitialMask b) x)) := by
  let O := physicalTwoTapeOracleBank b x
  have hb : ActualTotalRecursiveIn O (fun n=>(b n).toNat) :=
    Nat.RecursiveIn.oracle _ (show physicalTapeOracle b∈O from Or.inl rfl)
  have hx : ActualTotalRecursiveIn O (fun n=>(x n).toNat) :=
    Nat.RecursiveIn.oracle _ (show physicalTapeOracle x∈O from Or.inr rfl)
  have hm : ActualTotalRecursiveIn O (fun n=>(arithmeticMaskDigit b n).toNat) := by
    apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.branchZero
      (ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.modConst (show 0<2 by decide))
        ActualTotalRecursiveIn.left)
      (ActualTotalRecursiveIn.comp hb
        (ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.divideConst (show 0<2 by decide))
          ActualTotalRecursiveIn.left))
      ActualTotalRecursiveIn.zero)
    intro n
    by_cases h : n.unpair.1%2=0 <;> simp [arithmeticMaskDigit,h]
  apply recursiveIn_pointwise_eq
    (ActualTotalRecursiveIn.branchZero hm hx (ActualTotalRecursiveIn.diff (ActualTotalRecursiveIn.const 1) hx))
  intro n
  have hM (n : ℕ) : (physicalRosterMask physicalArithmeticAddress (physicalRosterInitialMask b) x) n=
      cantorBitXor (arithmeticMaskDigit b n) (x n) := by
    rw [arithmeticMaskDigit_exact]
    rfl
  change Part.some (if (arithmeticMaskDigit b n).toNat=0 then (x n).toNat else 1-(x n).toNat) =
    Part.some ((physicalRosterMask physicalArithmeticAddress (physicalRosterInitialMask b) x) n).toNat
  rw [hM]
  cases arithmeticMaskDigit b n <;> cases x n <;> rfl

theorem physicalArithmeticMask_mutual_reducibility (b x : Cantor)
    : let z := physicalRosterMask physicalArithmeticAddress (physicalRosterInitialMask b) x
      Nat.RecursiveIn (physicalTwoTapeOracleBank b x) (physicalTapeOracle z) ∧
      Nat.RecursiveIn (physicalTwoTapeOracleBank b z) (physicalTapeOracle x) := by
  intro z
  constructor
  · exact physicalArithmeticMask_relative_actual b x
  · have h := physicalArithmeticMask_relative_actual b z
    change Nat.RecursiveIn (physicalTwoTapeOracleBank b z)
      (physicalTapeOracle (physicalRosterMask physicalArithmeticAddress (physicalRosterInitialMask b)
        (physicalRosterMask physicalArithmeticAddress (physicalRosterInitialMask b) x))) at h
    rwa [physicalRosterMask_selfInverse] at h

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalArithmeticMask_mutual_reducibility

open InvariantsUniversality.JPCube (Cantor)
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
open FreeGroupColumn

def physicalInterleaveTape (b x : Cantor) (n : ℕ) : Bool :=
  if n%2=0 then b (n/2) else x (n/2)

def physicalTapeReducesTo (x y : Cantor) : Prop :=
  Nat.RecursiveIn ({physicalTapeOracle y} : Set (ℕ→.ℕ)) (physicalTapeOracle x)

private theorem physicalRecursiveIn_subst {O Q : Set (ℕ→.ℕ)} {f : ℕ→.ℕ}
    (h : Nat.RecursiveIn O f) (hq : ∀ g∈O,Nat.RecursiveIn Q g) :
    Nat.RecursiveIn Q f := by
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle g hg => exact hq g hg
  | pair _ _ ihf ihg => exact .pair ihf ihg
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | prec _ _ ihf ihg => exact .prec ihf ihg
  | rfind _ ih => exact .rfind ih

theorem physicalInterleaveTape_left_reduces (b x : Cantor) :
    physicalTapeReducesTo b (physicalInterleaveTape b x) := by
  let O : Set (ℕ→.ℕ) := {physicalTapeOracle (physicalInterleaveTape b x)}
  have ht : ActualTotalRecursiveIn O (fun n=>(physicalInterleaveTape b x n).toNat) :=
    Nat.RecursiveIn.oracle _ rfl
  apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp ht (ActualTotalRecursiveIn.mulConst 2))
  intro n
  have hm : (2*n)%2=0 := by omega
  have hd : (2*n)/2=n := by omega
  simp [physicalTapeOracle,physicalInterleaveTape,hm,hd]

theorem physicalInterleaveTape_right_reduces (b x : Cantor) :
    physicalTapeReducesTo x (physicalInterleaveTape b x) := by
  let O : Set (ℕ→.ℕ) := {physicalTapeOracle (physicalInterleaveTape b x)}
  have ht : ActualTotalRecursiveIn O (fun n=>(physicalInterleaveTape b x n).toNat) :=
    Nat.RecursiveIn.oracle _ rfl
  have hs : ActualTotalRecursiveIn O (fun n=>2*n+1) :=
    ActualTotalRecursiveIn.sum (ActualTotalRecursiveIn.mulConst 2) (ActualTotalRecursiveIn.const 1)
  apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp ht hs)
  intro n
  have hd : (2*n+1)/2=n := by omega
  simp [physicalTapeOracle,physicalInterleaveTape,hd]

theorem physicalInterleaveTape_least {b x y : Cantor}
    (hb : physicalTapeReducesTo b y) (hx : physicalTapeReducesTo x y) :
    physicalTapeReducesTo (physicalInterleaveTape b x) y := by
  let O : Set (ℕ→.ℕ) := {physicalTapeOracle y}
  have hb' : ActualTotalRecursiveIn O (fun n=>(b n).toNat) := hb
  have hx' : ActualTotalRecursiveIn O (fun n=>(x n).toNat) := hx
  have hD : ActualTotalRecursiveIn O (fun n=>n/2) := ActualTotalRecursiveIn.divideConst (by decide)
  apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.branchZero
    (ActualTotalRecursiveIn.modConst (show 0<2 by decide))
    (ActualTotalRecursiveIn.comp hb' hD) (ActualTotalRecursiveIn.comp hx' hD))
  intro n
  by_cases h : n%2=0 <;> simp [physicalTapeOracle,physicalInterleaveTape,h]

theorem physicalInterleaveTape_fixedBase_mono {b x y : Cantor} (h : physicalTapeReducesTo x y) :
    physicalTapeReducesTo (physicalInterleaveTape b x) (physicalInterleaveTape b y) := by
  apply physicalInterleaveTape_least (physicalInterleaveTape_left_reduces _ _)
  apply physicalRecursiveIn_subst h
  intro g hg
  have he : g=physicalTapeOracle y := hg
  rw [he]
  exact physicalInterleaveTape_right_reduces _ _

/-- The literal printed same-degree facts on a single binary join
oracle, for the physical row/column shift and fixed-b mask. -/
theorem physicalArithmeticShift_join_sameTuring (b x : Cantor) (s : Letter) :
    let y := physicalFreeGroupChild physicalArithmeticAddress s x
    physicalTapeReducesTo (physicalInterleaveTape b y) (physicalInterleaveTape b x) ∧
      physicalTapeReducesTo (physicalInterleaveTape b x) (physicalInterleaveTape b y) :=
  ⟨physicalInterleaveTape_fixedBase_mono (physicalArithmeticShift_mutual_reducibility s x).1,
    physicalInterleaveTape_fixedBase_mono (physicalArithmeticShift_mutual_reducibility s x).2⟩

private theorem physicalTwoTape_reducesFromJoin {b x y : Cantor}
    (h : Nat.RecursiveIn (physicalTwoTapeOracleBank b x) (physicalTapeOracle y)) :
    physicalTapeReducesTo y (physicalInterleaveTape b x) := by
  apply physicalRecursiveIn_subst h
  intro g hg
  rcases (show g=physicalTapeOracle b ∨ g=physicalTapeOracle x from hg) with hb|hx
  · rw [hb]
    exact physicalInterleaveTape_left_reduces _ _
  · rw [hx]
    exact physicalInterleaveTape_right_reduces _ _

theorem physicalArithmeticMask_join_sameTuring (b x : Cantor) :
    let y := physicalRosterMask physicalArithmeticAddress (physicalRosterInitialMask b) x
    physicalTapeReducesTo (physicalInterleaveTape b y) (physicalInterleaveTape b x) ∧
      physicalTapeReducesTo (physicalInterleaveTape b x) (physicalInterleaveTape b y) :=
  ⟨physicalInterleaveTape_least (physicalInterleaveTape_left_reduces _ _)
      (physicalTwoTape_reducesFromJoin (physicalArithmeticMask_mutual_reducibility b x).1),
    physicalInterleaveTape_least (physicalInterleaveTape_left_reduces _ _)
      (physicalTwoTape_reducesFromJoin (physicalArithmeticMask_mutual_reducibility b x).2)⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalArithmeticShift_join_sameTuring
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.physicalArithmeticMask_join_sameTuring

end ActualOperationalAndArithmetic

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.ClosedLocalRead
/-- A finite adaptive calculation, accessing the two reals only by
explicit natural addresses. Each positively evaluated node is replayable
on any sufficiently long pair of prefixes. -/
inductive Read (A : Type) where
  | pure : A → Read A
  | input : ℕ → (ℕ → Read A) → Read A
  | witness : ℕ → (ℕ → Read A) → Read A

def Read.eval {A : Type} (x z : Baire) : Read A → A
  | .pure a => a
  | .input i f => (f (x i)).eval x z
  | .witness i f => (f (z i)).eval x z

def Read.bind {A B : Type} (r : Read A) (f : A → Read B) : Read B :=
  match r with
  | .pure a => f a
  | .input i g => .input i (fun j => (g j).bind f)
  | .witness i g => .witness i (fun j => (g j).bind f)

@[simp] theorem Read.eval_bind {A B : Type} (x z : Baire) (r : Read A) (f : A → Read B) :
    (r.bind f).eval x z=(f (r.eval x z)).eval x z := by
  induction r with
  | pure a => rfl
  | input i g ih => exact ih (x i)
  | witness i g ih => exact ih (z i)

end InvariantsUniversality.CompactIncompatibility.TreeLower.ClosedLocalRead

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleRegister
open Set Filter Topology
theorem continuous_discrete_dispatch {Z Y I : Type*}
    [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace I] [DiscreteTopology I]
    {k : Z → I} (hk : Continuous k) {f : I → Z → Y} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun z => f (k z) z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hNear : ∀ᶠ w in 𝓝 z, k w = k z :=
    hk.continuousAt ((isOpen_discrete {k z}).mem_nhds (mem_singleton _))
  exact ((hf (k z)).continuousAt.tendsto).congr' (hNear.mono fun w hw => by change f (k z) w = f (k w) w; rw [hw])

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleRegister

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function ClosedLocalRead
open scoped Classical
def boundedSearchRead (f : ℕ → Read (Option ℕ)) : ℕ → ℕ → Read (Option ℕ)
  | 0,_ => .pure none
  | N+1,i => (f i).bind fun r =>
    match r with
    | none => .pure none
    | some 0 => .pure (some i)
    | some (_+1) => boundedSearchRead f N (i+1)

theorem boundedSearchRead_exact (f : ℕ → Read (Option ℕ)) (N i : ℕ) (x z : Baire) :
    (boundedSearchRead f N i).eval x z =
      boundedSearch (fun j => (f j).eval x z) N i := by
  induction N generalizing i with
  | zero => rfl
  | succ N ih =>
    rw [boundedSearchRead,Read.eval_bind,boundedSearch]
    rcases (f i).eval x z with (_ | _ | k)
    · rfl
    · rfl
    · exact ih (i+1)

def evalRead (oracle : ℕ → Read ℕ) : ℕ → Expr → ℕ → Read (Option ℕ)
  | 0,_,_ => .pure none
  | F+1,c,i =>
    match c with
    | .zero => .pure (some 0)
    | .succ => .pure (some (i+1))
    | .left => .pure (some (Nat.unpair i).1)
    | .right => .pure (some (Nat.unpair i).2)
    | .oracle => (oracle i).bind (fun n => .pure (some n))
    | .pair a b => (evalRead oracle F a i).bind fun r =>
      match r with
      | none => .pure none
      | some m => (evalRead oracle F b i).bind fun s => .pure (s.map (Nat.pair m))
    | .comp a b => (evalRead oracle F b i).bind fun r =>
      match r with | none => .pure none | some y => evalRead oracle F a y
    | .prim a b =>
      let (x,n) := Nat.unpair i
      match n with
      | 0 => evalRead oracle F a x
      | n+1 => (evalRead oracle F (.prim a b) (Nat.pair x n)).bind fun r =>
        match r with
        | none => .pure none
        | some y => evalRead oracle F b (Nat.pair x (Nat.pair n y))
    | .mu a => boundedSearchRead (fun n => evalRead oracle F a (Nat.pair i n)) (F+1) 0

theorem evalRead_exact (oracle : ℕ → Read ℕ) (x z : Baire) (F : ℕ) :
    ∀ c i, (evalRead oracle F c i).eval x z = evalFuel (fun j => (oracle j).eval x z) F c i := by
  induction F with
  | zero => exact fun _ _ => rfl
  | succ F ih =>
    intro c i
    cases c with
    | zero | succ | left | right => rfl
    | oracle => rw [evalRead,Read.eval_bind]; rfl
    | pair a b =>
      rw [evalRead,evalFuel,Read.eval_bind,ih]
      cases evalFuel (fun j => (oracle j).eval x z) F a i with
      | none => rfl
      | some y =>
        rw [Read.eval_bind,ih]
        cases evalFuel (fun j => (oracle j).eval x z) F b i <;> rfl
    | comp a b =>
      rw [evalRead,evalFuel,Read.eval_bind,ih]
      cases evalFuel (fun j => (oracle j).eval x z) F b i with
      | none => rfl
      | some y => exact ih a y
    | prim a b =>
      simp only [evalRead,evalFuel]
      rcases Nat.unpair i with ⟨a',_ | k⟩
      · exact ih a a'
      · dsimp only
        rw [Read.eval_bind,ih]
        cases evalFuel (fun j => (oracle j).eval x z) F (.prim a b) (Nat.pair a' k) with
        | none => rfl
        | some y => exact ih b _
    | mu a =>
      rw [evalRead,evalFuel,boundedSearchRead_exact]
      simp only [ih]

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function

def codeWord : Expr → List ℕ
  | .zero => [0]
  | .succ => [1]
  | .left => [2]
  | .right => [3]
  | .oracle => [4]
  | .pair a b => 5 :: (codeWord a ++ codeWord b)
  | .comp a b => 6 :: (codeWord a ++ codeWord b)
  | .prim a b => 7 :: (codeWord a ++ codeWord b)
  | .mu a => 8 :: codeWord a

def codeHeight : Expr → ℕ
  | .zero | .succ | .left | .right | .oracle => 1
  | .pair a b | .comp a b | .prim a b => max (codeHeight a) (codeHeight b)+1
  | .mu a => codeHeight a+1

theorem codeHeight_pos (c : Expr) : 0<codeHeight c := by cases c <;> simp [codeHeight]

theorem codeHeight_le_length (c : Expr) : codeHeight c≤(codeWord c).length := by
  induction c <;> simp only [codeHeight,codeWord,List.length_cons,List.length_nil,List.length_append]
  all_goals omega

def parse : ℕ → List ℕ → Option (Expr×List ℕ)
  | 0,_ | _,[] => none
  | N+1,k::xs =>
    let binary (f : Expr→Expr→Expr) :=
      (parse N xs).bind fun (a,ys) =>
        (parse N ys).map fun (b,zs) => (f a b,zs)
    match k with
    | 0 => some (.zero,xs)
    | 1 => some (.succ,xs)
    | 2 => some (.left,xs)
    | 3 => some (.right,xs)
    | 4 => some (.oracle,xs)
    | 5 => binary .pair
    | 6 => binary .comp
    | 7 => binary .prim
    | 8 => (parse N xs).map fun (a,ys) => (.mu a,ys)
    | _ => none

theorem parse_codeWord (c : Expr) (suffix : List ℕ) (N : ℕ) (h : codeHeight c≤N) :
    parse N (codeWord c ++ suffix)=some (c,suffix) := by
  induction c generalizing suffix N with
  | zero | succ | left | right | oracle =>
    cases N with
    | zero => simp [codeHeight] at h
    | succ N => rfl
  | pair a b iha ihb | comp a b iha ihb | prim a b iha ihb =>
    cases N with
    | zero => simp [codeHeight] at h
    | succ N =>
      have hA : codeHeight a≤N := by simp only [codeHeight] at h; omega
      have hB : codeHeight b≤N := by simp only [codeHeight] at h; omega
      simp only [codeWord,List.cons_append,List.append_assoc,parse,
        iha (codeWord b++suffix) N hA]
      change (parse N (codeWord b++suffix)).map _=_
      rw [ihb suffix N hB]
      rfl
  | mu a ih =>
    cases N with
    | zero => simp [codeHeight] at h
    | succ N =>
      have hA : codeHeight a≤N := by simpa only [codeHeight,Nat.succ_le_succ_iff] using h
      simp only [codeWord,List.cons_append,parse,ih suffix N hA]
      rfl

def exprIndex (c : Expr) : ℕ := Encodable.encode (codeWord c)

def exprAt (n : ℕ) : Expr :=
  let w := (Encodable.decode (α:=List ℕ) n).getD []
  match parse w.length w with
  | some (c,[]) => c
  | _ => .zero

@[simp] theorem exprAt_index (c : Expr) : exprAt (exprIndex c)=c := by
  have h := parse_codeWord c [] (codeWord c).length (codeHeight_le_length c)
  rw [List.append_nil] at h
  simp [exprAt,exprIndex,h]

#print axioms parse_codeWord
#print axioms exprAt_index
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function MeasureTheory ClosedLocalRead
open scoped Classical

theorem readEval_continuous {A : Type} [TopologicalSpace A] (r : Read A) (z : Baire) :
    Continuous (fun p : Baire => r.eval p z) := by
  induction r with
  | pure a => exact continuous_const
  | input j f ih =>
    have hk : Continuous (fun p : Baire => p j) := continuous_apply j
    exact OracleRegister.continuous_discrete_dispatch hk (f:=fun i p => (f i).eval p z) ih
  | witness j f ih => exact ih (z j)

local instance : TopologicalSpace (Option ℕ) := ⊥
local instance : DiscreteTopology (Option ℕ) := ⟨rfl⟩

theorem evalFuel_continuous (F : ℕ) (c : Expr) (i : ℕ) :
    Continuous (fun p : Baire => evalFuel p F c i) := by
  let r (j : ℕ) : Read ℕ := .input j Read.pure
  have h := readEval_continuous (evalRead r F c i) (fun _ => 0)
  convert h using 1
  funext x
  rw [evalRead_exact]
  rfl

theorem evaluates_borel (c : Expr) (i a : ℕ) : MeasurableSet {p : Baire | Evaluates p c i a} := by
  rw [show {p : Baire | Evaluates p c i a} =
    ⋃ F : ℕ, (fun p : Baire => evalFuel p F c i) ⁻¹' {some a} by ext p; simp [Evaluates]]
  exact MeasurableSet.iUnion fun F => ((isClosed_singleton (x:=some a)).preimage
    (evalFuel_continuous F c i)).measurableSet

def ExprTotal (c : Expr) (p : Baire) : Prop := ∀ i, ∃ a, Evaluates p c i a

theorem exprTotal_borel (c : Expr) : MeasurableSet {p | ExprTotal c p} := by
  rw [show {p | ExprTotal c p} =
    ⋂ i : ℕ, ⋃ a : ℕ, {p | Evaluates p c i a} by ext p; simp [ExprTotal]]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun a => evaluates_borel c i a

noncomputable def exprOutput (c : Expr) (p : Baire) (i : ℕ) : ℕ :=
  if h : ∃ a, Evaluates p c i a then Classical.choose h else 0

theorem exprOutput_of_evaluates {c : Expr} {p : Baire} {i a : ℕ}
    (h : Evaluates p c i a) : exprOutput c p i=a := by
  have he : ∃ b, Evaluates p c i b := ⟨a,h⟩
  rw [exprOutput,dite_eq_left he]
  exact evaluates_unique (Classical.choose_spec he) h

theorem exprOutput_spec (c : Expr) (p : Baire) (i a : ℕ) :
    exprOutput c p i=a ↔ Evaluates p c i a ∨ (¬ ∃ b, Evaluates p c i b) ∧ a=0 := by
  by_cases h : ∃ b, Evaluates p c i b
  · obtain ⟨b,hb⟩ := h
    rw [exprOutput_of_evaluates hb]
    constructor
    · rintro rfl
      exact Or.inl hb
    · rintro (ha | ⟨hn,_⟩)
      · exact evaluates_unique hb ha
      · exact False.elim (hn ⟨b,hb⟩)
  · rw [exprOutput,dite_eq_right h]
    constructor
    · exact fun hg => Or.inr ⟨h,hg.symm⟩
    · rintro (ha | ⟨_,hh⟩)
      · exact False.elim (h ⟨a,ha⟩)
      · exact hh.symm

theorem exprOutput_borel (c : Expr) (i : ℕ) : Measurable (fun p => exprOutput c p i) := by
  apply measurable_to_countable'
  intro a
  change MeasurableSet {p | exprOutput c p i=a}
  rw [show {p | exprOutput c p i=a} =
    {p | Evaluates p c i a} ∪ ((⋃ b : ℕ, {p | Evaluates p c i b})ᶜ ∩ { _p : Baire | a=0}) by
      ext p; simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion]; exact exprOutput_spec c p i a]
  exact (evaluates_borel c i a).union
    ((MeasurableSet.iUnion fun b => evaluates_borel c i b).compl.inter (MeasurableSet.const _))

/-- A concrete Borel bank with literal numerical expression indices.
Malformed or non-total expressions use only the nominated fallback. -/
noncomputable def expressionBank (fallback : Baire) (n : ℕ) (p : Baire) : Baire :=
  if ExprTotal (exprAt n) p then exprOutput (exprAt n) p else fallback

theorem expressionBank_borel (fallback : Baire) (n : ℕ) : Measurable (expressionBank fallback n) :=
  Measurable.ite (exprTotal_borel _) (measurable_pi_iff.mpr (exprOutput_borel _)) measurable_const

theorem expressionBank_exact (fallback : Baire) (p : Baire) (c : Expr) (g : Baire)
    (h : ∀ i, Evaluates p c i (g i)) : expressionBank fallback (exprIndex c) p=g := by
  have ht : ExprTotal c p := fun i => ⟨g i,h i⟩
  rw [expressionBank,exprAt_index,ite_eq_left ht]
  exact funext fun i => exprOutput_of_evaluates (h i)

#print axioms expressionBank_borel
#print axioms expressionBank_exact
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function
open scoped Classical

theorem boundedSearch_exact (f : ℕ → Option ℕ) (N i a : ℕ) :
    boundedSearch f N i=some a ↔ i ≤ a ∧ a < i + N ∧ f a=some 0 ∧
      ∀ j, i≤j → j<a → ∃ n, 0<n ∧ f j=some n := by
  induction N generalizing i with
  | zero => simp [boundedSearch]; omega
  | succ N ih =>
    cases he : f i with
    | none =>
      rw [boundedSearch,he]
      constructor
      · intro h; contradiction
      · rintro ⟨hia,_,h0,hPrev⟩
        rcases eq_or_lt_of_le hia with h | h
        · subst a; rw [he] at h0; contradiction
        · obtain ⟨n,_,hn⟩ := hPrev i le_rfl h
          rw [he] at hn
          contradiction
    | some b =>
      cases b with
      | zero =>
        rw [boundedSearch,he]
        constructor
        · intro h
          have h' : i=a := Option.some.inj h
          subst a
          exact ⟨le_rfl,by omega,he,fun j h₁ h₂ => False.elim (h₂.not_ge h₁)⟩
        · rintro ⟨hia,_,_,hPrev⟩
          rcases eq_or_lt_of_le hia with h | h
          · rw [h]
          · obtain ⟨k,hk,hh⟩ := hPrev i le_rfl h
            exact False.elim (by rw [he] at hh; have := Option.some.inj hh; omega)
      | succ b =>
        rw [boundedSearch,he,ih]
        constructor
        · rintro ⟨h₁,h₂,hz,hp⟩
          refine ⟨by omega,by omega,hz,fun j hj hja => ?_⟩
          by_cases hh : j=i
          · subst j; exact ⟨b+1,by omega,he⟩
          · exact hp j (by omega) hja
        · rintro ⟨h₁,h₂,hz,hp⟩
          have hn : i≠a := by
            intro hh
            subst a
            rw [he] at hz
            have h := Option.some.inj hz
            omega
          exact ⟨by omega,by omega,hz,fun j hj hj' => hp j (by omega) hj'⟩

theorem evaluates_mu {p : Baire} {c : Expr} {i a : ℕ} :
    Evaluates p (.mu c) i a ↔ Evaluates p c (Nat.pair i a) 0 ∧
      ∀ j<a, ∃ n, 0<n ∧ Evaluates p c (Nat.pair i j) n := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · obtain ⟨_,_,h0,hp⟩ := (boundedSearch_exact _ _ _ _).mp h
      refine ⟨⟨F,h0⟩,fun j hj => ?_⟩
      obtain ⟨n,hn,he⟩ := hp j (Nat.zero_le _) hj
      exact ⟨n,hn,F,he⟩
  · rintro ⟨⟨F,hF⟩,h⟩
    choose val pos fuel spec using fun j : Fin a => h j.val j.isLt
    let N := max (max a F) ((Finset.univ : Finset (Fin a)).sup fuel)
    refine ⟨N+1,(boundedSearch_exact _ _ _ _).mpr ⟨Nat.zero_le _,?_,?_,?_⟩⟩
    · have hh : a≤N := (le_max_left _ _).trans (le_max_left _ _)
      omega
    · exact evalFuel_extends p ((le_max_right a F).trans (le_max_left _ _)) c _ _ hF
    · intro j _ hj
      let t : Fin a := ⟨j,hj⟩
      have ht : fuel t≤N := (Finset.le_sup (f:=fuel) (Finset.mem_univ t)).trans (le_max_right _ _)
      exact ⟨val t,pos t,evalFuel_extends p ht c _ _ (spec t)⟩


end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic


namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function

def oracleSet (p : Baire) : Set (ℕ →. ℕ) := {fun i => Part.some (p i)}

def denote (p : Baire) : Expr → ℕ →. ℕ
  | .zero => fun _ => Part.some 0
  | .succ => fun i => Part.some (i+1)
  | .left => fun i => Part.some (Nat.unpair i).1
  | .right => fun i => Part.some (Nat.unpair i).2
  | .oracle => fun i => Part.some (p i)
  | .pair f g => fun i => Nat.pair <$> denote p f i <*> denote p g i
  | .comp f g => fun i => denote p g i >>= denote p f
  | .prim f g => fun i =>
    let (x,n) := Nat.unpair i
    n.rec (denote p f x) fun j prev => prev >>= fun r => denote p g (Nat.pair x (Nat.pair j r))
  | .mu f => fun i => Nat.rfind fun n => (fun m => decide (m=0)) <$> denote p f (Nat.pair i n)

theorem denote_recursiveIn (p : Baire) (c : Expr) : Nat.RecursiveIn (oracleSet p) (denote p c) := by
  induction c with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle => exact .oracle _ (mem_singleton _)
  | pair _ _ hf hg => exact .pair hf hg
  | comp _ _ hf hg => exact .comp hf hg
  | prim _ _ hf hg => exact .prec hf hg
  | mu _ hf => exact .rfind hf

theorem recursiveIn_denoted (p : Baire) {f : ℕ →. ℕ} (h : Nat.RecursiveIn (oracleSet p) f) :
    ∃ c : Expr, denote p c=f := by
  induction h with
  | zero => exact ⟨.zero,rfl⟩
  | succ => exact ⟨.succ,rfl⟩
  | left => exact ⟨.left,rfl⟩
  | right => exact ⟨.right,rfl⟩
  | oracle g hg =>
    have hG : g=(fun i => Part.some (p i)) := hg
    exact ⟨.oracle,hG.symm⟩
  | pair _ _ hA hB =>
    obtain ⟨a,rfl⟩ := hA
    obtain ⟨b,rfl⟩ := hB
    exact ⟨.pair a b,rfl⟩
  | comp _ _ hA hB =>
    obtain ⟨a,rfl⟩ := hA
    obtain ⟨b,rfl⟩ := hB
    exact ⟨.comp a b,rfl⟩
  | prec _ _ hA hB =>
    obtain ⟨a,rfl⟩ := hA
    obtain ⟨b,rfl⟩ := hB
    exact ⟨.prim a b,rfl⟩
  | rfind _ hA =>
    obtain ⟨a,rfl⟩ := hA
    exact ⟨.mu a,rfl⟩

theorem evaluates_pair_iff {p : Baire} {f g : Expr} {i a : ℕ} :
    Evaluates p (.pair f g) i a ↔ ∃ u v, Evaluates p f i u ∧ Evaluates p g i v ∧ Nat.pair u v=a := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · rw [evalFuel] at h
      cases hu : evalFuel p F f i with
      | none => rw [hu] at h; contradiction
      | some u =>
        rw [hu] at h
        cases hv : evalFuel p F g i with
        | none => rw [Option.bind, hv] at h; contradiction
        | some v =>
          change (evalFuel p F g i).bind (fun n => some (Nat.pair u n))=some a at h
          rw [hv] at h
          exact ⟨u,v,⟨F,hu⟩,⟨F,hv⟩,Option.some.inj h⟩
  · rintro ⟨u,v,⟨F,hF⟩,⟨G,hG⟩,rfl⟩
    refine ⟨max F G+1,?_⟩
    rw [evalFuel,evalFuel_extends p (le_max_left F G) f i u hF]
    change (evalFuel p (max F G) g i).bind (fun y => some (Nat.pair u y))=_
    rw [evalFuel_extends p (le_max_right F G) g i v hG]
    rfl

theorem evaluates_denote (p : Baire) (c : Expr) :
    ∀ i a, Evaluates p c i a ↔ a∈denote p c i := by
  induction c with
  | zero | succ | left | right | oracle =>
    intro i a
    simp only [Evaluates,denote,Part.mem_some_iff]
    constructor
    · rintro ⟨(_ | F),h⟩
      · contradiction
      · exact (Option.some.inj h).symm
    · intro h
      exact ⟨1,congrArg some h.symm⟩
  | pair f g hf hg =>
    intro i a
    rw [evaluates_pair_iff]
    change (∃ u v, Evaluates p f i u ∧ Evaluates p g i v ∧ Nat.pair u v=a) ↔
      a ∈ (Part.map Nat.pair (denote p f i)).bind (fun f' => Part.map f' (denote p g i))
    simp only [Part.mem_bind_iff,Part.mem_map_iff,hf,hg]
    constructor
    · rintro ⟨u,v,hu,hv,rfl⟩
      exact ⟨Nat.pair u,⟨u,hu,rfl⟩,v,hv,rfl⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,v,hv,he⟩
      exact ⟨u,v,hu,hv,he⟩
  | comp f g hf hg =>
    intro i a
    rw [evaluates_comp]
    change (∃ y, Evaluates p g i y ∧ Evaluates p f y a) ↔ a ∈ (denote p g i).bind (denote p f)
    exact (exists_congr fun y => and_congr (hg i y) (hf y a)).trans
      (Part.mem_bind_iff (f:=denote p g i) (g:=denote p f) (b:=a)).symm
  | prim f g hf hg =>
    intro i
    have hAux (x n a : ℕ) : Evaluates p (.prim f g) (Nat.pair x n) a ↔
        a ∈ denote p (.prim f g) (Nat.pair x n) := by
      induction n generalizing a with
      | zero =>
        rw [evaluates_prim_zero]
        have hD : denote p (.prim f g) (Nat.pair x 0)=denote p f x := by
          simp only [denote,Nat.unpair_pair]
          rfl
        rw [hD]
        exact hf x a
      | succ n ih =>
        rw [evaluates_prim_succ]
        have hD : denote p (.prim f g) (Nat.pair x (n+1)) =
          (denote p (.prim f g) (Nat.pair x n)).bind (fun y =>
            denote p g (Nat.pair x (Nat.pair n y))) := by simp only [denote,Nat.unpair_pair]; rfl
        rw [hD,Part.mem_bind_iff]
        exact exists_congr fun y => and_congr (ih y) (hg _ a)
    simpa only [Nat.pair_unpair] using hAux (Nat.unpair i).1 (Nat.unpair i).2
  | mu f hf =>
    intro i a
    rw [evaluates_mu]
    change (Evaluates p f (Nat.pair i a) 0 ∧
      ∀ j<a, ∃ n, 0<n ∧ Evaluates p f (Nat.pair i j) n) ↔
      a ∈ Nat.rfind (fun n => Part.map (fun m => decide (m=0)) (denote p f (Nat.pair i n)))
    constructor
    · rintro ⟨hz,hh⟩
      refine Nat.mem_rfind.mpr ⟨(Part.mem_map_iff _).mpr ⟨0,(hf _ _).mp hz,rfl⟩,fun {j} hj => ?_⟩
      obtain ⟨n,hn,h⟩ := hh j hj
      exact (Part.mem_map_iff _).mpr ⟨n,(hf _ _).mp h,decide_eq_false (Nat.ne_of_gt hn)⟩
    · intro h
      obtain ⟨h0,hPrev⟩ := Nat.mem_rfind.mp h
      obtain ⟨n,hn,hnEq⟩ := (Part.mem_map_iff _).mp h0
      have h0' : n=0 := of_decide_eq_true hnEq
      refine ⟨(hf _ _).mpr (h0' ▸ hn),fun j hj => ?_⟩
      obtain ⟨d,hd,hdNe⟩ := (Part.mem_map_iff _).mp (hPrev hj)
      have hNe : d≠0 := fun he => by subst d; contradiction
      exact ⟨d,Nat.pos_of_ne_zero hNe,(hf _ _).mpr hd⟩

/-- Exact agreement with the pinned oracle-computability calculus,
including partiality and unbounded minimization. The only permitted
oracle is the specified real p. -/
theorem recursiveIn_compile_exact (p : Baire) {f : ℕ →. ℕ} :
    Nat.RecursiveIn (oracleSet p) f ↔ ∃ c : Expr, ∀ i a, Evaluates p c i a ↔ a∈f i := by
  constructor
  · intro h
    obtain ⟨c,rfl⟩ := recursiveIn_denoted p h
    exact ⟨c,evaluates_denote p c⟩
  · rintro ⟨c,h⟩
    have heq : denote p c=f := funext fun i => Part.ext fun a => ((evaluates_denote p c i a).symm.trans (h i a))
    exact heq ▸ denote_recursiveIn p c

#print axioms recursiveIn_compile_exact
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

open Set MeasureTheory
open InvariantsUniversality.JPCube (Cantor)

def MatchesTape (code : Expr) (parent child : Cantor) : Prop :=
  ∀ n, Evaluates (fun i=>(parent i).toNat) code n (child n).toNat

theorem matchesTape_measurable {A : Type*} [MeasurableSpace A]
    (p q : A→Cantor) (hp : Measurable p) (hq : Measurable q) (code : Expr) :
    MeasurableSet {x | MatchesTape code (p x) (q x)} := by
  have hbase : Measurable (fun x i=>(p x i).toNat) :=
    measurable_pi_iff.mpr fun n=>
      (measurable_of_countable Bool.toNat).comp ((measurable_pi_apply n).comp hp)
  have hbit (n : ℕ) (a : Bool) : MeasurableSet {x | q x n=a} :=
    ((measurable_pi_apply n).comp hq) (measurableSet_singleton a)
  have h : {x | MatchesTape code (p x) (q x)} =
      ⋂ n : ℕ, ⋃ a : Bool, ({x | q x n=a} ∩
      {x | Evaluates (fun i=>(p x i).toNat) code n a.toNat}) := by
    ext x
    simp only [MatchesTape,mem_ofPred_eq,mem_iInter,mem_iUnion,mem_inter_iff]
    exact ⟨fun h n=>⟨q x n,rfl,h n⟩,fun h n=>by
      obtain ⟨a,ha,he⟩:=h n
      exact ha.symm ▸ he⟩
  rw [h]
  exact MeasurableSet.iInter fun n=>MeasurableSet.iUnion fun a=>
    (hbit n a).inter (hbase (evaluates_borel code n a.toNat))

/-- A single Borel finite vector of indices, chosen directly on the
tagged record. No program-totality decision is made by the evaluator;
this is solely the measurable construction of the instruction field. -/
theorem exists_instruction_indices_on_actual_records
    {W I : Type*} [MeasurableSpace W] [MeasurableSpace I] [Fintype I]
    (record : W×I→Cantor) (hR : Measurable record)
    (read : Cantor→W×I) (hRead : Measurable read)
    (shift : Fin 64→W→W) (hShift : ∀ s,Measurable (shift s)) :
    ∃ instructions : Cantor→Fin 64→ℕ, Measurable instructions ∧
      ∀ w i, read (record (w,i))=(w,i) → ∀ s,
        (∃ j c, MatchesTape c (record (w,i)) (record (shift s w,j))) →
        ∃ j, MatchesTape (exprAt (instructions (record (w,i)) s))
          (record (w,i)) (record (shift s w,j)) := by
  classical
  let A (p : Cantor) (s : Fin 64) (n : ℕ) :=
    ∃ j, MatchesTape (exprAt n) p (record (shift s (read p).1,j))
  let B (p : Cantor) (s : Fin 64) (n : ℕ) := A p s n ∨ (n=0 ∧ ¬∃ v,A p s v)
  have hA (s : Fin 64) (n : ℕ) : MeasurableSet {p | A p s n} := by
    rw [show {p | A p s n}=⋃ j : I,{p | MatchesTape (exprAt n) p
      (record (shift s (read p).1,j))} by ext p; simp [A]]
    exact MeasurableSet.iUnion fun j=>matchesTape_measurable _ _ measurable_id
      (hR.comp (((hShift s).comp (measurable_fst.comp hRead)).prodMk measurable_const)) _
  have hAvail (s : Fin 64) : MeasurableSet {p | ∃ n,A p s n} := by
    rw [show {p | ∃ n,A p s n}=⋃ n,{p | A p s n} by ext p; simp]
    exact MeasurableSet.iUnion (hA s)
  have hB (s : Fin 64) (n : ℕ) : MeasurableSet {p | B p s n} := by
    by_cases hn : n=0
    · convert (hA s n).union (hAvail s).compl using 1
      ext p
      change B p s n ↔ A p s n ∨ ¬∃ k,A p s k
      simp [B,hn]
    · simpa only [B,hn,false_and,or_false] using hA s n
  have nonempty (p : Cantor) (s : Fin 64) : ∃ n,B p s n := by
    by_cases h : ∃ n,A p s n
    · obtain ⟨n,hn⟩:=h
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr ⟨rfl,h⟩⟩
  let pick := fun p s=>Nat.find (nonempty p s)
  refine ⟨pick,measurable_pi_iff.mpr fun s=>measurable_find (fun p=>nonempty p s) (hB s),?_⟩
  rintro w i he s ⟨j,c,hc⟩
  have hex : ∃ n,A (record (w,i)) s n := by
    exact ⟨exprIndex c,j,by simpa only [exprAt_index,he] using hc⟩
  obtain ⟨j,hj⟩:=(Nat.find_spec (nonempty (record (w,i)) s)).resolve_right
    (fun hn=>hn.2 hex)
  exact ⟨j,by simpa only [he] using hj⟩

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

open Set Filter MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (Cantor fairHaar)

/-- Relative programmability of the actual output tape, including exact
termination at every queried bit. This Borel form avoids a quantified
choice of handlers when passing to independent coordinates. -/
def CompilesTape (target oracle : Cantor) : Prop :=
  ∃ c : Expr, MatchesTape c oracle target

theorem compilesTape_measurable {A : Type*} [MeasurableSpace A]
    (p q : A→Cantor) (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {x | CompilesTape (p x) (q x)} := by
  rw [show {x | CompilesTape (p x) (q x)}=
      ⋃ n, {x | MatchesTape (exprAt n) (q x) (p x)} by
    ext x
    constructor
    · rintro ⟨c,h⟩
      exact mem_iUnion.mpr ⟨exprIndex c,by simpa only [mem_ofPred_eq,exprAt_index] using h⟩
    · intro h
      obtain ⟨n,hn⟩:=mem_iUnion.mp h
      exact ⟨exprAt n,hn⟩]
  exact MeasurableSet.iUnion fun n=>matchesTape_measurable q p hq hp _

/-- Clear the exceptional set in the fixed statement by letting the
budget used to choose the decoder vary. The target event does not
depend on the table or on the chosen program. -/
theorem ae_of_arbitrary_small_decoder_failure {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (P : A→Prop) {ε₀ : ℝ} (h₀ : 0<ε₀)
    (h : ∀ ε : ℝ, 0<ε → ε<ε₀ → μ {x | ¬P x}≤4*ENNReal.ofReal ε) :
    ∀ᵐ x ∂μ,P x := by
  rw [ae_iff]
  let u := μ {x | ¬P x}
  change u=0
  by_contra hne
  have ht : u≠⊤ := measure_ne_top _ _
  have hu : 0<u.toReal := ENNReal.toReal_pos hne ht
  let ε := min (u.toReal/8) (ε₀/2)
  have hp : 0<ε := lt_min (by positivity) (by positivity)
  have hlt : ε<ε₀ := (min_le_right _ _).trans_lt (by linarith)
  have hbound : u≤4*ENNReal.ofReal ε := h ε hp hlt
  have hre : u.toReal≤4*ε := by
    have hf : (4*ENNReal.ofReal ε : ℝ≥0∞)≠⊤ :=
      ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
    have hh := (ENNReal.toReal_le_toReal ht hf).2 hbound
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le] using hh
  have hs : ε≤u.toReal/8 := min_le_left _ _
  linarith

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open scoped Classical
open InvariantsUniversality.JPCube (Cantor)

theorem measurable_record_index_dispatch {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {tag : X→ℕ} (ht : Measurable tag)
    (g : ℕ→X→Y) (hg : ∀ n,Measurable (g n)) :
    Measurable (fun x=>g (tag x) x) := by
  intro A hA
  rw [show (fun x=>g (tag x) x) ⁻¹' A=⋃ n,tag ⁻¹' {n} ∩ g n ⁻¹' A by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨tag x,rfl,hx⟩
    · intro hx
      obtain ⟨n,hEq,hx'⟩:=mem_iUnion.mp hx
      have he : tag x=n := hEq
      simpa only [mem_preimage,he] using hx']
  exact MeasurableSet.iUnion fun n=>(ht (measurableSet_singleton n)).inter (hg n hA)

def prependRecordBit (a : Bool) (p : Cantor) : Cantor
  | 0 => a
  | n+1 => p n

def unaryTaggedTail : ℕ→Cantor→Cantor
  | 0,p => prependRecordBit false p
  | n+1,p => prependRecordBit true (unaryTaggedTail n p)

def taggedPhysicalRecord (lead : Bool) (tag : ℕ) (p : Cantor) : Cantor :=
  prependRecordBit lead (unaryTaggedTail tag p)

theorem unaryTaggedTail_valid (p : Cantor) (n : ℕ) :
    (∀ j<n,unaryTaggedTail n p j=true) ∧ unaryTaggedTail n p n=false ∧
    (∀ j,unaryTaggedTail n p (n+1+j)=p j) := by
  induction n with
  | zero =>
    refine ⟨fun j hj=>False.elim (Nat.not_lt_zero j hj),rfl,?_⟩
    intro j
    change prependRecordBit false p (1+j)=p j
    rw [show 1+j=j+1 by omega]
    rfl
  | succ n ih =>
    refine ⟨?_,ih.2.1,?_⟩
    · intro j hj
      cases j with
      | zero => rfl
      | succ j => exact ih.1 j (Nat.lt_of_succ_lt_succ hj)
    · intro j
      rw [show n+1+1+j=(n+1+j)+1 by omega]
      exact ih.2.2 j

theorem prependRecordBit_measurable {X : Type*} [MeasurableSpace X]
    {a : X→Bool} {p : X→Cantor} (ha : Measurable a) (hp : Measurable p) :
    Measurable (fun x=>prependRecordBit (a x) (p x)) := by
  apply measurable_pi_iff.mpr
  intro n
  cases n with
  | zero => exact ha
  | succ n => exact (measurable_pi_apply n).comp hp

theorem unaryTaggedTail_measurable (n : ℕ) : Measurable (unaryTaggedTail n) := by
  induction n with
  | zero => exact prependRecordBit_measurable measurable_const measurable_id
  | succ n ih => exact prependRecordBit_measurable measurable_const ih

theorem taggedPhysicalRecord_measurable {X : Type*} [MeasurableSpace X]
    {lead : X→Bool} {tag : X→ℕ} {p : X→Cantor}
    (hl : Measurable lead) (ht : Measurable tag) (hp : Measurable p) :
    Measurable (fun x=>taggedPhysicalRecord (lead x) (tag x) (p x)) := by
  apply prependRecordBit_measurable hl
  exact measurable_record_index_dispatch ht _
    (fun n=>(unaryTaggedTail_measurable n).comp hp)

noncomputable def readPhysicalTag (p : Cantor) : ℕ :=
  if h : ∃ n,p (n+1)=false then Nat.find h else 0

theorem readPhysicalTag_measurable : Measurable readPhysicalTag := by
  apply measurable_to_countable'
  intro n
  change MeasurableSet {p | readPhysicalTag p=n}
  have hF (k : ℕ) : MeasurableSet {p : Cantor | p (k+1)=false} := by
    have hP : Measurable (fun p : Cantor=>p (k+1)) := measurable_pi_apply _
    exact hP (measurableSet_singleton false)
  have hA : MeasurableSet {p : Cantor | ∃ k,p (k+1)=false} := by
    rw [show {p : Cantor | ∃ k,p (k+1)=false}=⋃ k,{p | p (k+1)=false} by ext p; simp]
    exact MeasurableSet.iUnion hF
  have e : {p | readPhysicalTag p=n} =
      ({p : Cantor | p (n+1)=false} ∩ ⋂ j : Fin n,{p : Cantor | p (j.val+1)≠false})∪
      ({p : Cantor | ¬∃ k,p (k+1)=false} ∩ { _p : Cantor | n=0}) := by
    ext p
    simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_iInter]
    by_cases h : ∃ k,p (k+1)=false
    · rw [readPhysicalTag,dite_eq_left h,Nat.find_eq_iff]
      constructor
      · rintro ⟨a,b⟩
        exact Or.inl ⟨a,fun j=>b j j.isLt⟩
      · rintro (⟨a,b⟩|⟨hn,_⟩)
        · exact ⟨a,fun j hj=>b ⟨j,hj⟩⟩
        · exact (hn h).elim
    · rw [readPhysicalTag,dite_eq_right h]
      exact ⟨fun hh=>Or.inr ⟨h,hh.symm⟩,fun hh=>hh.elim
        (fun ha=>False.elim (h ⟨n,ha.1⟩)) (fun ha=>ha.2.symm)⟩
  rw [e]
  exact ((hF n).inter (MeasurableSet.iInter fun j : Fin n=>(hF j.val).compl)).union
    (hA.compl.inter (MeasurableSet.const _))

theorem readPhysicalTag_exact (lead : Bool) (n : ℕ) (p : Cantor) :
    readPhysicalTag (taggedPhysicalRecord lead n p)=n := by
  have h := unaryTaggedTail_valid p n
  have he : ∃ j,taggedPhysicalRecord lead n p (j+1)=false := ⟨n,h.2.1⟩
  rw [readPhysicalTag,dite_eq_left he,Nat.find_eq_iff]
  exact ⟨h.2.1, fun j hj=>by
    change unaryTaggedTail n p j≠false
    rw [h.1 j hj]
    decide⟩

noncomputable def stripPhysicalTag (p : Cantor) : Cantor :=
  fun j=>p (readPhysicalTag p+2+j)

theorem stripPhysicalTag_measurable : Measurable stripPhysicalTag := by
  apply measurable_pi_iff.mpr
  intro j
  change Measurable (fun p : Cantor=>p (readPhysicalTag p+2+j))
  exact measurable_record_index_dispatch readPhysicalTag_measurable
    (fun n (p : Cantor)=>p (n+2+j)) (fun n=>(measurable_pi_apply (n+2+j) :
      Measurable (fun p : Cantor=>p (n+2+j))))

theorem stripPhysicalTag_exact (lead : Bool) (n : ℕ) (p : Cantor) :
    stripPhysicalTag (taggedPhysicalRecord lead n p)=p := by
  funext j
  rw [stripPhysicalTag,readPhysicalTag_exact,show n+2+j=(n+1+j)+1 by omega]
  exact (unaryTaggedTail_valid p n).2.2 j

end InvariantsUniversality.InvariantChoice.FiniteSlices

#print axioms InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic.exists_instruction_indices_on_actual_records
#print axioms InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic.compilesTape_measurable
#print axioms InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic.ae_of_arbitrary_small_decoder_failure
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.taggedPhysicalRecord_measurable
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.readPhysicalTag_exact
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.stripPhysicalTag_exact
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.readPhysicalTag_measurable
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.stripPhysicalTag_measurable


open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

def lazyIdentity : Expr := .pair .left .right

theorem evaluates_left_exact (p : Baire) (i a : ℕ) :
    Evaluates p .left i a ↔ i.unpair.1=a := by
  constructor
  · rintro ⟨(_|F),h⟩
    · contradiction
    · exact Option.some.inj h
  · rintro rfl
    exact ⟨1,rfl⟩

theorem evaluates_right_exact (p : Baire) (i a : ℕ) :
    Evaluates p .right i a ↔ i.unpair.2=a := by
  constructor
  · rintro ⟨(_|F),h⟩
    · contradiction
    · exact Option.some.inj h
  · rintro rfl
    exact ⟨1,rfl⟩

theorem evaluates_succ_exact (p : Baire) (i a : ℕ) :
    Evaluates p .succ i a ↔ i+1=a := by
  constructor
  · rintro ⟨(_|F),h⟩
    · contradiction
    · exact Option.some.inj h
  · rintro rfl
    exact ⟨1,rfl⟩

theorem evaluates_zero_exact (p : Baire) (i a : ℕ) :
    Evaluates p .zero i a ↔ 0=a := by
  constructor
  · rintro ⟨(_|F),h⟩
    · contradiction
    · exact Option.some.inj h
  · rintro rfl
    exact ⟨1,rfl⟩

theorem evaluates_oracle_exact (p : Baire) (i a : ℕ) :
    Evaluates p .oracle i a ↔ p i=a := by
  constructor
  · rintro ⟨(_|F),h⟩
    · contradiction
    · exact Option.some.inj h
  · rintro rfl
    exact ⟨1,rfl⟩

theorem evaluates_identity_exact (p : Baire) (i a : ℕ) :
    Evaluates p lazyIdentity i a ↔ i=a := by
  simp [lazyIdentity,evaluates_pair_iff,evaluates_left_exact,evaluates_right_exact,Nat.pair_unpair]

theorem evaluates_comp_after {p : Baire} {f g : Expr} {i u v : ℕ} (h : Evaluates p g i u) :
    Evaluates p (.comp f g) i v ↔ Evaluates p f u v := by
  rw [evaluates_comp]
  exact ⟨fun ⟨j,hj,hv⟩=>(evaluates_unique hj h) ▸ hv,fun hv=>⟨u,h,hv⟩⟩

theorem evaluates_pair_after_right {p : Baire} {f g : Expr} {i u v : ℕ} (h : Evaluates p g i u) :
    Evaluates p (.pair f g) i v ↔ ∃ j,Evaluates p f i j ∧ Nat.pair j u=v := by
  rw [evaluates_pair_iff]
  exact ⟨fun ⟨j,k,hj,hk,hv⟩=>⟨j,hj,(evaluates_unique hk h) ▸ hv⟩,fun ⟨j,hj,hv⟩=>⟨j,u,hj,h,hv⟩⟩

/-- A genuine one-bit lazy gate. A zero flag returns the input
without evaluating the payload program at all. -/
def lazyGate (f : Expr) : Expr := .prim lazyIdentity (.comp f .left)

theorem evaluates_lazyGate_zero {p : Baire} {f : Expr} {i a : ℕ} :
    Evaluates p (lazyGate f) (Nat.pair i 0) a ↔ i=a := by
  rw [lazyGate,evaluates_prim_zero,evaluates_identity_exact]

theorem evaluates_lazyGate_one {p : Baire} {f : Expr} {i a : ℕ} :
    Evaluates p (lazyGate f) (Nat.pair i 1) a ↔ Evaluates p f i a := by
  rw [lazyGate,evaluates_prim_succ]
  simp_rw [evaluates_prim_zero,evaluates_identity_exact]
  simp [evaluates_comp,evaluates_left_exact,Nat.unpair_pair]

def lazyInvertFlag : Expr := .prim (.comp .succ .zero) .zero

theorem evaluates_lazyInvertFlag (p : Baire) (b : Bool) :
    Evaluates p lazyInvertFlag (Nat.pair 0 b.toNat) (!b).toNat := by
  cases b
  · rw [lazyInvertFlag]
    exact (evaluates_prim_zero).mpr
      ((evaluates_comp).mpr ⟨0,(evaluates_zero_exact p _ _).mpr rfl,(evaluates_succ_exact p _ _).mpr rfl⟩)
  · rw [lazyInvertFlag]
    exact evaluates_prim_succ.mpr ⟨1,evaluates_prim_zero.mpr (evaluates_comp.mpr
      ⟨0,(evaluates_zero_exact p _ _).mpr rfl,(evaluates_succ_exact p _ _).mpr rfl⟩),
      (evaluates_zero_exact p _ _).mpr rfl⟩

def lazyFlagComplement (test : Expr) : Expr := .comp lazyInvertFlag (.pair .zero test)

theorem evaluates_lazyFlagComplement {p : Baire} {test : Expr} {i : ℕ} {b : Bool}
    (hb : Evaluates p test i b.toNat) :
    Evaluates p (lazyFlagComplement test) i (!b).toNat := by
  exact evaluates_comp.mpr ⟨Nat.pair 0 b.toNat,
    evaluates_pair_iff.mpr ⟨0,b.toNat,(evaluates_zero_exact p i 0).mpr rfl,hb,rfl⟩,
    evaluates_lazyInvertFlag p b⟩

def lazyFirstGate (test yes : Expr) : Expr := .comp (lazyGate yes) (.pair lazyIdentity test)

theorem evaluates_lazyFirstGate {p : Baire} {t f : Expr} {i a : ℕ} {b : Bool}
    (ht : Evaluates p t i b.toNat) :
    Evaluates p (lazyFirstGate t f) i a ↔ if b then Evaluates p f i a else i=a := by
  have he : Evaluates p (.pair lazyIdentity t) i (Nat.pair i b.toNat) :=
    evaluates_pair_iff.mpr ⟨i,b.toNat,(evaluates_identity_exact p _ _).mpr rfl,ht,rfl⟩
  rw [lazyFirstGate,evaluates_comp_after he]
  cases b
  · exact evaluates_lazyGate_zero
  · exact evaluates_lazyGate_one

def lazySelect (test yes no : Expr) : Expr :=
  .comp (lazyGate no) (.pair (lazyFirstGate test yes) (lazyFlagComplement test))

/-- Completely lazy finite control: exactly one branch is evaluated,
with no convergence assumption on the branch not selected. -/
theorem evaluates_lazySelect {p : Baire} {test yes no : Expr} {i a : ℕ} {b : Bool}
    (hb : Evaluates p test i b.toNat) :
    Evaluates p (lazySelect test yes no) i a ↔ Evaluates p (if b then yes else no) i a := by
  rw [lazySelect,evaluates_comp]
  simp_rw [evaluates_pair_after_right (evaluates_lazyFlagComplement hb)]
  constructor
  · rintro ⟨z,⟨v,hv,rfl⟩,hz⟩
    have hV := (evaluates_lazyFirstGate hb).mp hv
    cases b
    · change i=v at hV
      change Evaluates p no i a
      simpa only [←hV] using (evaluates_lazyGate_one.mp hz)
    · have hz' := evaluates_lazyGate_zero.mp hz
      exact hz' ▸ hV
  · intro h
    cases b
    · exact ⟨Nat.pair i 1,⟨i,(evaluates_lazyFirstGate hb).mpr rfl,rfl⟩,
        evaluates_lazyGate_one.mpr h⟩
    · exact ⟨Nat.pair a 0,⟨a,(evaluates_lazyFirstGate hb).mpr h,rfl⟩,
        evaluates_lazyGate_zero.mpr rfl⟩

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
#print axioms InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic.evaluates_lazySelect

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

def readoutConstant : ℕ→Expr
  | 0=>.zero
  | n+1=>.comp .succ (readoutConstant n)

theorem evaluates_readoutConstant (p : Baire) (k i : ℕ) :
    Evaluates p (readoutConstant k) i k := by
  induction k with
  | zero => exact (evaluates_zero_exact _ _ _).mpr rfl
  | succ k ih => exact evaluates_comp.mpr ⟨k,ih,(evaluates_succ_exact _ _ _).mpr rfl⟩

def readoutZeroTest (test : Expr) : Expr := .comp lazyInvertFlag (.pair .zero test)

theorem evaluates_readoutZeroTest {p : Baire} {test : Expr} {i u : ℕ}
    (h : Evaluates p test i u) :
    Evaluates p (readoutZeroTest test) i (decide (u=0)).toNat := by
  have hStep (n : ℕ) :
      Evaluates p lazyInvertFlag (Nat.pair 0 n) (decide (n=0)).toNat := by
    induction n with
    | zero => exact evaluates_lazyInvertFlag p false
    | succ n ih =>
      exact evaluates_prim_succ.mpr ⟨(decide (n=0)).toNat,ih,
        (evaluates_zero_exact p _ _).mpr rfl⟩
  exact evaluates_comp.mpr ⟨Nat.pair 0 u,evaluates_pair_iff.mpr
    ⟨0,u,(evaluates_zero_exact _ _ _).mpr rfl,h,rfl⟩,hStep u⟩

def readoutPred (e : Expr) : Expr := .comp (.prim .zero (.comp .left .right)) (.pair .zero e)

theorem evaluates_readoutPred {p : Baire} {e : Expr} {i u : ℕ} (h : Evaluates p e i u) :
    Evaluates p (readoutPred e) i u.pred := by
  have hP (n : ℕ) : Evaluates p (.prim .zero (.comp .left .right)) (Nat.pair 0 n) n.pred := by
    induction n with
    | zero => exact evaluates_prim_zero.mpr ((evaluates_zero_exact _ _ _).mpr rfl)
    | succ n ih =>
      refine evaluates_prim_succ.mpr ⟨n.pred,ih,evaluates_comp.mpr ⟨Nat.pair n n.pred,?_,?_⟩⟩
      · exact (evaluates_right_exact _ _ _).mpr (by rw [Nat.unpair_pair])
      · exact (evaluates_left_exact _ _ _).mpr (by rw [Nat.unpair_pair]; rfl)
  exact evaluates_comp.mpr ⟨Nat.pair 0 u,evaluates_pair_iff.mpr
    ⟨0,u,(evaluates_zero_exact _ _ _).mpr rfl,h,rfl⟩,hP u⟩

def readoutEqConst : ℕ→Expr→Expr
  | 0,test=>readoutZeroTest test
  | k+1,test=>lazySelect (readoutZeroTest test) .zero (readoutEqConst k (readoutPred test))

theorem evaluates_readoutEqConst {p : Baire} {test : Expr} {i u : ℕ} (k : ℕ)
    (h : Evaluates p test i u) :
    Evaluates p (readoutEqConst k test) i (decide (u=k)).toNat := by
  induction k generalizing test u with
  | zero => exact evaluates_readoutZeroTest h
  | succ k ih =>
    rw [readoutEqConst]
    cases u with
    | zero =>
      apply (evaluates_lazySelect (evaluates_readoutZeroTest h)).mpr
      exact (evaluates_zero_exact _ _ _).mpr rfl
    | succ u =>
      apply (evaluates_lazySelect (evaluates_readoutZeroTest h)).mpr
      simpa using ih (evaluates_readoutPred h)

/-- A finite leaf table consults only the chosen slot's program. -/
def readoutSlotDispatch (codes : ℕ→Expr) : ℕ→ℕ→Expr
  | 0,_=>.zero
  | r+1,k=>lazySelect (readoutEqConst k .left) (.comp (codes k) .right)
    (readoutSlotDispatch codes r (k+1))

theorem evaluates_readoutSlotDispatch (codes : ℕ→Expr) (p : Baire)
    (r k s i a : ℕ) (h₁ : k≤s) (h₂ : s<k+r) :
    Evaluates p (readoutSlotDispatch codes r k) (Nat.pair s i) a ↔ Evaluates p (codes s) i a := by
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    have ht := evaluates_readoutEqConst k ((evaluates_left_exact p (Nat.pair s i) s).mpr
      (by rw [Nat.unpair_pair]))
    rw [readoutSlotDispatch]
    by_cases he : s=k
    · subst k
      have ht' : Evaluates p (readoutEqConst s .left) (Nat.pair s i) true.toNat := by simpa using ht
      rw [evaluates_lazySelect ht']
      exact evaluates_comp_after ((evaluates_right_exact _ _ _).mpr (by rw [Nat.unpair_pair]))
    · have ht' : Evaluates p (readoutEqConst k .left) (Nat.pair s i) false.toNat := by simpa [he] using ht
      rw [evaluates_lazySelect ht']
      exact ih (k+1) (by omega) (by omega)

def readoutCons {n : ℕ} (b : Bool) (w : Fin n→Bool) : Fin (n+1)→Bool :=
  Fin.cases b w

def readoutPrefixDispatch : (n : ℕ)→ℕ→((Fin n→Bool)→Expr)→Expr
  | 0,_,t=>t Fin.elim0
  | n+1,k,t=>lazySelect (.comp .oracle (readoutConstant k))
      (readoutPrefixDispatch n (k+1) (fun w=>t (readoutCons true w)))
      (readoutPrefixDispatch n (k+1) (fun w=>t (readoutCons false w)))

theorem evaluates_readoutPrefixDispatch (q : ℕ→Bool) (n k : ℕ) (t : (Fin n→Bool)→Expr)
    (i a : ℕ) :
    Evaluates (fun j=>(q j).toNat) (readoutPrefixDispatch n k t) i a ↔
      Evaluates (fun j=>(q j).toNat) (t (fun j=>q (k+j.val))) i a := by
  induction n generalizing k with
  | zero =>
    have h : Fin.elim0=(fun j : Fin 0=>q (k+j.val)) := funext (fun j=>j.elim0)
    rw [readoutPrefixDispatch,h]
  | succ n ih =>
    have ht : Evaluates (fun j=>(q j).toNat) (.comp .oracle (readoutConstant k)) i (q k).toNat :=
      evaluates_comp.mpr ⟨k,evaluates_readoutConstant _ _ _,(evaluates_oracle_exact _ _ _).mpr rfl⟩
    rw [readoutPrefixDispatch,evaluates_lazySelect ht]
    have hh : readoutCons (q k) (fun j : Fin n=>q (k+1+j.val))=(fun j : Fin (n+1)=>q (k+j.val)) := by
      funext j
      refine Fin.cases ?_ (fun a=>?_) j
      · change q k=q (k+0)
        rw [Nat.add_zero]
      · rw [readoutCons,Fin.cases_succ,Fin.val_succ]
        congr 1
        omega
    cases hq : q k
    · change Evaluates (fun j=>(q j).toNat)
        (readoutPrefixDispatch n (k+1) (fun w=>t (readoutCons false w))) i a ↔ _
      rw [ih (k+1) (fun w=>t (readoutCons false w))]
      have hc : readoutCons false (fun j : Fin n=>q (k+1+j.val))=
          (fun j : Fin (n+1)=>q (k+j.val)) := by simpa only [hq] using hh
      rw [hc]
    · change Evaluates (fun j=>(q j).toNat)
        (readoutPrefixDispatch n (k+1) (fun w=>t (readoutCons true w))) i a ↔ _
      rw [ih (k+1) (fun w=>t (readoutCons true w))]
      have hc : readoutCons true (fun j : Fin n=>q (k+1+j.val))=
          (fun j : Fin (n+1)=>q (k+j.val)) := by simpa only [hq] using hh
      rw [hc]

def compileFiniteReadoutTable {n : ℕ} (table : (Fin n→Bool)→Fin 64→Expr) : Expr :=
  readoutPrefixDispatch n 0 (fun w=>readoutSlotDispatch
    (fun s=>if h : s<64 then table w ⟨s,h⟩ else .zero) 64 0)

theorem evaluates_compileFiniteReadoutTable (q : ℕ→Bool) {n : ℕ}
    (table : (Fin n→Bool)→Fin 64→Expr) (s : Fin 64) (i a : ℕ) :
    Evaluates (fun j=>(q j).toNat) (compileFiniteReadoutTable table) (Nat.pair s.val i) a ↔
      Evaluates (fun j=>(q j).toNat) (table (fun j=>q j.val) s) i a := by
  unfold compileFiniteReadoutTable
  rw [evaluates_readoutPrefixDispatch]
  have h := evaluates_readoutSlotDispatch
    (fun k=>if hk : k<64 then table (fun j=>q j.val) ⟨k,hk⟩ else .zero)
    (fun j=>(q j).toNat) 64 0 s.val i a (Nat.zero_le _) (by simpa only [Nat.zero_add] using s.isLt)
  simpa [s.isLt] using h

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
#print axioms InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic.evaluates_compileFiniteReadoutTable



open Set Filter MeasureTheory Topology TopologicalSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.JPCube (Cantor)

/-- A countable-discrete instruction field continuous on a compact
carrier is an exact finite-prefix table on that carrier. The displayed
table is defined on every finite input, with arbitrary defaults only
where no point of the compact carrier has that prefix. -/
theorem discrete_instruction_finite_prefix_on_compact
    {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] [Nonempty Y]
    {K : Set Cantor} (hK : IsCompact K) (f : Cantor→Y) (hf : ContinuousOn f K) :
    ∃ (N : ℕ) (table : (Fin N→Bool)→Y),∀ x∈K,table (fun i=>x i.1)=f x := by
  have hLocal (x : Cantor) (hx : x∈K) :
      ∃ n,∀ y∈K,y∈PiNat.cylinder x n→f y=f x := by
    have hopen : IsOpen ({f x} : Set Y) := isOpen_discrete _
    have hT : Tendsto f (𝓝[K] x) (𝓝 (f x)) := hf x hx
    obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (hT (hopen.mem_nhds (mem_singleton _)))
    obtain ⟨U,hUV,hU,hxU⟩ := mem_nhds_iff.mp hV
    obtain ⟨n,_,hn⟩ := InvariantsUniversality.JPCube.exists_prefix hU hxU 0
    exact ⟨n,fun y hy hyC=>hsub ⟨hUV (hn hyC),hy⟩⟩
  choose! n hN using hLocal
  obtain ⟨t,htK,htCover⟩ := hK.elim_nhds_subcover (fun x=>PiNat.cylinder x (n x))
    (fun x _=>(PiNat.isOpen_cylinder (E:=fun _ : ℕ=>Bool) x (n x)).mem_nhds (PiNat.self_mem_cylinder _ _))
  let N := t.sup n
  have hConst {x y : Cantor} (hx : x∈K) (hy : y∈K)
      (he : (fun i : Fin N=>x i.1)=(fun i : Fin N=>y i.1)) : f x=f y := by
    obtain ⟨z,hzt,hxz⟩:=mem_iUnion₂.mp (htCover hx)
    have hBounds : n z≤N := Finset.le_sup hzt
    have hyz : y∈PiNat.cylinder z (n z) := by
      refine PiNat.mem_cylinder_iff.mpr (fun i hi=>?_ )
      have he' := congrFun he.symm (⟨i,hi.trans_le hBounds⟩ : Fin N)
      exact he'.trans (PiNat.mem_cylinder_iff.mp hxz i hi)
    exact (hN z (htK z hzt) x hx hxz).trans (hN z (htK z hzt) y hy hyz).symm
  let table (p : Fin N→Bool) : Y :=
    if h : ∃ x∈K,(fun i : Fin N=>x i.1)=p then f h.choose else Classical.arbitrary Y
  refine ⟨N,table,?_⟩
  intro x hx
  have h : ∃ y∈K,(fun i : Fin N=>y i.1)=(fun i=>x i.1) := ⟨x,hx,rfl⟩
  change (if h : ∃ y∈K,(fun i : Fin N=>y i.1)=(fun i=>x i.1)
      then f h.choose else Classical.arbitrary Y)=f x
  rw [dite_eq_left h]
  exact hConst h.choose_spec.1 hx h.choose_spec.2

/-- The law is the actual pushed record law: no product or diffuseness
hypothesis occurs in the finite-prefix approximation. -/
theorem instruction_table_error_of_compact_lusin_carrier
    {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] [Nonempty Y]
    (μ : Measure Cantor) (f : Cantor→Y) {K : Set Cantor} (hK : IsCompact K)
    (hf : ContinuousOn f K) (ε : ℝ≥0∞) (hKsmall : μ Kᶜ<ε) :
    ∃ (N : ℕ) (table : (Fin N→Bool)→Y),
      μ {x | table (fun i=>x i.1)≠f x}<ε := by
  obtain ⟨N,T,hT⟩:=discrete_instruction_finite_prefix_on_compact hK f hf
  have hSub : {x | T (fun i=>x i.1)≠f x}⊆Kᶜ := by
    intro x hx hxK
    exact (show T (fun i=>x i.1)≠f x from hx) (hT x hxK)
  exact ⟨N,T,(measure_mono hSub).trans_lt hKsmall⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.discrete_instruction_finite_prefix_on_compact
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.instruction_table_error_of_compact_lusin_carrier

end

open scoped ENNReal BigOperators Classical Topology
open Set Filter MeasureTheory TopologicalSpace Metric
namespace InvariantsUniversality.Transport.OrbitalComposition
namespace LusinRead
variable {Z W : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [TopologicalSpace W] [SecondCountableTopology W] [MeasurableSpace W] [OpensMeasurableSpace W]

/-- Pointwise Lusin restriction for a measurable map: there is a compact
set of arbitrarily small complementary measure, without a boundedness
assumption or altering the map on any null set. -/
theorem exists_compact_continuousOn_measure_compl_lt
    (μ : Measure Z) [IsFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ]
    (f : Z → W) (hf : Measurable f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set Z, IsCompact K ∧ ContinuousOn f K ∧ μ Kᶜ < ε := by
  let A : Set (Set W) := insert univ (countableBasis W)
  let B := ↥A
  have : Countable B := ((countable_countableBasis W).insert _).to_subtype
  let b₀ : B := ⟨univ,mem_insert univ (countableBasis W)⟩
  obtain ⟨e,he,hes⟩ := ENNReal.exists_pos_sum_of_countable' hε (B × Bool)
  let E (j : B × Bool) : Set Z :=
    if j.2 then f ⁻¹' j.1.val else (f ⁻¹' j.1.val)ᶜ
  have hE (j : B × Bool) : MeasurableSet (E j) := by
    have ho : IsOpen j.1.val := by
      rcases mem_insert_iff.mp j.1.property with h | h
      · rw [h]
        exact isOpen_univ
      · exact (isBasis_countableBasis W).isOpen h
    have hm : MeasurableSet (f ⁻¹' j.1.val) := hf ho.measurableSet
    dsimp [E]
    split <;> first | exact hm | exact hm.compl
  have hL (j : B × Bool) :
      ∃ L : Set Z, L ⊆ E j ∧ IsCompact L ∧ μ (E j \ L) < e j :=
    (hE j).exists_isCompact_sdiff_lt (measure_ne_top μ _) (ne_of_gt (he j))
  choose L hsub hLc hmass using hL
  let U (j : B) := L (j,true) ∪ L (j,false)
  have hU (j : B) : IsCompact (U j) := (hLc (j,true)).union (hLc (j,false))
  let K : Set Z := ⋂ j, U j
  have hKc : IsCompact K :=
    (hU b₀).of_isClosed_subset (isClosed_iInter fun j => (hU j).isClosed) (iInter_subset U b₀)
  have hKmass : μ Kᶜ < ε := by
    have hcov : Kᶜ ⊆ ⋃ j : B × Bool, E j \ L j := by
      intro x hx
      have hn : ¬ ∀ j, x ∈ U j := fun H => hx (mem_iInter.mpr H)
      obtain ⟨j,hj⟩ := not_forall.mp hn
      by_cases h : x ∈ f ⁻¹' j.val
      · refine mem_iUnion.mpr ⟨(j,true),?_,fun ha => hj (Or.inl ha)⟩
        simpa [E] using h
      · refine mem_iUnion.mpr ⟨(j,false),?_,fun ha => hj (Or.inr ha)⟩
        simpa [E] using h
    exact ((measure_mono hcov).trans ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun j => (hmass j).le))).trans_lt hes
  refine ⟨K,hKc,(isBasis_countableBasis W).continuousOn_iff.mpr ?_,hKmass⟩
  intro C hC
  let j : B := ⟨C,mem_insert_of_mem _ hC⟩
  have ht : L (j,true) ⊆ f ⁻¹' C := by
    simpa [E,j] using hsub (j,true)
  have hh : L (j,false) ⊆ (f ⁻¹' C)ᶜ := by
    simpa [E,j] using hsub (j,false)
  refine ⟨(L (j,false))ᶜ,(hLc (j,false)).isClosed.isOpen_compl,?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨fun h => hh h hx.1,hx.2⟩
  · intro hx
    rcases mem_iInter.mp hx.2 j with hx' | hx'
    · exact ⟨ht hx',hx.2⟩
    · exact (hx.1 hx').elim

end LusinRead

end InvariantsUniversality.Transport.OrbitalComposition


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory Topology TopologicalSpace
open scoped Classical ENNReal
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Transport.OrbitalComposition.LusinRead
open InvariantsUniversality.InvariantChoice.DyadicSpectralGap

theorem exists_measured_finite_instruction_table
    {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [MeasurableEq Y] [Nonempty Y]
    (ν : Measure Cantor) [IsFiniteMeasure ν] (instructions : Cantor→Y)
    (hI : Measurable instructions) {ε : ℝ≥0∞} (hε : ε≠0) :
    ∃ (n : ℕ) (table : (Fin n→Bool)→Y),
      MeasurableSet {x | table (fun i=>x i.1)≠instructions x} ∧
      ν {x | table (fun i=>x i.1)≠instructions x}<ε := by
  obtain ⟨K,hK,hOn,hKsmall⟩:=exists_compact_continuousOn_measure_compl_lt ν instructions hI hε
  obtain ⟨n,T,hT⟩:=instruction_table_error_of_compact_lusin_carrier ν instructions hK hOn ε hKsmall
  have hPrefix : Measurable (fun x : Cantor => (fun i : Fin n=>x i.1)) :=
    Measurable.of_eval (fun i=>measurable_pi_apply i.1)
  have hApply : Measurable (fun x : Cantor=>T (fun i=>x i.1)) :=
    (measurable_of_countable T).comp hPrefix
  exact ⟨n,T,(measurableSet_eq_fun hApply hI).compl,hT⟩

theorem finite_roster_any_bad_le_actual_table_error
    {W I Y : Type*} [MeasurableSpace W] [MeasurableSpace I] [MeasurableSpace Y]
    [Fintype I] [Nonempty I] [MeasurableSingletonClass I]
    (μ : Measure W) [IsFiniteMeasure μ] (record : W×I→Y) (hRecord : Measurable record)
    {Bad : Set Y} (hBad : MeasurableSet Bad) :
    let ν := (μ.prod (finiteUniform I)).map record
    let Q := {x | ∃ i,record (x,i)∈Bad}
    MeasurableSet Q ∧ μ Q≤(Fintype.card I : ℝ≥0∞)*ν Bad := by
  dsimp only
  let Wslot := record⁻¹'Bad
  let Q := {x | ∃ i,record (x,i)∈Bad}
  let k := (Fintype.card I : ℝ≥0∞)
  have hk0 : k≠0 := by
    change (Fintype.card I : ℝ≥0∞)≠0
    exact_mod_cast Fintype.card_ne_zero (α:=I)
  have hkt : k≠⊤ := ENNReal.natCast_ne_top _
  have hQm : MeasurableSet Q := by
    have e : Q=⋃ i : I,(fun x=>record (x,i)) ⁻¹' Bad := by ext x; simp [Q]
    rw [e]
    exact MeasurableSet.iUnion (fun i=>(hRecord.comp measurable_prodMk_right) hBad)
  refine ⟨hQm,?_⟩
  have hLB : k⁻¹*μ Q≤((μ.prod (finiteUniform I)).map record) Bad := by
    rw [Measure.map_apply hRecord hBad,Measure.prod_apply (hRecord hBad)]
    calc
      k⁻¹*μ Q = ∫⁻ x,Q.indicator (fun _=>k⁻¹) x ∂μ := by
        rw [lintegral_indicator hQm,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
      _ ≤ ∫⁻ x,finiteUniform I (Prod.mk x ⁻¹' Wslot) ∂μ := by
        apply lintegral_mono
        intro x
        by_cases hx : x∈Q
        · rw [indicator_of_mem hx]
          obtain ⟨i,hi⟩:=hx
          rw [←finiteUniform_singleton i]
          exact measure_mono (singleton_subset_iff.mpr hi)
        · rw [indicator_of_notMem hx]
          exact zero_le
  calc
    μ Q=k*(k⁻¹*μ Q) := by rw [←mul_assoc,ENNReal.mul_inv_cancel hk0 hkt,one_mul]
    _ ≤ k*((μ.prod (finiteUniform I)).map record) Bad := by
      gcongr

theorem finite_roster_actual_table_error_under_mask
    {W I Y : Type*} [MeasurableSpace W] [MeasurableSpace I] [MeasurableSpace Y]
    [Fintype I] [Nonempty I] [MeasurableSingletonClass I]
    (μ : Measure W) [IsFiniteMeasure μ] (record : W×I→Y) (hRecord : Measurable record)
    {Bad : Set Y} (hBad : MeasurableSet Bad) (mask : W→W) (hMask : MeasurePreserving mask μ μ)
    (δ : ℝ≥0∞) (hBudget : (Fintype.card I : ℝ≥0∞)*((μ.prod (finiteUniform I)).map record) Bad≤δ) :
    let Q := {x | ∃ i,record (x,i)∈Bad}
    MeasurableSet (Q∪mask⁻¹'Q) ∧ μ (Q∪mask⁻¹'Q)≤2*δ := by
  dsimp only
  obtain ⟨hM,hE⟩:=finite_roster_any_bad_le_actual_table_error μ record hRecord hBad
  let Q := {x | ∃ i,record (x,i)∈Bad}
  refine ⟨hM.union (hMask.measurable hM),?_⟩
  change μ (Q∪mask⁻¹'Q)≤2*δ
  have hμQ : μ Q≤δ := hE.trans hBudget
  have hμM : μ (mask⁻¹' Q)=μ Q := by rw [←Measure.map_apply hMask.measurable hM,hMask.map_eq]
  exact (measure_union_le Q _).trans (by rw [hμM,two_mul]; exact add_le_add hμQ hμQ)

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.exists_measured_finite_instruction_table
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_roster_any_bad_le_actual_table_error
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_roster_actual_table_error_under_mask


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory Topology TopologicalSpace
open scoped Classical ENNReal
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.DyadicSpectralGap

/-- One finite table is chosen before any mask. All genuine finite
roster slots and both parent records obey the 2δ instruction-error
bound on the original physical tape space. -/
theorem exists_one_table_for_all_actual_masks
    {W I M Y : Type*} [MeasurableSpace W] [MeasurableSpace I] [Fintype I]
    [Nonempty I] [MeasurableSingletonClass I]
    [TopologicalSpace Y] [DiscreteTopology Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [MeasurableEq Y] [Nonempty Y]
    (μ : Measure W) [IsFiniteMeasure μ]
    (record : W×I→Cantor) (hRecord : Measurable record)
    (instructions : Cantor→Y) (hI : Measurable instructions)
    (mask : M→W→W) (hMask : ∀ m,MeasurePreserving (mask m) μ μ)
    {δ : ℝ≥0∞} (hδ : δ≠0) :
    ∃ (n : ℕ) (table : (Fin n→Bool)→Y),
      let Q := {x | ∃ i,table (fun j=>record (x,i) j.1)≠instructions (record (x,i))}
      MeasurableSet Q ∧ ∀ m,MeasurableSet (Q∪(mask m)⁻¹'Q)∧μ (Q∪(mask m)⁻¹'Q)≤2*δ := by
  let ν := (μ.prod (finiteUniform I)).map record
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  let k := (Fintype.card I : ℝ≥0∞)
  have hk0 : k≠0 := by
    change (Fintype.card I : ℝ≥0∞)≠0
    exact_mod_cast Fintype.card_ne_zero (α:=I)
  have hkt : k≠⊤ := ENNReal.natCast_ne_top _
  have hE : δ/k≠0 := by
    rw [div_eq_mul_inv]
    exact mul_ne_zero hδ (ENNReal.inv_ne_zero.mpr hkt)
  obtain ⟨n,T,hTmeas,hT⟩:=exists_measured_finite_instruction_table ν instructions hI hE
  let B := {x | T (fun j=>x j.1)≠instructions x}
  have hBudget : k*ν B≤δ := by
    calc
      k*ν B≤k*(δ/k) := by
        have h : ν B≤δ/k := hT.le
        gcongr
      _ = δ := by rw [div_eq_mul_inv,mul_comm δ _,←mul_assoc,ENNReal.mul_inv_cancel hk0 hkt,one_mul]
  obtain ⟨hQ,_⟩:=finite_roster_any_bad_le_actual_table_error μ record hRecord hTmeas
  refine ⟨n,T,hQ,?_⟩
  intro m
  exact finite_roster_actual_table_error_under_mask μ record hRecord hTmeas (mask m) (hMask m) δ hBudget

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.exists_one_table_for_all_actual_masks



open Set Filter MeasureTheory MeasurableSpace
open scoped Classical ENNReal
noncomputable section
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.PredictionChange

/-- A Borel countable-to-one map has an explicit Borel inverse bank on
a possibly smaller conull carrier: attach a single natural-number tag
and evaluate the corresponding conditional quantile. No assertion is
made about the discarded points of the prescribed carrier. -/
theorem conull_countable_roster_finite_tag
    {W Y : Type*} [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure W) [IsFiniteMeasure μ] (F : W→Y) (hF : Measurable F)
    (G : Set W) (hG : MeasurableSet G) (hG₀ : μ Gᶜ=0)
    (hCount : ∀ y,(G∩F⁻¹'{y}).Countable) :
    ∃ (C : Set W) (tag : W→ℕ) (read : ℕ→Y→W),
      C⊆G∧MeasurableSet C∧μ Cᶜ=0∧Measurable tag∧
      (∀ n,Measurable (read n))∧(∀ x∈C,read (tag x) (F x)=x)∧
      Set.InjOn (fun x=>(F x,tag x)) C := by
  classical
  let R : Set (Y×W) := {p | p.2∈G ∧ F p.2=p.1}
  have hR : MeasurableSet R := (measurable_snd hG).inter
    (measurableSet_eq_fun (hF.comp measurable_snd) measurable_fst)
  have hRC (y : Y) : (Prod.mk y ⁻¹' R).Countable := hCount y
  have hAE : ∀ᵐ x ∂μ,(F x,x)∈R := by
    have h := (measure_eq_zero_iff_ae_notMem.mp hG₀)
    filter_upwards [h] with x hx
    exact ⟨not_not.mp hx,rfl⟩
  obtain ⟨r,hr,hAll⟩ := countable_borel_observation_cover hF measurable_id hR hRC hAE
  let q (n : ℕ) : ℚ := (Encodable.decode n).getD 0
  have hq : Function.Surjective q := by
    intro t
    exact ⟨Encodable.encode t,by simp [q]⟩
  let read := r ∘ q
  let A (x : W) (n : ℕ) : Prop := read n (F x)=x
  let B (x : W) (n : ℕ) : Prop := A x n ∨ (n=0 ∧ ¬∃ k,A x k)
  have hAₘ (n : ℕ) : MeasurableSet {x | A x n} :=
    measurableSet_eq_fun ((hr (q n)).comp hF) measurable_id
  have hAvail : MeasurableSet {x : W | ∃ n,A x n} := by
    have e : {x : W | ∃ n,A x n}=⋃ n,{x | A x n} := by ext x; simp
    rw [e]
    exact MeasurableSet.iUnion hAₘ
  have hBₘ (n : ℕ) : MeasurableSet {x | B x n} := by
    by_cases en : n=0
    · convert (hAₘ n).union hAvail.compl using 1
      ext x
      change B x n ↔ (A x n ∨ ¬∃ k,A x k)
      simp [B,en]
    · simpa only [B,en,false_and,or_false] using hAₘ n
  have hExists (x : W) : ∃ n,B x n := by
    by_cases h : ∃ n,A x n
    · obtain ⟨n,hn⟩:=h
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr ⟨rfl,h⟩⟩
  let tag := fun x=>Nat.find (hExists x)
  let C := G∩{x : W | ∃ n,A x n}
  have hCm : MeasurableSet C := hG.inter hAvail
  have hC₀ : μ Cᶜ=0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    have hGood := measure_eq_zero_iff_ae_notMem.mp hG₀
    filter_upwards [hGood,hAll] with x hx hx'
    obtain ⟨s,hs⟩:=hx'
    obtain ⟨n,hn⟩:=hq s
    have hN : A x n := by
      change r (q n) (F x)=x
      rw [hn]
      exact hs.symm
    exact not_not.mpr ⟨not_not.mp hx,⟨n,hN⟩⟩
  have hRead : ∀ x∈C,read (tag x) (F x)=x := by
    intro x hx
    exact (Nat.find_spec (hExists x)).resolve_right (fun h=>h.2 hx.2)
  refine ⟨C,tag,read,inter_subset_left,hCm,hC₀,measurable_find hExists hBₘ,
    fun n=>hr (q n),hRead,?_⟩
  intro x hx y hy e
  have eF : F x=F y := congrArg Prod.fst e
  have eT : tag x=tag y := congrArg Prod.snd e
  calc x = read (tag x) (F x) := (hRead x hx).symm
       _ = y := by rw [eF,eT,hRead y hy]

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.conull_countable_roster_finite_tag

end


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.DyadicSpectralGap

/-- Read a single inverse from the actual tagged record and lift one
conull set in the uniform tape-times-slot law to simultaneous
coverage of every genuine finite slot. -/
theorem actualConullFiniteRosterTagged {W I : Type*}
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace I] [StandardBorelSpace I] [Fintype I] [Nonempty I]
    (μ : Measure W) [IsFiniteMeasure μ] (F : W×I→Cantor) (hF : Measurable F)
    (leading : W→Bool) (hLead : Measurable leading)
    (G : Set (W×I)) (hG : MeasurableSet G) (hG₀ : (μ.prod (finiteUniform I)) Gᶜ=0)
    (hCount : ∀ y,(G∩F⁻¹'{y}).Countable) :
    ∃ (C : Set W) (tag : W×I→ℕ) (read : Cantor→W×I),
      MeasurableSet C ∧ μ Cᶜ=0 ∧ Measurable tag ∧ Measurable read ∧
      let record := fun x : W×I=>taggedPhysicalRecord (leading x.1) (tag x) (F x)
      Measurable record ∧ ∀ w∈C,∀ i,
        (w,i)∈G ∧ read (record (w,i))=(w,i) ∧ record (w,i) 0=leading w := by
  obtain ⟨D,t,read0,hSub,hDMeas,hDZero,hTag,hReads,hRecover,_⟩:=
    conull_countable_roster_finite_tag (μ.prod (finiteUniform I)) F hF G hG hG₀ hCount
  let recD (x : W×I) := taggedPhysicalRecord (leading x.1) (t x) (F x)
  let read (p : Cantor) := read0 (readPhysicalTag p) (stripPhysicalTag p)
  have hRead : Measurable read :=
    measurable_record_index_dispatch readPhysicalTag_measurable _
      (fun n=>(hReads n).comp stripPhysicalTag_measurable)
  obtain ⟨hBad,hBudget⟩:=finite_roster_any_bad_le_actual_table_error μ (@id (W×I))
    measurable_id hDMeas.compl
  let B : Set W := {w | ∃ i, (w,i)∈Dᶜ}
  have hB : μ B=0 := by
    change μ B≤_ at hBudget
    rw [Measure.map_id,hDZero,mul_zero] at hBudget
    exact nonpos_iff_eq_zero.mp hBudget
  refine ⟨Bᶜ,t,read,hBad.compl,by simpa only [compl_compl] using hB,hTag,hRead,?_⟩
  refine ⟨taggedPhysicalRecord_measurable (hLead.comp measurable_fst) hTag hF,?_⟩
  intro w hw i
  have hD : (w,i)∈D := by
    by_contra hh
    exact hw ⟨i,hh⟩
  exact ⟨hSub hD,by
    change read (recD (w,i))=(w,i)
    dsimp only [read,recD]
    rw [readPhysicalTag_exact,stripPhysicalTag_exact]
    exact hRecover (w,i) hD,rfl⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Part
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

theorem physicalTapeReducesTo_trans {x y z : Cantor}
    (hx : physicalTapeReducesTo x y) (hy : physicalTapeReducesTo y z) :
    physicalTapeReducesTo x z := by
  apply physicalRecursiveIn_subst hx
  intro g hg
  have he : g=physicalTapeOracle y := hg
  exact he.symm ▸ hy

theorem physicalInterleaveTape_reassemble_left {a u w p : Cantor}
    (hL : physicalTapeReducesTo (physicalInterleaveTape a u) p)
    (hR : physicalTapeReducesTo (physicalInterleaveTape a w) p) :
    physicalTapeReducesTo (physicalInterleaveTape a (physicalInterleaveTape u w)) p := by
  exact physicalInterleaveTape_least
    (physicalTapeReducesTo_trans (physicalInterleaveTape_left_reduces a u) hL)
    (physicalInterleaveTape_least
      (physicalTapeReducesTo_trans (physicalInterleaveTape_right_reduces a u) hL)
      (physicalTapeReducesTo_trans (physicalInterleaveTape_right_reduces a w) hR))

theorem physicalInterleaveTape_firstHalf_sameTuring (a u w : Cantor) :
    physicalTapeReducesTo (physicalInterleaveTape (physicalInterleaveTape a u) w)
      (physicalInterleaveTape a (physicalInterleaveTape u w)) ∧
    physicalTapeReducesTo (physicalInterleaveTape a (physicalInterleaveTape u w))
      (physicalInterleaveTape (physicalInterleaveTape a u) w) := by
  have uA := physicalInterleaveTape_left_reduces u w
  have wA := physicalInterleaveTape_right_reduces u w
  have bL := physicalInterleaveTape_left_reduces a (physicalInterleaveTape u w)
  have bR := physicalInterleaveTape_right_reduces a (physicalInterleaveTape u w)
  have cL := physicalInterleaveTape_left_reduces (physicalInterleaveTape a u) w
  have cR := physicalInterleaveTape_right_reduces (physicalInterleaveTape a u) w
  exact ⟨physicalInterleaveTape_least (physicalInterleaveTape_least bL
      (physicalTapeReducesTo_trans uA bR)) (physicalTapeReducesTo_trans wA bR),
    physicalInterleaveTape_least
      (physicalTapeReducesTo_trans (physicalInterleaveTape_left_reduces a u) cL)
      (physicalInterleaveTape_least (physicalTapeReducesTo_trans
        (physicalInterleaveTape_right_reduces a u) cL) cR)⟩

theorem physicalInterleaveTape_swap (u w : Cantor) :
    physicalTapeReducesTo (physicalInterleaveTape u w) (physicalInterleaveTape w u) :=
  physicalInterleaveTape_least (physicalInterleaveTape_right_reduces w u)
    (physicalInterleaveTape_left_reduces w u)


end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Part
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

theorem twoRecordTarget_computable_from_one_actual_oracle
    (code : Expr) (p q : Baire) (target : Cantor) (O : Set (ℕ→.ℕ))
    (hp : ActualTotalRecursiveIn O p) (hq : ActualTotalRecursiveIn O q)
    (h : ∀ n,CertifiedTwoRecordBit code n p q (target n)) :
    ActualTotalRecursiveIn O (fun n=>(target n).toNat) := by
  have hDecoder := physicalRecursiveIn_subst (Q:=O)
    (twoRecordDecoder_recursiveIn_actual code p q) (fun g hg=>by
      rcases (show g=(fun i=>Part.some (p i)) ∨ g=(fun i=>Part.some (q i)) from hg) with e|e
      · exact e.symm ▸ hp
      · exact e.symm ▸ hq)
  have he : (fun n=>(twoRecordPartialDecode code p q n).map Bool.toNat)=
      (fun n=>Part.some ((target n).toNat)) := by
    funext n
    apply Part.eq_some_iff.mpr
    rw [Part.mem_map_iff]
    exact ⟨target n,twoRecordPartialDecode_correct code p q n (target n) (h n),rfl⟩
  rw [he] at hDecoder
  exact hDecoder

theorem compilesTape_iff_actual_recursiveIn (target oracle : Cantor) :
    CompilesTape target oracle ↔ ActualTotalRecursiveIn (oracleSet (fun i=>(oracle i).toNat))
      (fun i=>(target i).toNat) := by
  let p : Baire := fun i=>(oracle i).toNat
  let f : ℕ→.ℕ := fun i=>Part.some ((target i).toNat)
  have hf := recursiveIn_compile_exact p (f:=f)
  constructor
  · rintro ⟨c,hc⟩
    refine hf.mpr ⟨c,fun i a=>⟨?_,?_⟩⟩
    · intro ha
      have e : a=(target i).toNat := evaluates_unique ha (hc i)
      change a∈Part.some ((target i).toNat)
      exact Part.mem_some_iff.mpr e
    · intro ha
      change a∈Part.some ((target i).toNat) at ha
      rw [Part.mem_some_iff.mp ha]
      exact hc i
  · intro h
    obtain ⟨c,hc⟩:=hf.mp h
    exact ⟨c,fun i=>(hc i (target i).toNat).mpr (Part.mem_some _)⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

def actualTapeDegreeSame (x y : Cantor) : Prop :=
  physicalTapeReducesTo x y ∧ physicalTapeReducesTo y x

theorem actualTapeDegreeSame_equivalence : Equivalence actualTapeDegreeSame where
  refl _ := ⟨Nat.RecursiveIn.oracle _ rfl,Nat.RecursiveIn.oracle _ rfl⟩
  symm h := ⟨h.2,h.1⟩
  trans h g := ⟨physicalTapeReducesTo_trans h.1 g.1,physicalTapeReducesTo_trans g.2 h.2⟩

theorem actualTapeDegreeSame_borel :
    MeasurableSet {p : Cantor×Cantor | actualTapeDegreeSame p.1 p.2} := by
  rw [show {p : Cantor×Cantor | actualTapeDegreeSame p.1 p.2} =
      {p | CompilesTape p.1 p.2} ∩ {p | CompilesTape p.2 p.1} by
    ext p
    change (physicalTapeReducesTo p.1 p.2 ∧ physicalTapeReducesTo p.2 p.1) ↔
      (CompilesTape p.1 p.2 ∧ CompilesTape p.2 p.1)
    exact and_congr (compilesTape_iff_actual_recursiveIn _ _).symm
      (compilesTape_iff_actual_recursiveIn _ _).symm]
  exact (compilesTape_measurable _ _ measurable_fst measurable_snd).inter
    (compilesTape_measurable _ _ measurable_snd measurable_fst)

theorem actualTapeReducesTo_countable (p : Cantor) : {q | physicalTapeReducesTo q p}.Countable := by
  let P := fun n=>(p n).toNat
  let bank := fun n i=>decide (expressionBank (fun _=>0) n P i=1)
  apply (Set.countable_range bank).mono
  intro q h
  obtain ⟨c,hc⟩:=(compilesTape_iff_actual_recursiveIn _ _).mpr h
  have he := expressionBank_exact (fun _=>0) P c (fun n=>(q n).toNat) hc
  exact ⟨exprIndex c,by
    funext i
    change decide (expressionBank (fun _=>0) (exprIndex c) P i=1)=q i
    rw [he]
    cases hqi : q i <;> simp [hqi]⟩

theorem actualTapeDegreeSame_countable (p : Cantor) : {q | actualTapeDegreeSame p q}.Countable :=
  (actualTapeReducesTo_countable p).mono (fun _ h=>h.2)


end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Part
open InvariantsUniversality.JPCube (Cantor)

theorem prependRecordBit_relative {O : Set (ℕ→.ℕ)} (a : Bool) (p : Cantor)
    (h : ActualTotalRecursiveIn O (fun i=>(p i).toNat)) :
    ActualTotalRecursiveIn O (fun i=>(prependRecordBit a p i).toNat) := by
  apply recursiveIn_pointwise_eq
    (ActualTotalRecursiveIn.branchZero (ActualTotalRecursiveIn.id (O:=O))
      (ActualTotalRecursiveIn.const a.toNat)
      (ActualTotalRecursiveIn.comp h ActualTotalRecursiveIn.pred))
  intro n
  cases n <;> simp [prependRecordBit]

theorem unaryTaggedTail_relative {O : Set (ℕ→.ℕ)} (n : ℕ) (p : Cantor)
    (h : ActualTotalRecursiveIn O (fun i=>(p i).toNat)) :
    ActualTotalRecursiveIn O (fun i=>(unaryTaggedTail n p i).toNat) := by
  induction n with
  | zero => exact prependRecordBit_relative false p h
  | succ n ih => exact prependRecordBit_relative true (unaryTaggedTail n p) ih

theorem taggedPhysicalRecord_relative_iff {O : Set (ℕ→.ℕ)}
    (lead : Bool) (n : ℕ) (p : Cantor) :
    ActualTotalRecursiveIn O (fun i=>(taggedPhysicalRecord lead n p i).toNat) ↔
      ActualTotalRecursiveIn O (fun i=>(p i).toNat) := by
  constructor
  · intro h
    have addR (k : ℕ) : ActualTotalRecursiveIn O (fun i=>k+i) := by
      induction k with
      | zero => simpa only [Nat.zero_add] using (ActualTotalRecursiveIn.id (O:=O))
      | succ k ih =>
        convert ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.succ ih using 1
        funext i
        simp only [Function.comp_apply,Nat.succ_add]
    apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp h (addR (n+2)))
    intro j
    congr 1
    change (taggedPhysicalRecord lead n p (n+2+j)).toNat=(p j).toNat
    have he := congrFun (stripPhysicalTag_exact lead n p) j
    simpa only [stripPhysicalTag,readPhysicalTag_exact] using congrArg Bool.toNat he
  · intro h
    exact prependRecordBit_relative lead _ (unaryTaggedTail_relative n p h)

end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open scoped Classical ENNReal
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open FreeGroupColumn

noncomputable def rosterHeavy {W : Type*} (child : Fin 64→W→W) (A : Set W) : Set W :=
  {w | 32≤childOccupancy child A w}

noncomputable def rosterDecoderFailure {W C : Type*} (advance : C→C)
    (child : Fin 64→W→W) (parentBad : C→Set W) : ℕ→C→Set W
  | 0,c => parentBad c
  | n+1,c => parentBad c ∪ rosterHeavy child (rosterDecoderFailure advance child parentBad n (advance c))

theorem rosterHeavy_mono {W : Type*} (child : Fin 64→W→W) :
    Monotone (rosterHeavy child) := by
  intro A B h w hw
  change 32≤childOccupancy child A w at hw
  change 32≤childOccupancy child B w
  apply hw.trans
  unfold childOccupancy
  apply Finset.card_le_card
  intro s hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h (Finset.mem_filter.mp hs).2⟩

theorem rosterDecoderFailure_mono {W C : Type*} (advance : C→C)
    (child : Fin 64→W→W) (parentBad : C→Set W) (c : C) :
    Monotone (fun n=>rosterDecoderFailure advance child parentBad n c) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing c with
  | zero => exact subset_union_left
  | succ n ih =>
    exact union_subset_union subset_rfl (rosterHeavy_mono child (ih (advance c)))

theorem rosterDecoderFailure_measurable {W C : Type*} [MeasurableSpace W]
    (advance : C→C) (child : Fin 64→W→W) (parentBad : C→Set W)
    (hm : ∀ s,Measurable (child s)) (hP : ∀ c,MeasurableSet (parentBad c)) (n : ℕ) (c : C) :
    MeasurableSet (rosterDecoderFailure advance child parentBad n c) := by
  induction n generalizing c with
  | zero => exact hP c
  | succ n ih =>
    exact (hP c).union ((measurable_childOccupancy child hm _ (ih (advance c)))
      (measurableSet_Ici : MeasurableSet (Ici (32:ℕ))))

/-- The measured bad events are Borel envelopes: this proof never
tests failure of an unbounded program. One common event controls
every actual query at both original parents. -/
theorem rosterDecoderFailure_budget {W C : Type*} [MeasurableSpace W]
    (advance : C→C) (child : Fin 64→W→W) (parentBad : C→Set W)
    (hm : ∀ s,Measurable (child s)) (hP : ∀ c,MeasurableSet (parentBad c))
    (μ : Measure W) {δ : ℝ≥0∞} (hδ : 4*δ≤1/8)
    (hBudget : ∀ c,μ (parentBad c)≤2*δ)
    (expand : ∀ A,MeasurableSet A → μ A≤1/8 → μ (rosterHeavy child A)≤μ A/2)
    (c : C) :
    μ (⋃ n,rosterDecoderFailure advance child parentBad n c)≤4*δ := by
  have htwo : 2*δ+2*δ=4*δ := by
    calc
      2*δ+2*δ=(2+2)*δ := (add_mul _ _ _).symm
      _=4*δ := by norm_num
  have half : (4*δ)/2≤2*δ := by
    apply (ENNReal.div_le_iff (by norm_num) (by simp)).2
    calc
      4*δ=(2*2)*δ := by norm_num
      _=(2*δ)*2 := by ac_rfl
      _≤_ := le_rfl
  have hbound : ∀ n c,μ (rosterDecoderFailure advance child parentBad n c)≤4*δ := by
    intro n
    induction n with
    | zero =>
      intro c
      exact (hBudget c).trans (by rw [←htwo]; exact le_add_right le_rfl)
    | succ n ih =>
      intro c
      let A := rosterDecoderFailure advance child parentBad n (advance c)
      have hA := ih (advance c)
      have hv := expand A (rosterDecoderFailure_measurable advance child parentBad hm hP n (advance c))
        (hA.trans hδ)
      change μ (parentBad c∪rosterHeavy child A)≤4*δ
      rw [←htwo]
      refine (measure_union_le _ _).trans (add_le_add (hBudget c) (hv.trans ?_))
      exact (ENNReal.div_le_div_right hA 2).trans half
  rw [(rosterDecoderFailure_mono advance child parentBad c).measure_iUnion]
  exact iSup_le fun n=>hbound n c

theorem rosterDecoder_same_clock_certificates {W C I : Type*}
    (advance : C→C) (child : Fin 64→W→W) (mask : C→W→W)
    (parentBad : C→Set W) (record : W×I→Cantor) (target : C→ℕ→Bool)
    (hTarget : ∀ c n,target (advance c) n=target c (n+1))
    (code : Expr)
    (lead : ∀ c w i j,w∉parentBad c →
      Bool.xor (record (w,i) 0) (record (mask c w,j) 0)=target c 0)
    (read : ∀ c w i j s,w∉parentBad c → ∃ a b : I,
      (∀ t, Evaluates (fun n=>(record (w,i) n).toNat) code (Nat.pair s.val t)
        (record (child s w,a) t).toNat) ∧
      (∀ t, Evaluates (fun n=>(record (mask c w,j) n).toNat) code (Nat.pair s.val t)
        (record (mask (advance c) (child s w),b) t).toNat))
    (n : ℕ) (c : C) (w : W) (i j : I) (h : w∉rosterDecoderFailure advance child parentBad n c) :
    CertifiedTwoRecordBit code n (fun k=>(record (w,i) k).toNat)
      (fun k=>(record (mask c w,j) k).toNat) (target c n) := by
  classical
  induction n generalizing c w i j with
  | zero =>
    exact ⟨record (w,i) 0,record (mask c w,j) 0,rfl,rfl,(lead c w i j h).symm⟩
  | succ n ih =>
    let A := rosterDecoderFailure advance child parentBad n (advance c)
    have hBad : w∉parentBad c := fun hh=>h (Or.inl hh)
    have hLow : childOccupancy child A w<32 := lt_of_not_ge (fun hh=>h (Or.inr hh))
    let good := Finset.univ.filter (fun s : Fin 64=>child s w∉A)
    have hNum : childOccupancy child A w+good.card=64 := by
      simpa only [childOccupancy,good,Finset.card_univ,Fintype.card_fin] using
        (Finset.univ : Finset (Fin 64)).card_filter_add_card_filter_not (fun s=>child s w∈A)
    have hGood : 33≤good.card := by omega
    change 33≤(Finset.univ.filter _).card
    refine hGood.trans (Finset.card_le_card ?_)
    intro s hs
    have hg : child s w∉A := (Finset.mem_filter.mp (show s∈Finset.univ.filter
      (fun s : Fin 64=>child s w∉A) from hs)).2
    obtain ⟨a,b,hL,hR⟩:=read c w i j s hBad
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (fun t=>(record (child s w,a) t).toNat),
      (fun t=>(record (mask (advance c) (child s w),b) t).toNat),hL,hR,?_⟩
    rw [←hTarget c n]
    exact ih (advance c) (child s w) a b hg

end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open scoped Classical ENNReal
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter4.Eggleston (cantorXorShift cantorBitXor)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open FreeGroupColumn

/-- One common lazy program for both roots, on the original tape law.
The measurable instructions come from genuine child records, not
decidability of halting. The discarded sources are null independently
of the fixed mask. -/
theorem actualPhysicalRoster_common_decoder {I : Type*} [MeasurableSpace I] [Fintype I]
    [Nonempty I] [MeasurableSingletonClass I]
    (e : ℕ≃ℤ×PhysicalColumnGroup) (r : Fin 64≃PhysicalLetter)
    (record : Cantor×I→Cantor) (hR : Measurable record)
    (instruction : Cantor→Fin 64→ℕ) (hI : Measurable instruction)
    (N : Set Cantor) (hN : MeasurableSet N) (hN₀ : fairHaar N=0)
    (hLead : ∀ w∉N,∀ i,record (w,i) 0=w (e.symm (0,1)))
    (hChildren : ∀ w∉N,∀ i s,∃ j,
      MatchesTape (exprAt (instruction (record (w,i)) s)) (record (w,i))
        (record (physicalFreeGroupChild e (r s) w,j)))
    {δ : ℝ≥0∞} (hδ₀ : δ≠0) (hδ : 4*δ≤1/8) :
    ∃ (code : Expr) (failure : PhysicalRowMask→Set Cantor),
      ∀ c,MeasurableSet (failure c) ∧ fairHaar (failure c)≤4*δ ∧
        N ∪ (physicalRosterMask e c)⁻¹'N ⊆ failure c ∧ ∀ w∉failure c,∀ i j n,
          CertifiedTwoRecordBit code n (fun k=>(record (w,i) k).toNat)
            (fun k=>(record (physicalRosterMask e c w,j) k).toNat)
            (physicalRosterMaskBit c n) := by
  let mask := physicalRosterMask e
  let child := fun s : Fin 64=>physicalFreeGroupChild e (r s)
  have hM (c : PhysicalRowMask) : MeasurePreserving (mask c) fairHaar fairHaar :=
    physicalRosterMask_preserves e c
  have hCh (s : Fin 64) : Measurable (child s) := (physicalFreeGroupChild_preserves e (r s)).measurable
  obtain ⟨k,T,hQ,hPaired⟩:=exists_one_table_for_all_actual_masks fairHaar record hR
    instruction hI mask hM hδ₀
  let Q := {x | ∃ i,T (fun j=>record (x,i) j.1)≠instruction (record (x,i))}
  let bad (c : PhysicalRowMask) := (Q ∪ (mask c)⁻¹'Q) ∪ (N ∪ (mask c)⁻¹'N)
  have hBad (c : PhysicalRowMask) : MeasurableSet (bad c) :=
    (hPaired c).1.union (hN.union ((hM c).measurable hN))
  have hNull (c : PhysicalRowMask) : fairHaar (N∪(mask c)⁻¹'N)=0 := by
    have hn' : fairHaar ((mask c)⁻¹'N)=0 := by
      rw [←Measure.map_apply (hM c).measurable hN,(hM c).map_eq,hN₀]
    apply nonpos_iff_eq_zero.mp
    simpa only [hN₀,hn',zero_add] using measure_union_le (μ:=fairHaar) N ((mask c)⁻¹'N)
  have hBudget (c : PhysicalRowMask) : fairHaar (bad c)≤2*δ := by
    refine (measure_union_le (μ:=fairHaar) _ _).trans ?_
    rw [hNull,add_zero]
    exact (hPaired c).2
  let code := compileFiniteReadoutTable (fun word s=>exprAt (T word s))
  let level := rosterDecoderFailure physicalRosterMaskShift child bad
  let failure := fun c=>⋃ n,level n c
  have calibrate (w : Cantor) (hQw : w∉Q) (hNw : w∉N) (i : I) (s : Fin 64) : ∃ j,
      ∀ t,Evaluates (fun k=>(record (w,i) k).toNat) code (Nat.pair s.val t)
        (record (child s w,j) t).toNat := by
    have hEq : T (fun j=>record (w,i) j.1)=instruction (record (w,i)) := by
      by_contra h
      exact hQw ⟨i,h⟩
    obtain ⟨j,hj⟩:=hChildren w hNw i s
    refine ⟨j,fun t=>(evaluates_compileFiniteReadoutTable (record (w,i)) _ s t _).mpr ?_⟩
    rw [hEq]
    exact hj t
  have hLeadPair (c : PhysicalRowMask) (w : Cantor) (i j : I) (hw : w∉bad c) :
      Bool.xor (record (w,i) 0) (record (mask c w,j) 0)=physicalRosterMaskBit c 0 := by
    have hl : w∉N := fun h=>hw (Or.inr (Or.inl h))
    have hr : mask c w∉N := fun h=>hw (Or.inr (Or.inr h))
    rw [hLead w hl i,hLead (mask c w) hr j]
    simp only [mask,physicalRosterMask,cantorXorShift,physicalRowMaskTape,Equiv.apply_symm_apply,
      physicalRosterMaskBit,Nat.cast_zero]
    cases w (e.symm (0,1)) <;> cases c 0 <;> simp [cantorBitXor]
  have hChildPair (c : PhysicalRowMask) (w : Cantor) (i j : I) (s : Fin 64) (hw : w∉bad c) :
      ∃ a b : I,
        (∀ t, Evaluates (fun n=>(record (w,i) n).toNat) code (Nat.pair s.val t)
          (record (child s w,a) t).toNat) ∧
        (∀ t, Evaluates (fun n=>(record (mask c w,j) n).toNat) code (Nat.pair s.val t)
          (record (mask (physicalRosterMaskShift c) (child s w),b) t).toNat) := by
    obtain ⟨a,ha⟩:=calibrate w (fun h=>hw (Or.inl (Or.inl h))) (fun h=>hw (Or.inr (Or.inl h))) i s
    obtain ⟨b,hb⟩:=calibrate (mask c w) (fun h=>hw (Or.inl (Or.inr h)))
      (fun h=>hw (Or.inr (Or.inr h))) j s
    refine ⟨a,b,ha,?_⟩
    simpa only [child,mask,physicalRosterMask_correct] using hb
  refine ⟨code,failure,fun c=>⟨MeasurableSet.iUnion fun n=>
    rosterDecoderFailure_measurable physicalRosterMaskShift child bad hCh hBad n c,?_,?_,?_⟩⟩
  · exact rosterDecoderFailure_budget physicalRosterMaskShift child bad hCh hBad fairHaar hδ hBudget
      (fun A mA hA=>printed_physical_free_group_expansion_fin64_831 e r A mA hA) c
  · intro w hw
    exact mem_iUnion.mpr ⟨0,Or.inr hw⟩
  · intro w hw i j n
    exact rosterDecoder_same_clock_certificates physicalRosterMaskShift child mask bad record
      physicalRosterMaskBit physicalRosterMaskBit_shift code hLeadPair hChildPair n c w i j
      (fun h=>hw (mem_iUnion.mpr ⟨n,h⟩))

end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open scoped Classical ENNReal
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

private theorem taggedActualRecord_reduces {p q : Cantor} {a c : Bool} {m n : ℕ}
    (h : physicalTapeReducesTo p q) :
    physicalTapeReducesTo (taggedPhysicalRecord a m p) (taggedPhysicalRecord c n q) := by
  have hQ : physicalTapeReducesTo q (taggedPhysicalRecord c n q) :=
    (taggedPhysicalRecord_relative_iff c n q).mp (Nat.RecursiveIn.oracle _ rfl)
  exact (taggedPhysicalRecord_relative_iff a m p).mpr (physicalTapeReducesTo_trans h hQ)

/-- The literal fixed-base conclusion used twice in the independent
half proof. Input is the actual finite residual roster after the
native Borel countable-fibre theorem. -/
theorem actual_countable_roster_all_slots_compute_base {I : Type*}
    [MeasurableSpace I] [StandardBorelSpace I] [Fintype I] [Nonempty I]
    (b : Cantor) (R : Cantor×I→Cantor) (hR : Measurable R) (G : Set (Cantor×I))
    (hG : MeasurableSet G) (hG₀ : (fairHaar.prod (finiteUniform I)) Gᶜ=0)
    (hCount : ∀ y,(G∩R⁻¹'{y}).Countable)
    (hMatch : ∀ w z,(∀ i,(w,i)∈G) → (∀ i,(z,i)∈G) →
       physicalTapeReducesTo (physicalInterleaveTape b z) (physicalInterleaveTape b w) →
       physicalTapeReducesTo (physicalInterleaveTape b w) (physicalInterleaveTape b z) →
       ∀ i,∃ j,physicalTapeReducesTo (R (z,j)) (R (w,i))) :
    ∀ᵐ w ∂fairHaar,∀ i,physicalTapeReducesTo b (R (w,i)) := by
  let e := physicalArithmeticAddress
  let r : Fin 64≃PhysicalLetter := Fintype.equivOfCardEq (by
    simp [PhysicalLetter,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool])
  let lead : Cantor→Bool := fun w=>w (e.symm (0,1))
  obtain ⟨C,tag,inv,hC,hC₀,hTag,hInv,hRecord,hGood⟩:=actualConullFiniteRosterTagged
    fairHaar R hR lead (measurable_pi_apply _) G hG hG₀ hCount
  let record := fun x : Cantor×I=>taggedPhysicalRecord (lead x.1) (tag x) (R x)
  let child := fun s : Fin 64=>physicalFreeGroupChild e (r s)
  let N := Cᶜ∪⋃ s,(child s)⁻¹'Cᶜ
  have hMove (s : Fin 64) : MeasurePreserving (child s) fairHaar fairHaar :=
    physicalFreeGroupChild_preserves e (r s)
  have hN : MeasurableSet N := hC.compl.union
    (MeasurableSet.iUnion fun s=>(hMove s).measurable hC.compl)
  have hN₀ : fairHaar N=0 := by
    apply measure_union_null hC₀
    apply measure_iUnion_null fun s=>?_
    rw [←Measure.map_apply (hMove s).measurable hC.compl,(hMove s).map_eq,hC₀]
  have baseGood {w : Cantor} (hw : w∉N) : w∈C := by
    by_contra hn
    exact hw (Or.inl hn)
  have childGood {w : Cantor} (hw : w∉N) (s : Fin 64) : child s w∈C := by
    by_contra hn
    exact hw (Or.inr (mem_iUnion.mpr ⟨s,hn⟩))
  obtain ⟨inst,hInst,hCorrect⟩:=exists_instruction_indices_on_actual_records record hRecord inv hInv
    child (fun s=>(hMove s).measurable)
  have childTape (w : Cantor) (hw : w∉N) (i : I) (s : Fin 64) : ∃ j,
      MatchesTape (exprAt (inst (record (w,i)) s)) (record (w,i)) (record (child s w,j)) := by
    refine hCorrect w i (hGood w (baseGood hw) i).2.1 s ?_
    obtain ⟨hL,hR⟩:=physicalArithmeticShift_join_sameTuring b w (r s)
    obtain ⟨j,hj⟩:=hMatch w (child s w) (fun t=>(hGood w (baseGood hw) t).1)
      (fun t=>(hGood _ (childGood hw s) t).1) hL hR i
    have hh : physicalTapeReducesTo (record (child s w,j)) (record (w,i)) :=
      taggedActualRecord_reduces hj
    obtain ⟨code,hCode⟩:=(compilesTape_iff_actual_recursiveIn _ _).mpr hh
    exact ⟨j,code,hCode⟩
  apply ae_of_arbitrary_small_decoder_failure fairHaar
    (fun w=>∀ i,physicalTapeReducesTo b (R (w,i))) (ε₀:=1/32) (by norm_num)
  intro ε hε hε'
  have hPos : ENNReal.ofReal ε≠0 := fun h=>not_le.mpr hε (ENNReal.ofReal_eq_zero.mp h)
  have hEPS : (4:ℝ≥0∞)*ENNReal.ofReal ε≤1/8 := by
    rw [←ENNReal.ofReal_ofNat 4,←ENNReal.ofReal_mul (by norm_num : 0≤(4:ℝ))]
    have h8 : ENNReal.ofReal (1/8:ℝ)=1/8 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
    rw [←h8]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨code,E,hE⟩:=actualPhysicalRoster_common_decoder e r record hRecord inst hInst N hN hN₀
    (fun w hw i=>(hGood w (baseGood hw) i).2.2) childTape hPos hEPS
  let c := physicalRosterInitialMask b
  obtain ⟨_,hMass,hSub,hCert⟩:=hE c
  refine (measure_mono ?_).trans hMass
  intro w hw
  by_contra hwE
  let z := physicalRosterMask e c w
  have hwN : w∉N := fun hn=>hwE (hSub (Or.inl hn))
  have hzN : z∉N := fun hn=>hwE (hSub (Or.inr hn))
  obtain ⟨hzW,hwZ⟩:=physicalArithmeticMask_join_sameTuring b w
  apply hw
  intro i
  obtain ⟨j,hj⟩:=hMatch w z (fun t=>(hGood w (baseGood hwN) t).1)
    (fun t=>(hGood z (baseGood hzN) t).1) hzW hwZ i
  let O : Set (ℕ→.ℕ) := {physicalTapeOracle (R (w,i))}
  have hp : ActualTotalRecursiveIn O (fun k=>(record (w,i) k).toNat) :=
    (taggedPhysicalRecord_relative_iff (lead w) (tag (w,i)) (R (w,i))).mpr
      (Nat.RecursiveIn.oracle _ rfl)
  have hq : ActualTotalRecursiveIn O (fun k=>(record (z,j) k).toNat) :=
    (taggedPhysicalRecord_relative_iff (lead z) (tag (z,j)) (R (z,j))).mpr hj
  exact twoRecordTarget_computable_from_one_actual_oracle code _ _ b O hp hq
    (fun n=>by simpa only [c,physicalRosterInitialMask_bits] using hCert w hwE i j n)

end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter8.MissingMass (split join join_split join_continuous split_measurePreserving)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

/-- The two independent physical coordinates must be read for the
same original record. There is no independent recoupling of labels. -/
theorem actualRoster_assemble_independent_halves {I : Type*}
    [MeasurableSpace I] [Fintype I] (a : Cantor)
    (record : Cantor×I→Cantor) (hR : Measurable record)
    (hLeft : ∀ᵐ u ∂fairHaar,∀ᵐ w ∂fairHaar,∀ i,
      CompilesTape (join (a,u)) (record (join (u,w),i)))
    (hRight : ∀ᵐ w ∂fairHaar,∀ᵐ u ∂fairHaar,∀ i,
      CompilesTape (join (a,w)) (record (join (u,w),i)))
    (combine : ∀ u w p,CompilesTape (join (a,u)) p → CompilesTape (join (a,w)) p →
      CompilesTape (join (a,join (u,w))) p) :
    ∀ᵐ z ∂fairHaar,∀ i,CompilesTape (join (a,z)) (record (z,i)) := by
  have q (i : I) : Measurable (fun z : Cantor×Cantor=>record (join z,i)) :=
    hR.comp (join_continuous.measurable.prodMk measurable_const)
  have hp₁ : Measurable (fun z : Cantor×Cantor=>join (a,z.1)) :=
    join_continuous.measurable.comp (measurable_const.prodMk measurable_fst)
  have hp₂ : Measurable (fun z : Cantor×Cantor=>join (a,z.2)) :=
    join_continuous.measurable.comp (measurable_const.prodMk measurable_snd)
  have hm₁ : MeasurableSet {z : Cantor×Cantor | ∀ i,CompilesTape
      (join (a,z.1)) (record (join z,i))} := by
    rw [show {z : Cantor×Cantor | ∀ i,CompilesTape
        (join (a,z.1)) (record (join z,i))} = ⋂ i,{z | CompilesTape
        (join (a,z.1)) (record (join z,i))} by ext z; simp]
    exact MeasurableSet.iInter fun i=>compilesTape_measurable _ _ hp₁ (q i)
  have hm₂ : MeasurableSet {z : Cantor×Cantor | ∀ i,CompilesTape
      (join (a,z.2)) (record (join z,i))} := by
    rw [show {z : Cantor×Cantor | ∀ i,CompilesTape
        (join (a,z.2)) (record (join z,i))} = ⋂ i,{z | CompilesTape
        (join (a,z.2)) (record (join z,i))} by ext z; simp]
    exact MeasurableSet.iInter fun i=>compilesTape_measurable _ _ hp₂ (q i)
  have hl := (Measure.ae_prod_iff_ae_ae hm₁).mpr hLeft
  have hr := (Measure.ae_prod_iff_ae_ae hm₂).mpr
    ((Measure.ae_ae_comm hm₂).mpr hRight)
  have hh : ∀ᵐ z ∂fairHaar.prod fairHaar,∀ i,CompilesTape
      (join (a,join z)) (record (join z,i)) := by
    filter_upwards [hl,hr] with z hx hy
    exact fun i=>combine z.1 z.2 (record (join z,i)) (hx i) (hy i)
  have hh' := split_measurePreserving.quasiMeasurePreserving.ae hh
  exact hh'.mono fun z h=>by simpa only [join_split] using h

end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Part
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

theorem actualRoster_assemble_independent_degrees {I : Type*}
    [MeasurableSpace I] [Fintype I] (a : Cantor)
    (record : Cantor×I→Cantor) (hR : Measurable record)
    (hLeft : ∀ᵐ u ∂fairHaar,∀ᵐ w ∂fairHaar,∀ i,
      CompilesTape (join (a,u)) (record (join (u,w),i)))
    (hRight : ∀ᵐ w ∂fairHaar,∀ᵐ u ∂fairHaar,∀ i,
      CompilesTape (join (a,w)) (record (join (u,w),i))) :
    ∀ᵐ z ∂fairHaar,∀ i,physicalTapeReducesTo (join (a,z)) (record (z,i)) := by
  have h := actualRoster_assemble_independent_halves a record hR hLeft hRight
    (fun u w p hU hW=>(compilesTape_iff_actual_recursiveIn _ _).mpr
      (physicalInterleaveTape_reassemble_left
        ((compilesTape_iff_actual_recursiveIn _ _).mp hU)
        ((compilesTape_iff_actual_recursiveIn _ _).mp hW)))
  exact h.mono fun z hz i=>(compilesTape_iff_actual_recursiveIn _ _).mp (hz i)

end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter Function MeasureTheory
open scoped Classical ENNReal
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter8.MissingMass
  (split join split_join join_split split_continuous join_continuous split_fair_independent)
open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

private theorem actualWidthPairJoin_measurePreserving :
    MeasurePreserving Chapter8.MissingMass.join (fairHaar.prod fairHaar) fairHaar := by
  refine ⟨join_continuous.measurable,?_⟩
  change Measure.map Chapter8.MissingMass.join Chapter8.ClassHitTests.fairPair=fairHaar
  rw [←split_fair_independent,Measure.map_map join_continuous.measurable split_continuous.measurable,
    show Chapter8.MissingMass.join ∘ split=id from funext join_split,Measure.map_id]

def actualFixedSection (side : Bool) (u w : Cantor) : Cantor :=
  if side then join (w,u) else join (u,w)

theorem actualFixedSection_measurable (side : Bool) (u : Cantor) :
    Measurable (actualFixedSection side u) := by
  cases side
  · exact join_continuous.measurable.comp (measurable_const.prodMk measurable_id)
  · exact join_continuous.measurable.comp (measurable_id.prodMk measurable_const)

theorem actualFixedSection_injective (side : Bool) (u : Cantor) :
    Injective (actualFixedSection side u) := by
  intro w z h
  cases side
  · change join (u,w)=join (u,z) at h
    simpa only [split_join] using congrArg (fun x=>(split x).2) h
  · change join (w,u)=join (z,u) at h
    simpa only [split_join] using congrArg (fun x=>(split x).1) h

theorem actualFixedSection_same_degree (side : Bool) (a u w : Cantor) :
    actualTapeDegreeSame (physicalInterleaveTape (physicalInterleaveTape a u) w)
      (physicalInterleaveTape a (actualFixedSection side u w)) := by
  cases side
  · exact physicalInterleaveTape_firstHalf_sameTuring a u w
  · exact actualTapeDegreeSame_equivalence.trans (physicalInterleaveTape_firstHalf_sameTuring a u w)
      ⟨physicalInterleaveTape_fixedBase_mono (physicalInterleaveTape_swap u w),
        physicalInterleaveTape_fixedBase_mono (physicalInterleaveTape_swap w u)⟩

theorem actualFixedSection_ae (side : Bool) (P : Cantor→Prop) (h : ∀ᵐ w ∂fairHaar,P w) :
    ∀ᵐ u ∂fairHaar,∀ᵐ w ∂fairHaar,P (actualFixedSection side u w) := by
  have h0 : ∀ᵐ uv ∂fairHaar.prod fairHaar,P (Chapter8.MissingMass.join uv) :=
    actualWidthPairJoin_measurePreserving.quasiMeasurePreserving.ae h
  cases side
  · exact Measure.ae_ae_of_ae_prod h0
  · exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h0)

theorem actualRoster_countable_fibres_two_halves {I : Type*}
    [MeasurableSpace I] [StandardBorelSpace I] [Fintype I] [Nonempty I]
    (a : Cantor) (D : Cantor×I→Cantor) (hD : Measurable D)
    (G : Set Cantor) (hGm : MeasurableSet G) (hG₀ : fairHaar Gᶜ=0)
    (hMatch : ∀ w∈G,∀ z∈G,actualTapeDegreeSame
        (physicalInterleaveTape a w) (physicalInterleaveTape a z) →
        ∀ i,∃ j,actualTapeDegreeSame (D (w,i)) (D (z,j)))
    (C : Set (Cantor×I)) (hCm : MeasurableSet C)
    (hC₀ : (fairHaar.prod (finiteUniform I)) Cᶜ=0)
    (hCount : ∀ y,(C∩D⁻¹'{y}).Countable) :
    ∀ᵐ z ∂fairHaar,∀ i,physicalTapeReducesTo (physicalInterleaveTape a z) (D (z,i)) := by
  let V := {z | z∈G ∧ ∀ i,(z,i)∈C}
  have hVm : MeasurableSet V := by
    rw [show V=G ∩ ⋂ i : I,(fun z=>(z,i)) ⁻¹' C by ext z; simp [V]]
    exact hGm.inter (MeasurableSet.iInter fun _=>measurable_prodMk_right hCm)
  have hCforall : ∀ᵐ z ∂fairHaar,∀ i,(z,i)∈C := by
    obtain ⟨_,hBound⟩:=finite_roster_any_bad_le_actual_table_error fairHaar
      (@id (Cantor×I)) measurable_id hCm.compl
    change fairHaar {z : Cantor | ∃ i : I, (z,i)∈Cᶜ}≤_ at hBound
    rw [Measure.map_id,hC₀,mul_zero] at hBound
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp hBound)] with z hz
    intro i
    exact not_not.mp fun hi=>hz ⟨i,hi⟩
  have hG : ∀ᵐ z ∂fairHaar,z∈G :=
    (measure_eq_zero_iff_ae_notMem.mp hG₀).mono fun _ h=>not_not.mp h
  have hV : ∀ᵐ z ∂fairHaar,z∈V := hG.and hCforall
  have aHalf (side : Bool) :
      ∀ᵐ u ∂fairHaar,∀ᵐ w ∂fairHaar,∀ i,
        CompilesTape (physicalInterleaveTape a u) (D (actualFixedSection side u w,i)) := by
    filter_upwards [actualFixedSection_ae side (fun z=>z∈V) hV] with u hu
    let map : Cantor×I→Cantor×I := fun t=>(actualFixedSection side u t.1,t.2)
    let R := D∘map
    have hMap : Measurable map :=
      ((actualFixedSection_measurable side u).comp measurable_fst).prodMk measurable_snd
    have hMapI : Injective map := by
      intro x y h
      have h₁ : actualFixedSection side u x.1=actualFixedSection side u y.1 :=
        congrArg (fun z : Cantor×I=>z.1) h
      have h₂ := congrArg (fun z : Cantor×I=>z.2) h
      change x.2=y.2 at h₂
      exact Prod.ext ((actualFixedSection_injective side u) h₁) h₂
    let C₀ := {t : Cantor×I | actualFixedSection side u t.1∈V}
    have hM : MeasurableSet C₀ := ((actualFixedSection_measurable side u).comp measurable_fst) hVm
    have hZ : (fairHaar.prod (finiteUniform I)) C₀ᶜ=0 := by
      have hAE : ∀ᵐ t ∂fairHaar.prod (finiteUniform I),t∈C₀ :=
        Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hu
      exact ae_iff.mp hAE
    have hFib (y : Cantor) : (C₀∩R⁻¹'{y}).Countable := by
      apply ((hCount y).preimage hMapI).mono
      intro p hp
      exact ⟨hp.1.2 p.2,hp.2⟩
    let b := physicalInterleaveTape a u
    have hh := actual_countable_roster_all_slots_compute_base b R (hD.comp hMap) C₀ hM hZ hFib
      (fun w z hW hZ hForward hBackward i=>by
        have hw : actualFixedSection side u w∈V := hW i
        have hz : actualFixedSection side u z∈V := hZ i
        have hE := actualTapeDegreeSame_equivalence.trans
          (actualTapeDegreeSame_equivalence.symm (actualFixedSection_same_degree side a u w))
          (actualTapeDegreeSame_equivalence.trans (show actualTapeDegreeSame
              (physicalInterleaveTape b w) (physicalInterleaveTape b z) from ⟨hBackward,hForward⟩)
            (actualFixedSection_same_degree side a u z))
        obtain ⟨j,hj⟩:=hMatch (actualFixedSection side u w) hw.1 (actualFixedSection side u z) hz.1 hE i
        exact ⟨j,hj.2⟩)
    exact hh.mono fun w hw i=>(compilesTape_iff_actual_recursiveIn _ _).mpr (hw i)
  exact actualRoster_assemble_independent_degrees a D hD (aHalf false) (aHalf true)

end InvariantsUniversality.InvariantChoice.FiniteSlices

#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.rosterDecoderFailure_budget
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.rosterDecoder_same_clock_certificates
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.actualPhysicalRoster_common_decoder
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.actual_countable_roster_all_slots_compute_base
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.actualRoster_countable_fibres_two_halves

end ActualIndependentDecoderStock



namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap

/-- The one-bit state for the actual 2-adic addition or subtraction
of the two real columns. -/
def dyadicNextCarry (sub a b c : Bool) : Bool :=
  if sub then decide (a.toNat < b.toNat+c.toNat)
  else decide (2≤a.toNat+b.toNat+c.toNat)

def dyadicBitCarry (sub : Bool) (a b : ℕ→Bool) : ℕ→Bool
  | 0=>false
  | n+1=>dyadicNextCarry sub (a n) (b n) (dyadicBitCarry sub a b n)

def dyadicCarryTape (sub : Bool) (a b : ℕ→Bool) : ℕ→Bool :=
  fun n=>Bool.xor (a n) (Bool.xor (b n) (dyadicBitCarry sub a b n))

theorem dyadic_add_bit_balance (a b c : Bool) :
    a.toNat+b.toNat+c.toNat =
      (Bool.xor a (Bool.xor b c)).toNat+2*(dyadicNextCarry false a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem dyadic_sub_bit_balance (a b c : Bool) :
    a.toNat+2*(dyadicNextCarry true a b c).toNat =
      b.toNat+c.toNat+(Bool.xor a (Bool.xor b c)).toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem dyadicResidue_val_zero (a : ℕ→Bool) : (dyadicResidue a 0).val=0 := by
  have h : (dyadicResidue a 0).val<1 := ZMod.val_lt _
  omega

theorem dyadicResidue_val_succ (a : ℕ→Bool) (n : ℕ) :
    (dyadicResidue a (n+1)).val=(dyadicResidue a n).val+(2^n)*((a n).toNat) := by
  let x := dyadicResidue a (n+1)
  have hP := congrArg ZMod.val (dyadicResidue_coherent a (Nat.le_succ n))
  rw [dyadicReduce_val] at hP
  have hB := congrArg ZMod.val (dyadicHighDigit_residue n a)
  have hDiv : x.val/(2^n)<2 := dyadicHighDigit_div_lt n x
  have hBit : x.val/(2^n)=(a n).toNat := by
    change ((x.val/(2^n) : ℕ) : ZMod 2).val = ((a n).toNat : ZMod 2).val at hB
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hDiv,ZMod.val_natCast,
      Nat.mod_eq_of_lt (by cases a n <;> decide)] at hB
    exact hB
  change x.val=(dyadicResidue a n).val+2^n*(a n).toNat
  rw [←hP,←hBit]
  exact (Nat.mod_add_div _ _).symm

theorem dyadic_add_prefix_balance (a b : ℕ→Bool) (n : ℕ) :
    (dyadicResidue a n).val+(dyadicResidue b n).val =
      (dyadicResidue (dyadicCarryTape false a b) n).val+2^n*(dyadicBitCarry false a b n).toNat := by
  induction n with
  | zero => simp [dyadicResidue_val_zero,dyadicBitCarry]
  | succ n ih =>
    have he := congrArg (fun z : ℕ=>2^n*z) (dyadic_add_bit_balance (a n) (b n)
      (dyadicBitCarry false a b n))
    simp only [Nat.mul_add] at he
    simp only [dyadicResidue_val_succ,pow_succ,Nat.mul_assoc,dyadicCarryTape,dyadicBitCarry]
    omega

theorem dyadic_sub_prefix_balance (a b : ℕ→Bool) (n : ℕ) :
    (dyadicResidue a n).val+2^n*(dyadicBitCarry true a b n).toNat =
      (dyadicResidue b n).val+(dyadicResidue (dyadicCarryTape true a b) n).val := by
  induction n with
  | zero => simp [dyadicResidue_val_zero,dyadicBitCarry]
  | succ n ih =>
    have he := congrArg (fun z : ℕ=>2^n*z) (dyadic_sub_bit_balance (a n) (b n)
      (dyadicBitCarry true a b n))
    simp only [Nat.mul_add] at he
    simp only [dyadicResidue_val_succ,pow_succ,Nat.mul_assoc,dyadicCarryTape,dyadicBitCarry]
    omega

/-- Prefix certificate for the literal output, modulo each genuine
dyadic finite quotient. It is valid for every real input column. -/
theorem dyadicCarryTape_add_residue (a b : ℕ→Bool) (n : ℕ) :
    dyadicResidue (dyadicCarryTape false a b) n=dyadicResidue a n+dyadicResidue b n := by
  have hh := congrArg (fun z : ℕ=>(z : ZMod (2^n))) (dyadic_add_prefix_balance a b n)
  simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_self,zero_mul,add_zero]
    using hh.symm

theorem dyadicCarryTape_sub_residue (a b : ℕ→Bool) (n : ℕ) :
    dyadicResidue (dyadicCarryTape true a b) n=dyadicResidue a n-dyadicResidue b n := by
  have hh := congrArg (fun z : ℕ=>(z : ZMod (2^n))) (dyadic_sub_prefix_balance a b n)
  have h : dyadicResidue a n=dyadicResidue b n+dyadicResidue (dyadicCarryTape true a b) n := by
    simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_self,zero_mul,add_zero]
      using hh
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h.symm))

end InvariantsUniversality.InvariantChoice.FiniteSlices

#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.dyadicCarryTape_add_residue
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.dyadicCarryTape_sub_residue


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Part

def dyadicCarryRegisterStep (sub : Bool) (a b : ℕ→Bool) (s : ℕ) : ℕ :=
  let n := s.unpair.1
  let c := s.unpair.2
  let x := (a n).toNat
  let y := (b n).toNat
  Nat.pair (n+1) (if sub then (if x<y+c then 1 else 0) else (if 1<x+y+c then 1 else 0))

theorem dyadicCarryRegisterStep_exact (sub : Bool) (a b : ℕ→Bool) (n : ℕ) :
    dyadicCarryRegisterStep sub a b (Nat.pair n (dyadicBitCarry sub a b n).toNat)=
      Nat.pair (n+1) (dyadicBitCarry sub a b (n+1)).toNat := by
  unfold dyadicCarryRegisterStep
  rw [Nat.unpair_pair,dyadicBitCarry]
  dsimp only
  generalize a n=x
  generalize b n=y
  generalize dyadicBitCarry sub a b n=z
  cases sub <;> cases x <;> cases y <;> cases z <;> rfl

theorem dyadicCarryRegisterStep_recursive {O : Set (ℕ→.ℕ)} (sub : Bool) (a b : ℕ→Bool)
    (ha : ActualTotalRecursiveIn O (fun n=>(a n).toNat))
    (hb : ActualTotalRecursiveIn O (fun n=>(b n).toNat)) :
    ActualTotalRecursiveIn O (dyadicCarryRegisterStep sub a b) := by
  have ax := ActualTotalRecursiveIn.comp ha ActualTotalRecursiveIn.left
  have bx := ActualTotalRecursiveIn.comp hb ActualTotalRecursiveIn.left
  have n := ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.succ (O:=O)) ActualTotalRecursiveIn.left
  have c := ActualTotalRecursiveIn.right (O:=O)
  cases sub
  · exact ActualTotalRecursiveIn.pair n (ActualTotalRecursiveIn.lessThan
      (ActualTotalRecursiveIn.const 1) (ActualTotalRecursiveIn.sum (ActualTotalRecursiveIn.sum ax bx) c))
  · exact ActualTotalRecursiveIn.pair n (ActualTotalRecursiveIn.lessThan ax
      (ActualTotalRecursiveIn.sum bx c))

theorem dyadicBitCarry_recursive {O : Set (ℕ→.ℕ)} (sub : Bool) (a b : ℕ→Bool)
    (ha : ActualTotalRecursiveIn O (fun n=>(a n).toNat))
    (hb : ActualTotalRecursiveIn O (fun n=>(b n).toNat)) :
    ActualTotalRecursiveIn O (fun n=>(dyadicBitCarry sub a b n).toNat) := by
  let step := dyadicCarryRegisterStep sub a b
  have hRun (n : ℕ) : (step^[n]) 0=Nat.pair n (dyadicBitCarry sub a b n).toNat := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      exact dyadicCarryRegisterStep_exact sub a b n
  apply recursiveIn_pointwise_eq
    (ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.right (ActualTotalRecursiveIn.comp
      (recursiveIn_iterated_step (dyadicCarryRegisterStep_recursive sub a b ha hb))
      (ActualTotalRecursiveIn.pair ActualTotalRecursiveIn.zero ActualTotalRecursiveIn.id)))
  intro n
  simp only [Function.comp_apply,Nat.unpair_pair]
  simpa only [step,Nat.unpair_pair] using (congrArg (fun s=>Part.some s.unpair.2) (hRun n))

theorem dyadicCarryTape_recursive {O : Set (ℕ→.ℕ)} (sub : Bool) (a b : ℕ→Bool)
    (ha : ActualTotalRecursiveIn O (fun n=>(a n).toNat))
    (hb : ActualTotalRecursiveIn O (fun n=>(b n).toNat)) :
    ActualTotalRecursiveIn O (fun n=>(dyadicCarryTape sub a b n).toNat) := by
  apply recursiveIn_pointwise_eq
    (ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.modConst (base:=2) (by decide))
      (ActualTotalRecursiveIn.sum (ActualTotalRecursiveIn.sum ha hb) (dyadicBitCarry_recursive sub a b ha hb)))
  intro n
  simp only [Function.comp_apply,dyadicCarryTape]
  cases a n <;> cases b n <;> cases dyadicBitCarry sub a b n <;> rfl

end InvariantsUniversality.InvariantChoice.FiniteSlices

#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.dyadicCarryTape_recursive
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.dyadicCarryRegisterStep_recursive
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.dyadicBitCarry_recursive


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set MeasureTheory
open scoped Classical ENNReal
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.DyadicSpectralGap

def nativeWidthAddress {d : ℕ} (i : Fin d) (n : ℕ) : ℕ := i.val+d*n

theorem nativeWidthAddress_divMod {d : ℕ} [NeZero d] (i : Fin d) (n : ℕ) :
    Nat.divModEquiv d (nativeWidthAddress i n)=(n,i) := by
  rw [show nativeWidthAddress i n=(Nat.divModEquiv d).symm (n,i) by
    change i.val+d*n=n*d+i.val
    ac_rfl,Equiv.apply_symm_apply]

theorem nativeWidthAddress_single_prefix {d n : ℕ} (i : Fin d) {j : ℕ} (hj : j<n) :
    nativeWidthAddress i j<n*d :=
  (finProdFinEquiv (m:=n) (n:=d) (⟨j,hj⟩,i)).isLt

def nativeWidthUnflatten (d : ℕ) (w : Cantor) (i : Fin d) : Cantor :=
  fun n=>w (nativeWidthAddress i n)

def nativeWidthFlatten (d : ℕ) [NeZero d] (v : Fin d→Cantor) : Cantor :=
  fun m=>v (Nat.divModEquiv d m).2 (Nat.divModEquiv d m).1

def nativeWidthTapeIso (d : ℕ) [NeZero d] : Cantor≃ᵐ(Fin d→Cantor) where
  toEquiv :=
    { toFun := nativeWidthUnflatten d
      invFun := nativeWidthFlatten d
      left_inv := by
        intro w
        funext m
        change w (nativeWidthAddress (Nat.divModEquiv d m).2 (Nat.divModEquiv d m).1)=w m
        congr 1
        calc
          nativeWidthAddress (Nat.divModEquiv d m).2 (Nat.divModEquiv d m).1 =
              (Nat.divModEquiv d).symm (Nat.divModEquiv d m) := by
            change m%d+d*(m/d)=(m/d)*d+m%d
            ac_rfl
          _=m := (Nat.divModEquiv d).symm_apply_apply _
      right_inv := by
        intro v
        funext i n
        dsimp only [nativeWidthUnflatten,nativeWidthFlatten]
        rw [nativeWidthAddress_divMod] }
  measurable_toFun := Measurable.of_eval fun i=>Measurable.of_eval fun n=>measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun m=>
    (measurable_pi_apply (Nat.divModEquiv d m).1).comp (measurable_pi_apply (Nat.divModEquiv d m).2)

noncomputable def nativeWidthResidueGrid (d n : ℕ) [NeZero d] :
    ZMod (2^(n*d))≃Unit×(Fin d→ZMod (2^n)) where
  toFun z := ((),fun i=>dyadicResidue (fun k=>z.val.testBit (nativeWidthAddress i k)) n)
  invFun z := dyadicResidue (fun m=>
    (z.2 (Nat.divModEquiv d m).2).val.testBit (Nat.divModEquiv d m).1) (n*d)
  left_inv := by
    intro z
    change dyadicResidue (fun m=>
      (dyadicResidue (fun j=>z.val.testBit (nativeWidthAddress (Nat.divModEquiv d m).2 j)) n).val.testBit
        (Nat.divModEquiv d m).1) (n*d)=z
    apply ZMod.val_injective
    apply Nat.eq_of_testBit_eq
    intro m
    rw [dyadicResidue_bit]
    by_cases hm : m<n*d
    · have hd : m/d<n := Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm n d] using hm)
      rw [dyadicResidue_bit]
      have hh : nativeWidthAddress (Nat.divModEquiv d m).2 (Nat.divModEquiv d m).1=m := Nat.mod_add_div m d
      have hd' : (Nat.divModEquiv d m).1<n := hd
      simpa only [hm,hd',decide_true,Bool.true_and] using (congrArg (fun i=>z.val.testBit i) hh)
    · have hh := Nat.testBit_mod_two_pow z.val (n*d) m
      simpa [Nat.mod_eq_of_lt (ZMod.val_lt z),hm] using hh.symm
  right_inv := by
    intro z
    apply Prod.ext (Subsingleton.elim _ _)
    funext i
    apply ZMod.val_injective
    apply Nat.eq_of_testBit_eq
    intro k
    rw [dyadicResidue_bit]
    by_cases hk : k<n
    · rw [dyadicResidue_bit,nativeWidthAddress_divMod]
      simp [hk,nativeWidthAddress_single_prefix i hk]
    · have h := Nat.testBit_mod_two_pow (z.2 i).val n k
      simpa [Nat.mod_eq_of_lt (ZMod.val_lt (z.2 i)),hk] using h.symm

theorem nativeWidth_finiteUniform_equiv {U V : Type*} [Fintype U] [Fintype V] [MeasurableSpace U]
    [MeasurableSpace V] [MeasurableSingletonClass U] [MeasurableSingletonClass V] (e : U≃V) :
    (finiteUniform U).map e=finiteUniform V := by
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton v),
    show e ⁻¹' {v}={e.symm v} from by
      ext u
      exact ⟨fun h=>by simpa using congrArg e.symm h,fun h=>by simpa using congrArg e h⟩,
    finiteUniform_singleton,finiteUniform_singleton,Fintype.card_congr e]

private theorem nativeWidth_uniform_enum_irrel {A : Type*} [MeasurableSpace A] {F G : Fintype A} :
    @finiteUniform A F _ = @finiteUniform A G _ :=
  congrArg (fun T : Fintype A=>@finiteUniform A T _) (Subsingleton.elim F G)

/-- The uniform law is the original physical tape law, grouped into
the prescribed width, not a new product coupled to the degree space. -/
theorem nativeWidthTapeIso_preserves (d : ℕ) [NeZero d] :
    MeasurePreserving (nativeWidthTapeIso d) fairHaar (dyadicVectorHaar (Fin d)) := by
  let _ : MeasurableSpace Unit := ⊤
  let _ : MeasurableSingletonClass Unit := ⟨fun _=>trivial⟩
  let f : Cantor→Unit×(Fin d→Cantor) := fun w=>((),nativeWidthTapeIso d w)
  have hf : Measurable f := measurable_const.prodMk (nativeWidthTapeIso d).measurable
  have hSplit : fairHaar.map f=dyadicOuterLaw Unit (Fin d) := by
    have : IsFiniteMeasure (fairHaar.map f) := Measure.isFiniteMeasure_map _ _
    apply dyadicOuterLaw_ext_by_reads
    intro n
    have he : dyadicRead (A:=Unit) (I:=Fin d) n ∘ f =
        nativeWidthResidueGrid d n ∘ (fun w=>dyadicResidue w (n*d)) := by
      funext w
      change ((),dyadicVectorResidue n (nativeWidthUnflatten d w)) =
        nativeWidthResidueGrid d n (dyadicResidue w (n*d))
      refine Prod.ext rfl ?_
      funext i
      apply (dyadicResidue_eq_iff_prefix _ _ n).mpr
      intro k hk
      change w (nativeWidthAddress i k)=(dyadicResidue w (n*d)).val.testBit (nativeWidthAddress i k)
      rw [dyadicResidue_bit]
      simp [nativeWidthAddress_single_prefix i hk]
    rw [Measure.map_map (dyadicRead_measurable n) hf,he,
      ←Measure.map_map (measurable_of_countable (nativeWidthResidueGrid d n)) (dyadicResidue_measurable _),
      dyadicResidue_fair_uniform,nativeWidth_finiteUniform_equiv,dyadicOuterLaw_read_uniform]
    exact nativeWidth_uniform_enum_irrel
  refine ⟨(nativeWidthTapeIso d).measurable,?_⟩
  have h := congrArg (fun m : Measure (Unit×(Fin d→Cantor))=>m.map Prod.snd) hSplit
  have hU : (finiteUniform Unit) univ=1 := measure_univ
  rw [Measure.map_map measurable_snd hf,dyadicOuterLaw,Measure.map_snd_prod,hU,one_smul] at h
  exact h

end InvariantsUniversality.InvariantChoice.FiniteSlices

#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativeWidthTapeIso_preserves


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open scoped Classical
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.DyadicSpectralGap

def dyadicUnitTape : Cantor := fun i=>decide (i=0)

theorem dyadicUnitTape_residue (n : ℕ) : dyadicResidue dyadicUnitTape n=1 := by
  cases n with
  | zero =>
    apply ZMod.val_injective
    simp [dyadicResidue_val_zero,ZMod.val_one_eq_one_mod]
  | succ n =>
    have hM : 1<(2:ℕ)^(n+1) := by
      rw [pow_succ]
      have hp : 0<(2:ℕ)^n := by positivity
      omega
    have h1 : (1 : ZMod (2^(n+1))).val=1 := by
      rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hM]
    apply ZMod.val_injective
    apply Nat.eq_of_testBit_eq
    intro i
    rw [dyadicResidue_bit,h1]
    by_cases hi : i=0
    · subst i
      simp [dyadicUnitTape]
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hi
      simp [dyadicUnitTape,Nat.testBit_add_one]

noncomputable def actualDyadicMoveBitColumns {I P : Type*}
    (x : I→Cantor) : DyadicMoveIndex I P→I→Cantor
  | .inl _,i => x i
  | .inr (.inl (j,s)),i =>
    if i=j then dyadicCarryTape (!s) (x i) dyadicUnitTape else x i
  | .inr (.inr (⟨(j,k),_⟩,s)),i =>
    if i=k then dyadicCarryTape (!s) (x i) (x j) else x i

theorem actualDyadicMoveBitColumns_residue {I P : Type*} (x : I→Cantor)
    (m : DyadicMoveIndex I P) (i : I) (n : ℕ) :
    dyadicResidue (actualDyadicMoveBitColumns x m i) n =
      dyadicQuotientMove (N:=2^n) m (dyadicVectorResidue n x) i := by
  rcases m with p|m
  · rfl
  rcases m with ⟨j,s⟩|⟨⟨⟨j,k⟩,hjk⟩,s⟩
  · by_cases he : i=j
    · subst i
      cases s
      · simp [actualDyadicMoveBitColumns,dyadicQuotientMove,dyadicVectorResidue,quotientUnit,
          dyadicCarryTape_sub_residue,dyadicUnitTape_residue,sub_eq_add_neg]
      · simp [actualDyadicMoveBitColumns,dyadicQuotientMove,dyadicVectorResidue,quotientUnit,
          dyadicCarryTape_add_residue,dyadicUnitTape_residue]
    · cases s <;> simp [actualDyadicMoveBitColumns,dyadicQuotientMove,dyadicVectorResidue,
        quotientUnit,he]
  · by_cases he : i=k
    · subst i
      cases s
      · simp [actualDyadicMoveBitColumns,dyadicQuotientMove,dyadicVectorResidue,
          frequencyShearEquiv,frequencyShear,dyadicCarryTape_sub_residue,sub_eq_add_neg]
      · simp [actualDyadicMoveBitColumns,dyadicQuotientMove,dyadicVectorResidue,
          frequencyShearEquiv,frequencyShear,dyadicCarryTape_add_residue]
    · simp [actualDyadicMoveBitColumns,dyadicQuotientMove,dyadicVectorResidue,
        frequencyShearEquiv,frequencyShear,he]

theorem actualDyadicTailMove_computable_columns_exact {I P : Type*} [Fintype I]
    (m : DyadicMoveIndex I P) (x : I→Cantor) :
    actualDyadicTailMove m x=actualDyadicMoveBitColumns x m := by
  funext i n
  refine (dyadicResidue_eq_iff_prefix _ _ (n+1)).mp ?_ n (Nat.lt_succ_self _)
  exact (congrFun (actualDyadicTailMove_read m (n+1) x) i).trans
    (actualDyadicMoveBitColumns_residue x m i (n+1)).symm

end InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Part
open scoped Classical
open InvariantsUniversality.JPCube (Cantor)

namespace ActualTotalRecursiveIn

theorem sum_finset {O : Set (ℕ→.ℕ)} {J : Type*} (S : Finset J) (f : J→ℕ→ℕ)
    (h : ∀ i∈S,ActualTotalRecursiveIn O (f i)) :
    ActualTotalRecursiveIn O (fun n=>∑ i∈S,f i n) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (O:=O))
  | @insert i S hi ih =>
    have h₁ := h i (Finset.mem_insert_self i S)
    have h₂ := ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using sum h₁ h₂

end ActualTotalRecursiveIn

theorem nativeWidthUnflatten_recursive {O : Set (ℕ→.ℕ)} (d : ℕ)
    (w : Cantor) (i : Fin d)
    (h : ActualTotalRecursiveIn O (fun k=>(w k).toNat)) :
    ActualTotalRecursiveIn O (fun n=>(nativeWidthUnflatten d w i n).toNat) :=
  ActualTotalRecursiveIn.comp h (ActualTotalRecursiveIn.sum
    (ActualTotalRecursiveIn.const i.val) (ActualTotalRecursiveIn.mulConst d))

theorem nativeWidthFlatten_recursive {O : Set (ℕ→.ℕ)} (d : ℕ) [NeZero d]
    (w : Fin d→Cantor) (h : ∀ i,ActualTotalRecursiveIn O (fun k=>(w i k).toNat)) :
    ActualTotalRecursiveIn O (fun n=>(nativeWidthFlatten d w n).toNat) := by
  let f (i : Fin d) (n : ℕ) := if n%d=i.val then (w i (n/d)).toNat else 0
  have hmod := ActualTotalRecursiveIn.modConst (O:=O) (base:=d) d.pos_of_neZero
  have hdiv := ActualTotalRecursiveIn.divideConst (O:=O) (base:=d) d.pos_of_neZero
  have hf (i : Fin d) : ActualTotalRecursiveIn O (f i) :=
    ActualTotalRecursiveIn.branchEqConst i.val hmod (ActualTotalRecursiveIn.comp (h i) hdiv)
      ActualTotalRecursiveIn.zero
  apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.sum_finset Finset.univ f (fun i _=>hf i))
  intro n
  congr 1
  let i : Fin d := (Nat.divModEquiv d n).2
  change (∑ j : Fin d,f j n)=(w i (n/d)).toNat
  rw [Finset.sum_eq_single i]
  · change (if n%d=n%d then (w i (n/d)).toNat else 0)=(w i (n/d)).toNat
    exact ite_eq_left rfl
  · intro j _ hj
    have hn : n%d≠j.val := fun he=>hj (Fin.ext he.symm)
    exact ite_eq_right hn
  · intro hj
    exact (hj (Finset.mem_univ _)).elim

private theorem dyadicUnitTape_relative {O : Set (ℕ→.ℕ)} :
    ActualTotalRecursiveIn O (fun n=>(dyadicUnitTape n).toNat) := by
  apply recursiveIn_pointwise_eq
    (ActualTotalRecursiveIn.branchZero (ActualTotalRecursiveIn.id (O:=O))
      (ActualTotalRecursiveIn.const 1) ActualTotalRecursiveIn.zero)
  intro n
  by_cases h : n=0 <;> simp [dyadicUnitTape,h]

open InvariantsUniversality.InvariantChoice.DyadicSpectralGap

theorem actualDyadicTailMove_relative_columns {O : Set (ℕ→.ℕ)} {I P : Type*} [Fintype I]
    (m : DyadicMoveIndex I P) (x : I→Cantor) (hx : ∀ i,ActualTotalRecursiveIn O (fun n=>(x i n).toNat)) :
    ∀ i,ActualTotalRecursiveIn O (fun n=>(actualDyadicTailMove m x i n).toNat) := by
  intro i
  rw [actualDyadicTailMove_computable_columns_exact]
  rcases m with p|m
  · exact hx i
  rcases m with ⟨j,s⟩|⟨⟨⟨j,k⟩,hjk⟩,s⟩
  · by_cases he : i=j
    · subst i
      simpa [actualDyadicMoveBitColumns] using
        dyadicCarryTape_recursive (!s) (x j) dyadicUnitTape (hx j) dyadicUnitTape_relative
    · simpa [actualDyadicMoveBitColumns,he] using hx i
  · by_cases he : i=k
    · subst i
      simpa [actualDyadicMoveBitColumns] using
        dyadicCarryTape_recursive (!s) (x k) (x j) (hx k) (hx j)
    · simpa [actualDyadicMoveBitColumns,he] using hx i

end InvariantsUniversality.InvariantChoice.FiniteSlices

#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.actualDyadicTailMove_computable_columns_exact
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.actualDyadicTailMove_relative_columns
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativeWidthFlatten_recursive


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Part MeasureTheory
open scoped Classical
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.DyadicSpectralGap

def actualPrefixAttach : ∀ o,(Fin o→Bool)→Cantor→Cantor
  | 0,_,z=>z
  | n+1,p,z=>prependRecordBit (p 0)
      (actualPrefixAttach n (fun j=>p j.succ) z)

theorem actualPrefixAttach_reads {o : ℕ} (p : Fin o→Bool) (z : Cantor) (n : ℕ) :
    actualPrefixAttach o p z n=(if h : n<o then p ⟨n,h⟩ else z (n-o)) := by
  induction o generalizing n with
  | zero => simp [actualPrefixAttach]
  | succ o ih =>
    cases n with
    | zero => simp [actualPrefixAttach,prependRecordBit]
    | succ n =>
      change actualPrefixAttach o (fun j=>p j.succ) z n=_
      rw [ih]
      by_cases h : n<o
      · simp only [dite_eq_left h,dite_eq_left (Nat.succ_lt_succ h)]
        all_goals rfl
      · rw [dite_eq_right h,dite_eq_right (fun hx=>h (Nat.lt_of_succ_lt_succ hx))]
        simp only [Nat.succ_sub_succ_eq_sub]

theorem actualPrefixAttach_relative {O : Set (ℕ→.ℕ)} {o : ℕ} (p : Fin o→Bool) (z : Cantor)
    (h : ActualTotalRecursiveIn O (fun n=>(z n).toNat)) :
    ActualTotalRecursiveIn O (fun n=>(actualPrefixAttach o p z n).toNat) := by
  induction o with
  | zero => exact h
  | succ o ih =>
    exact prependRecordBit_relative (p 0)
      (actualPrefixAttach o (fun j=>p j.succ) z) (ih (fun j=>p j.succ))

theorem nativeTapeReblock_inverse_exact_prefix {I : Type*} [Fintype I] (o : ℕ)
    (x : NativeInitial o I×(I×Bool→Cantor)) (i : I) :
    (nativeTapeReblock o).symm x i =
      actualPrefixAttach o (fun j=>binaryDigitEquiv.symm (x.1 j i))
        (physicalInterleaveTape (x.2 (i,false)) (x.2 (i,true))) := by
  funext n
  rw [actualPrefixAttach_reads]
  change (if h : n<o then binaryDigitEquiv.symm (x.1 ⟨n,h⟩ i) else
    x.2 (i,decide ((n-o)%2=1)) ((n-o)/2))=_
  by_cases h : n<o
  · rw [dite_eq_left h,dite_eq_left h]
  · rw [dite_eq_right h,dite_eq_right h]
    by_cases hp : (n-o)%2=0
    · simp [physicalInterleaveTape,hp]
    · have h' : (n-o)%2=1 := by omega
      simp [physicalInterleaveTape,h']

theorem nativeTapeReblock_inverse_actual_relative {I : Type*} [Fintype I]
    {O : Set (ℕ→.ℕ)} (o : ℕ) (x : NativeInitial o I×(I×Bool→Cantor))
    (h : ∀ j,ActualTotalRecursiveIn O (fun n=>(x.2 j n).toNat)) (i : I) :
    ActualTotalRecursiveIn O (fun n=>((nativeTapeReblock o).symm x i n).toNat) := by
  rw [nativeTapeReblock_inverse_exact_prefix]
  apply actualPrefixAttach_relative
  have hdiv : ActualTotalRecursiveIn O (fun n=>n/2) :=
    ActualTotalRecursiveIn.divideConst (by decide)
  have hmod : ActualTotalRecursiveIn O (fun n=>n%2) :=
    ActualTotalRecursiveIn.modConst (by decide)
  apply recursiveIn_pointwise_eq
    (ActualTotalRecursiveIn.branchZero hmod (ActualTotalRecursiveIn.comp (h (i,false)) hdiv)
      (ActualTotalRecursiveIn.comp (h (i,true)) hdiv))
  intro n
  by_cases hE : n%2=0 <;> simp [physicalInterleaveTape,hE]

theorem nativeTapeReblock_tail_actual_relative {I : Type*} [Fintype I]
    {O : Set (ℕ→.ℕ)} (o : ℕ) (v : I→Cantor)
    (h : ∀ j,ActualTotalRecursiveIn O (fun n=>(v j n).toNat)) (i : I×Bool) :
    ActualTotalRecursiveIn O (fun n=>(((nativeTapeReblock o) v).2 i n).toNat) := by
  change ActualTotalRecursiveIn O (fun n=>(v i.1 (2*n+o+i.2.toNat)).toNat)
  exact ActualTotalRecursiveIn.comp (h i.1)
    (ActualTotalRecursiveIn.sum (ActualTotalRecursiveIn.sum (ActualTotalRecursiveIn.mulConst 2)
      (ActualTotalRecursiveIn.const o)) (ActualTotalRecursiveIn.const i.2.toNat))

end InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Part MeasureTheory
open scoped Classical
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.InvariantChoice.FiniteLiftGap

def nativeInverseMoveIndex {I B : Type*} :
    DyadicMoveIndex I (Equiv.Perm B)→DyadicMoveIndex I (Equiv.Perm B)
  | .inl p=>.inl p.symm
  | .inr (.inl (i,s))=>.inr (.inl (i,!s))
  | .inr (.inr (ij,s))=>.inr (.inr (ij,!s))

theorem nativeInverseMoveIndex_residue {I B : Type*} {n : ℕ} [NeZero n]
    (m : DyadicMoveIndex I (Equiv.Perm B)) (z : I→ZMod n) :
    dyadicQuotientMove (N:=n) (nativeInverseMoveIndex m) (dyadicQuotientMove m z)=z := by
  rcases m with p|m
  · rfl
  rcases m with ⟨i,s⟩|⟨⟨⟨i,j⟩,h⟩,s⟩
  · cases s <;> funext k <;>
      simp [nativeInverseMoveIndex,dyadicQuotientMove,Equiv.addRight,add_assoc]
  · cases s
    · simpa [nativeInverseMoveIndex,dyadicQuotientMove,frequencyShearEquiv] using
        frequencyShear_inverse h (-1:ZMod n) z
    · simpa [nativeInverseMoveIndex,dyadicQuotientMove,frequencyShearEquiv] using
        frequencyShear_inverse h (1:ZMod n) z

theorem nativeInputMove_inverse_index {I B : Type*} [Fintype I] [MeasurableSpace B]
    [MeasurableSingletonClass B] [Fintype B] [Nonempty B]
    (m : DyadicMoveIndex I (Equiv.Perm B)) (x : DyadicInput B I) :
    dyadicInputMove id (nativeInverseMoveIndex m) (dyadicInputMove id m x)=x := by
  apply Prod.ext
  · rcases m with p|m
    · exact p.symm_apply_apply _
    · rcases m with ⟨i,s⟩|⟨ij,s⟩ <;> rfl
  · apply dyadicVectorResidue_ext
    intro n
    change dyadicVectorResidue n (actualDyadicTailMove (nativeInverseMoveIndex m)
      (actualDyadicTailMove m x.2))=dyadicVectorResidue n x.2
    rw [actualDyadicTailMove_read,actualDyadicTailMove_read,nativeInverseMoveIndex_residue]

theorem actualWidthDyadic_single_move_reduces (d : ℕ) [NeZero d]
    (m : DyadicMoveIndex (Fin d) (Equiv.Perm Unit)) (x : DyadicInput Unit (Fin d)) :
    physicalTapeReducesTo (nativeWidthFlatten d (dyadicInputMove id m x).2)
        (nativeWidthFlatten d x.2) := by
  let q := nativeWidthFlatten d x.2
  let O : Set (ℕ→.ℕ) := {physicalTapeOracle q}
  have h0 : ActualTotalRecursiveIn O (fun n=>(q n).toNat) := Nat.RecursiveIn.oracle _ rfl
  have h1 (i : Fin d) : ActualTotalRecursiveIn O (fun n=>(x.2 i n).toNat) := by
    have he := congrFun ((nativeWidthTapeIso d).apply_symm_apply x.2) i
    change nativeWidthUnflatten d q i=x.2 i at he
    simpa only [he] using nativeWidthUnflatten_recursive d q i h0
  exact nativeWidthFlatten_recursive d _ (actualDyadicTailMove_relative_columns m x.2 h1)

theorem actualWidthDyadic_paired_move_reduces (d o : ℕ) [NeZero d]
    (m : DyadicMoveIndex (Fin d×Bool) (Equiv.Perm (NativeInitial o (Fin d))))
    (x : DyadicInput (NativeInitial o (Fin d)) (Fin d×Bool)) :
    physicalTapeReducesTo
        (nativeWidthFlatten d ((nativeTapeReblock o).symm (dyadicInputMove id m x)))
        (nativeWidthFlatten d ((nativeTapeReblock o).symm x)) := by
  let v := (nativeTapeReblock o).symm x
  let q := nativeWidthFlatten d v
  let O : Set (ℕ→.ℕ) := {physicalTapeOracle q}
  have h0 : ActualTotalRecursiveIn O (fun n=>(q n).toNat) := Nat.RecursiveIn.oracle _ rfl
  have h1 (i : Fin d) : ActualTotalRecursiveIn O (fun n=>(v i n).toNat) := by
    have he := congrFun ((nativeWidthTapeIso d).apply_symm_apply v) i
    change nativeWidthUnflatten d q i=v i at he
    simpa only [he] using nativeWidthUnflatten_recursive d q i h0
  have h2 (i : Fin d×Bool) : ActualTotalRecursiveIn O (fun n=>(x.2 i n).toNat) := by
    simpa only [v,(nativeTapeReblock o).apply_symm_apply x] using
      nativeTapeReblock_tail_actual_relative o v h1 i
  apply nativeWidthFlatten_recursive
  intro i
  exact nativeTapeReblock_inverse_actual_relative o (dyadicInputMove id m x)
    (actualDyadicTailMove_relative_columns m x.2 h2) i

theorem actualWidthDyadic_single_move_same_degree (d : ℕ) [NeZero d] (a : Cantor)
    (m : DyadicMoveIndex (Fin d) (Equiv.Perm Unit)) (x : DyadicInput Unit (Fin d)) :
    let p := physicalInterleaveTape a (nativeWidthFlatten d (dyadicInputMove id m x).2)
    let q := physicalInterleaveTape a (nativeWidthFlatten d x.2)
    physicalTapeReducesTo p q ∧ physicalTapeReducesTo q p := by
  refine ⟨physicalInterleaveTape_fixedBase_mono (actualWidthDyadic_single_move_reduces d m x),?_⟩
  apply physicalInterleaveTape_fixedBase_mono
  simpa only [nativeInputMove_inverse_index] using
    actualWidthDyadic_single_move_reduces d (nativeInverseMoveIndex m) (dyadicInputMove id m x)

theorem actualWidthDyadic_paired_move_same_degree (d o : ℕ) [NeZero d] (a : Cantor)
    (m : DyadicMoveIndex (Fin d×Bool) (Equiv.Perm (NativeInitial o (Fin d))))
    (x : DyadicInput (NativeInitial o (Fin d)) (Fin d×Bool)) :
    let p := physicalInterleaveTape a (nativeWidthFlatten d ((nativeTapeReblock o).symm (dyadicInputMove id m x)))
    let q := physicalInterleaveTape a (nativeWidthFlatten d ((nativeTapeReblock o).symm x))
    physicalTapeReducesTo p q ∧ physicalTapeReducesTo q p := by
  refine ⟨physicalInterleaveTape_fixedBase_mono (actualWidthDyadic_paired_move_reduces d o m x),?_⟩
  apply physicalInterleaveTape_fixedBase_mono
  simpa only [nativeInputMove_inverse_index] using
    actualWidthDyadic_paired_move_reduces d o (nativeInverseMoveIndex m) (dyadicInputMove id m x)

end InvariantsUniversality.InvariantChoice.FiniteSlices

#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.actualWidthDyadic_single_move_same_degree
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.actualWidthDyadic_paired_move_same_degree


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open scoped Classical ENNReal
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.InvariantChoice.FiniteLiftGap

/-- Transport the actual Borel roster through an actual probability
space map whose move preserves input degree. This is a conull
transfer, not an assumed pointwise extension of the roster. -/
theorem actualRoster_matching_bank_from_physical_move {W I Y : Type*} [MeasurableSpace W]
    (μ : Measure W) (a : Cantor) (input : W→Cantor)
    (hInput : MeasurePreserving input μ fairHaar)
    (move : W→W) (hMove : MeasurePreserving move μ μ)
    (D : Cantor×I→Y) (E : Y→Y→Prop) (G : Set Cantor) (hG : fairHaar Gᶜ=0)
    (hMatch : ∀ w∈G,∀ z∈G,(physicalTapeReducesTo (physicalInterleaveTape a w) (physicalInterleaveTape a z) ∧
      physicalTapeReducesTo (physicalInterleaveTape a z) (physicalInterleaveTape a w)) →
      ∀ i,∃ j,E (D (w,i)) (D (z,j)))
    (hSame : ∀ x,
      physicalTapeReducesTo (physicalInterleaveTape a (input x))
        (physicalInterleaveTape a (input (move x))) ∧
      physicalTapeReducesTo (physicalInterleaveTape a (input (move x)))
        (physicalInterleaveTape a (input x))) :
    ∀ᵐ x ∂μ,∀ i,∃ j,E (D (input x,i)) (D (input (move x),j)) := by
  have h : ∀ᵐ w ∂fairHaar,w∈G :=
    (measure_eq_zero_iff_ae_notMem.mp hG).mono (fun _ h=>not_not.mp h)
  have hX := hInput.quasiMeasurePreserving.ae h
  have hY := hMove.quasiMeasurePreserving.ae hX
  filter_upwards [hX,hY] with x hx hy
  exact hMatch (input x) hx (input (move x)) hy (hSame x)

theorem actualBorelResidualRoster_countable_fibres_from_native_core
    {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] (a : Cantor)
    {k : ℕ} (hk : 0<k) (D : Cantor×Fin k→Y) (hD : Measurable D)
    (E : Y→Y→Prop)
    (G : Set Cantor) (hG : fairHaar Gᶜ=0)
    (hDistinct : ∀ w∈G,∀ i j,E (D (w,i)) (D (w,j)) → i=j)
    (hMatch : ∀ w∈G,∀ z∈G,(physicalTapeReducesTo (physicalInterleaveTape a w) (physicalInterleaveTape a z) ∧
      physicalTapeReducesTo (physicalInterleaveTape a z) (physicalInterleaveTape a w)) →
      ∀ i,∃ j,E (D (w,i)) (D (z,j)))
    (pairedLaw : ∀ o : Fin 2,
      MeasurePreserving (nativeTapeReblock (I:=Fin (k+2)) o.val) (dyadicVectorHaar (Fin (k+2)))
        (dyadicOuterLaw (NativeInitial o.val (Fin (k+2))) (Fin (k+2)×Bool)))
    (posteriorCore :
      ∀ V : (Fin (k+2)→Cantor)→Fin k→Y,
        (∀ i,Measurable (fun x=>V x i)) →
        (∀ᵐ x ∂dyadicVectorHaar (Fin (k+2)),∀ i j,E (V x i) (V x j)→i=j) →
        (∀ m : DyadicMoveIndex (Fin (k+2)) (Equiv.Perm Unit),
          ∀ᵐ x ∂dyadicOuterLaw Unit (Fin (k+2)),
            ∀ i,∃ j,E (V x.2 i) (V (dyadicInputMove id m x).2 j)) →
        (∀ (o : Fin 2)
          (m : DyadicMoveIndex (Fin (k+2)×Bool) (Equiv.Perm (NativeInitial o.val (Fin (k+2))))),
          ∀ᵐ x ∂dyadicOuterLaw (NativeInitial o.val (Fin (k+2))) (Fin (k+2)×Bool),
            ∀ i,∃ j,E (V ((nativeTapeReblock o.val).symm x) i)
              (V ((nativeTapeReblock o.val).symm (dyadicInputMove id m x)) j)) →
        Fintype.card (Fin k)<2^Fintype.card (Fin (k+2))-2 →
        let ν := (dyadicVectorHaar (Fin (k+2))).prod (finiteUniform (Fin k))
        let F : ((Fin (k+2)→Cantor)×Fin k)→Y := fun x=>V x.1 x.2
        ∃ C : Set ((Fin (k+2)→Cantor)×Fin k),MeasurableSet C ∧ ν Cᶜ=0 ∧
          ∀ y,(ν.map F) {y}=0→(C∩F⁻¹'{y}).Countable)
    (hNoAtomsD : ∀ y,(fairHaar.prod (finiteUniform (Fin k))).map D {y}=0) :
    ∃ C : Set (Cantor×Fin k),MeasurableSet C ∧
      (fairHaar.prod (finiteUniform (Fin k))) Cᶜ=0 ∧
      ∀ y,(C∩D⁻¹'{y}).Countable := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let d := k+2
  let : NeZero d := ⟨by dsimp [d]; omega⟩
  let e := nativeWidthTapeIso d
  have he : MeasurePreserving e fairHaar (dyadicVectorHaar (Fin d)) := nativeWidthTapeIso_preserves d
  have heS : MeasurePreserving e.symm (dyadicVectorHaar (Fin d)) fairHaar := he.symm e
  let V : (Fin d→Cantor)→Fin k→Y := fun x i=>D (e.symm x,i)
  have hV (i : Fin k) : Measurable (fun x=>V x i) :=
    hD.comp (e.symm.measurable.prodMk measurable_const)
  have hGae : ∀ᵐ x ∂fairHaar,x∈G :=
    (measure_eq_zero_iff_ae_notMem.mp hG).mono fun _ hh=>not_not.mp hh
  have hDist : ∀ᵐ x ∂dyadicVectorHaar (Fin d),∀ i j,
      E (V x i) (V x j)→i=j :=
    (heS.quasiMeasurePreserving.ae hGae).mono fun x hx=>hDistinct (e.symm x) hx
  have hS : ∀ m : DyadicMoveIndex (Fin d) (Equiv.Perm Unit),
      ∀ᵐ x ∂dyadicOuterLaw Unit (Fin d),
        ∀ i,∃ j,E (V x.2 i) (V (dyadicInputMove id m x).2 j) := by
    intro m
    let input : DyadicInput Unit (Fin d)→Cantor := e.symm ∘ Prod.snd
    have hInput : MeasurePreserving input (dyadicOuterLaw Unit (Fin d)) fairHaar :=
      heS.comp measurePreserving_snd
    exact actualRoster_matching_bank_from_physical_move _ a input hInput _
      (dyadicInputMove_preserving id m) D E G hG hMatch
      (fun x=>let h := actualWidthDyadic_single_move_same_degree d a m x; ⟨h.2,h.1⟩)
  have hP (o : Fin 2) :
      ∀ m : DyadicMoveIndex (Fin d×Bool) (Equiv.Perm (NativeInitial o.val (Fin d))),
        ∀ᵐ x ∂dyadicOuterLaw (NativeInitial o.val (Fin d)) (Fin d×Bool),
          ∀ i,∃ j,E (V ((nativeTapeReblock o.val).symm x) i)
            (V ((nativeTapeReblock o.val).symm (dyadicInputMove id m x)) j) := by
    intro m
    let input : DyadicInput (NativeInitial o.val (Fin d)) (Fin d×Bool)→Cantor :=
      e.symm ∘ (nativeTapeReblock o.val).symm
    have hInput : MeasurePreserving input
        (dyadicOuterLaw (NativeInitial o.val (Fin d)) (Fin d×Bool)) fairHaar :=
      heS.comp ((pairedLaw o).symm
        (nativeTapeReblock (I:=Fin d) o.val))
    exact actualRoster_matching_bank_from_physical_move _ a input hInput _
      (dyadicInputMove_preserving id m) D E G hG hMatch
      (fun x=>let h := actualWidthDyadic_paired_move_same_degree d o.val a m x; ⟨h.2,h.1⟩)
  have hSize : Fintype.card (Fin k)<2^Fintype.card (Fin d)-2 := by
    simp only [Fintype.card_fin]
    have h := d.lt_two_pow_self
    dsimp [d] at h ⊢
    omega
  obtain ⟨C,hC,hC₀,hCount⟩:=posteriorCore V hV hDist hS hP hSize
  let P := e.prodCongr (MeasurableEquiv.refl (Fin k))
  let μ := fairHaar.prod (finiteUniform (Fin k))
  let ν := (dyadicVectorHaar (Fin d)).prod (finiteUniform (Fin k))
  let F : ((Fin d→Cantor)×Fin k)→Y := fun x=>V x.1 x.2
  have hPmap : MeasurePreserving P μ ν := he.prod (MeasurePreserving.id _)
  have hF : Measurable F := by
    intro U hU
    have eq : F⁻¹'U=⋃ i : Fin k,((fun x : ((Fin d→Cantor)×Fin k)=>V x.1 i)⁻¹'U)∩Prod.snd⁻¹'{i} := by
      ext z
      constructor
      · intro hz
        exact mem_iUnion.mpr ⟨z.2,hz,rfl⟩
      · intro hz
        obtain ⟨i,hi,heq⟩:=mem_iUnion.mp hz
        change z.2=i at heq
        change V z.1 z.2∈U
        rwa [heq]
    rw [eq]
    exact MeasurableSet.iUnion fun i=>(((hV i).comp measurable_fst) hU).inter
      (measurable_snd (measurableSet_singleton i))
  have hFE : F ∘ P=D := by
    funext x
    change D (e.symm (e x.1),x.2)=D x
    rw [e.symm_apply_apply]
  have hMap : ν.map F=μ.map D := by
    rw [←hPmap.map_eq,Measure.map_map hF hPmap.measurable,hFE]
  refine ⟨P⁻¹'C,hPmap.measurable hC,?_ ,fun y=>?_⟩
  · rw [←preimage_compl,←Measure.map_apply hPmap.measurable hC.compl,hPmap.map_eq]
    exact hC₀
  · have ho : ν.map F {y}=0 := by rw [hMap]; exact hNoAtomsD y
    have hc := hCount y ho
    apply (hc.preimage P.injective).mono
    intro w hw
    refine ⟨hw.1,?_⟩
    change F (P w)=y
    exact (congrFun hFE w).trans hw.2

end InvariantsUniversality.InvariantChoice.FiniteSlices

#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.actualBorelResidualRoster_countable_fibres_from_native_core


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Function MeasureTheory
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.DyadicSpectralGap

/-- Move the literal outer Haar law across a change of finite enumeration
for the unchanged finite prefix type. The column law, measurable
reblocking, and all input/output points are unchanged. -/
theorem measurePreserving_dyadicOuterLaw_changeFintype
    {W A J : Type*} [MeasurableSpace W] [MeasurableSpace A] [Fintype J]
    {μ : Measure W} {f : W→A×(J→Cantor)} {source target : Fintype A}
    (h : MeasurePreserving f μ (@dyadicOuterLaw A J source _ _)) :
    MeasurePreserving f μ (@dyadicOuterLaw A J target _ _) := by
  have e : source=target := Subsingleton.elim _ _
  exact e ▸ h

theorem nativeTapeReblock_preserves_fair_fin_product (d o : ℕ) :
    MeasurePreserving (nativeTapeReblock (I:=Fin d) o) (dyadicVectorHaar (Fin d))
      (dyadicOuterLaw (NativeInitial o (Fin d)) (Fin d×Bool)) := by
  have h := nativeTapeReblock_preserves_fair_product (I:=Fin d) o
  exact measurePreserving_dyadicOuterLaw_changeFintype h

end InvariantsUniversality.InvariantChoice.FiniteSlices

#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.measurePreserving_dyadicOuterLaw_changeFintype
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativeTapeReblock_preserves_fair_fin_product


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.InvariantChoice.FiniteLiftGap

variable {K Y : Type*}

/-- Keep the identical roster and physical move. Only the finite
enumeration of the prefix type is transported explicitly. -/
theorem NativeInputMovesPreserveRoster.changeFintype {B J : Type*}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype J]
    (E : Y→Y→Prop) (D : DyadicInput B J→K→Y)
    {source target : Fintype B}
    (h : letI : Fintype B := source; NativeInputMovesPreserveRoster E D) :
    letI : Fintype B := target; NativeInputMovesPreserveRoster E D := by
  have e : source=target := Subsingleton.elim _ _
  exact e ▸ h

theorem nativeInputMovesPreserveRoster_finite_prefix_enum
    (d o : ℕ) (E : Y→Y→Prop) (D : DyadicInput (NativeInitial o (Fin d)) (Fin d×Bool)→K→Y)
    (source : Fintype (NativeInitial o (Fin d)))
    (h : letI : Fintype (NativeInitial o (Fin d)) := source; NativeInputMovesPreserveRoster E D) :
    NativeInputMovesPreserveRoster E D := by
  exact NativeInputMovesPreserveRoster.changeFintype E D h

end InvariantsUniversality.InvariantChoice.FiniteSlices

#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.NativeInputMovesPreserveRoster.changeFintype
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.nativeInputMovesPreserveRoster_finite_prefix_enum


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open scoped Classical ENNReal
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.DyadicSpectralGap
open InvariantsUniversality.InvariantChoice.FiniteLiftGap

set_option maxHeartbeats 1200000 in
theorem actualBorelResidualRoster_countable_fibres (a : Cantor)
    {k : ℕ} (hk : 0<k) (D : Cantor×Fin k→Cantor) (hD : Measurable D)
    (G : Set Cantor) (hG : fairHaar Gᶜ=0)
    (hDistinct : ∀ w∈G,∀ i j,actualTapeDegreeSame (D (w,i)) (D (w,j)) → i=j)
    (hMatch : ∀ w∈G,∀ z∈G,actualTapeDegreeSame (physicalInterleaveTape a w) (physicalInterleaveTape a z) →
      ∀ i,∃ j,actualTapeDegreeSame (D (w,i)) (D (z,j)))
    (hNoAtomsD : ∀ y,(fairHaar.prod (finiteUniform (Fin k))).map D {y}=0) :
    ∃ C : Set (Cantor×Fin k),MeasurableSet C ∧
      (fairHaar.prod (finiteUniform (Fin k))) Cᶜ=0 ∧
      ∀ y,(C∩D⁻¹'{y}).Countable := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let : Nontrivial (Fin (k+2)) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,
    fun h=>Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
  let : MeasurableSpace (Equiv.Perm (Fin k)) := ⊤
  let : MeasurableSingletonClass (Equiv.Perm (Fin k)) := ⟨fun _=>trivial⟩
  have hLaw (o : Fin 2) :
      MeasurePreserving (nativeTapeReblock (I:=Fin (k+2)) o.val) (dyadicVectorHaar (Fin (k+2)))
        (dyadicOuterLaw (NativeInitial o.val (Fin (k+2))) (Fin (k+2)×Bool)) :=
    nativeTapeReblock_preserves_fair_fin_product (k+2) o.val
  refine actualBorelResidualRoster_countable_fibres_from_native_core
    a hk D hD actualTapeDegreeSame G hG hDistinct hMatch hLaw ?_ hNoAtomsD
  intro V hV hDistinctV hSingle hPaired hSize
  refine native_finite_roster_atoms_or_countable_fibers
    (I:=Fin (k+2)) (K:=Fin k) (Y:=Cantor) V actualTapeDegreeSame
    actualTapeDegreeSame_equivalence actualTapeDegreeSame_borel actualTapeDegreeSame_countable
    hV hDistinctV hSingle ?_ hSize
  intro o
  refine NativeInputMovesPreserveRoster.changeFintype
    (source:=inferInstanceAs (Fintype (NativeInitial o.val (Fin (k+2)))))
    actualTapeDegreeSame (nativePairedRoster V o.val) ?_
  exact hPaired o

end InvariantsUniversality.InvariantChoice.FiniteSlices


open Set Function
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.InvariantChoice.FiniteSlices
open Part

namespace InvariantsUniversality.Chapter8.DegreeObstructions

def tapeNat (x : Tape) : ℕ→ℕ := fun n=>(x n).toNat

abbrev TotalRecursiveIn (O : Set (ℕ→.ℕ)) (f : ℕ→ℕ) :=
  Nat.RecursiveIn O (fun n=>Part.some (f n))

abbrev tapeOracle (x : Tape) : Set (ℕ→.ℕ) := {fun n=>Part.some (tapeNat x n)}

def ActualTuringLe (x y : Tape) : Prop := TotalRecursiveIn (tapeOracle y) (tapeNat x)

theorem ActualTuringLe.refl (x : Tape) : ActualTuringLe x x := Nat.RecursiveIn.oracle _ rfl

theorem ActualTuringLe.trans {x y z : Tape} (xy : ActualTuringLe x y)
    (yz : ActualTuringLe y z) : ActualTuringLe x z :=
  physicalTapeReducesTo_trans xy yz

def actualDegreeSetoid : Setoid Tape where
  r x y := ActualTuringLe x y ∧ ActualTuringLe y x
  iseqv := ⟨fun x=>⟨ActualTuringLe.refl x,ActualTuringLe.refl x⟩,
    fun h=>⟨h.2,h.1⟩,fun h g=>⟨h.1.trans g.1,g.2.trans h.2⟩⟩

abbrev ActualDegrees := Quotient actualDegreeSetoid

def actualDegree (x : Tape) : QuotientCarrier ActualDegrees := Quotient.mk actualDegreeSetoid x

theorem actualDegree_surjective : Surjective actualDegree := Quotient.mk_surjective

theorem actualDegree_eq_iff (x y : Tape) :
    actualDegree x=actualDegree y ↔ ActualTuringLe x y ∧ ActualTuringLe y x := Quotient.eq

private theorem actualFiniteMask_recursive {O : Set (ℕ→.ℕ)} (N : ℕ) (g : Tape)
    (h : ∀ i ≥ N,g i=false) : ActualTotalRecursiveIn O (tapeNat g) := by
  induction N generalizing g with
  | zero =>
    convert (ActualTotalRecursiveIn.zero (O:=O)) using 1
    funext i
    simp [tapeNat,h i (Nat.zero_le i)]
  | succ n ih =>
    let g₀ : Tape := fun i=>if i=n then false else g i
    have h₀ (i : ℕ) (hi : n ≤ i) : g₀ i=false := by
      by_cases he : i=n
      · simp [g₀,he]
      · have hn : n+1 ≤ i := by omega
        simp [g₀,he,h i hn]
    apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.branchEqConst n
      ActualTotalRecursiveIn.id (ActualTotalRecursiveIn.const (g n).toNat) (ih g₀ h₀))
    intro i
    by_cases he : i=n
    · subst i
      simp [tapeNat]
    · simp [tapeNat,g₀,he]

theorem actual_turing_finite_flip (x g : Tape) (finite : ∃ n : ℕ,∀ i ≥ n,g i=false) :
    ActualTuringLe (rawXor g x) x := by
  obtain ⟨n,hn⟩:=finite
  have hG : ActualTotalRecursiveIn (tapeOracle x) (tapeNat g) := actualFiniteMask_recursive n g hn
  have hX : ActualTotalRecursiveIn (tapeOracle x) (tapeNat x) := Nat.RecursiveIn.oracle _ rfl
  apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp
    (ActualTotalRecursiveIn.modConst (show 0<2 by decide)) (ActualTotalRecursiveIn.sum hG hX))
  intro i
  change Part.some (((g i).toNat+(x i).toNat)%2)=Part.some ((rawXor g x i).toNat)
  cases hg : g i <;> cases hx : x i <;> simp [rawXor,hg,hx]

theorem actual_degree_finite_flip (x g : Tape) (finite : ∃ n : ℕ,∀ i ≥ n,g i=false) :
    actualDegree (rawXor g x)=actualDegree x := by
  rw [actualDegree_eq_iff]
  refine ⟨actual_turing_finite_flip x g finite,?_⟩
  have h := actual_turing_finite_flip (rawXor g x) g finite
  rwa [rawXor_add_cancel] at h

end InvariantsUniversality.Chapter8.DegreeObstructions


open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open scoped Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.UltrafilterRepresentation (finite_flip_zero_one)

theorem finite_slice_cardinality_and_atom_core {A : Type*} [DecidableEq A]
    (Q : Tape→Finset A)
    (hmCard : ∀ n,NullMeasurableSet {w | (Q w).card=n} fairHaar)
    (hmHit : ∀ d,NullMeasurableSet {w | d∈Q w} fairHaar)
    (hInv : ∀ g : Tape,(∃ n : ℕ,∀ i≥n,g i=false) → ∀ w,Q (rawXor g w)=Q w) :
    ∃ (n : ℕ) (K : Finset A),
      (∀ᵐ w ∂fairHaar,(Q w).card=n ∧ K⊆Q w) ∧
      ∀ d∉K,fairHaar {w | d∈Q w}=0 := by
  classical
  let Card (n : ℕ) : Set Tape := {w | (Q w).card=n}
  let Hit (d : A) : Set Tape := {w | d∈Q w}
  have cap : ∃ n,fairHaar (Card n)≠0 := by
    by_contra! h
    have hc := measure_iUnion_null h
    have hU : (⋃ n,Card n)=univ := by
      apply subset_antisymm (subset_univ _)
      intro w _
      exact mem_iUnion.mpr ⟨(Q w).card,rfl⟩
    rw [hU,measure_univ] at hc
    exact one_ne_zero hc
  obtain ⟨n,hn⟩:=cap
  have hc : ∀ᵐ w ∂fairHaar,(Q w).card=n := by
    apply (ae_iff_measure_eq (hmCard n)).mpr
    rw [measure_univ]
    exact (finite_flip_zero_one (Card n) (hmCard n) (fun g hg=>by
      ext w
      change (Q (rawXor g w)).card=n ↔ (Q w).card=n
      rw [hInv g hg w])).resolve_left hn
  let S : Set A := {d | fairHaar (Hit d)≠0}
  have hall (d : S) : ∀ᵐ w ∂fairHaar,d.1∈Q w := by
    apply (ae_iff_measure_eq (hmHit d)).mpr
    rw [measure_univ]
    exact (finite_flip_zero_one (Hit d) (hmHit d) (fun g hg=>by
      ext w
      change d.1∈Q (rawXor g w) ↔ d.1∈Q w
      rw [hInv g hg w])).resolve_left d.2
  have hS : S.Finite := by
    by_contra! hInf
    have : Infinite S := hInf.to_subtype
    obtain ⟨T,hT⟩:=Infinite.exists_subset_card_eq S (n+1)
    let e : S↪A := ⟨Subtype.val,Subtype.val_injective⟩
    have hEach : ∀ᵐ w ∂fairHaar,∀ d : T,d.1.1∈Q w :=
      ae_all_iff.mpr fun d=>hall d.1
    have hBoth : ∀ᵐ w ∂fairHaar,(Q w).card=n ∧ (T.map e)⊆Q w := by
      filter_upwards [hc,hEach] with w hw hx
      refine ⟨hw,?_⟩
      intro a ha
      obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp ha
      exact hx ⟨d,hd⟩
    obtain ⟨w,hw,hsub⟩:=hBoth.exists
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map,hT,hw] at hle
    omega
  let K := hS.toFinset
  have hK (d : A) : d∈K ↔ d∈S := hS.mem_toFinset
  have hAllK : ∀ᵐ w ∂fairHaar,∀ d : K,d.1∈Q w :=
    ae_all_iff.mpr fun d=>hall ⟨d.1,(hK d.1).mp d.2⟩
  refine ⟨n,K,?_,?_⟩
  · filter_upwards [hc,hAllK] with w hw hK'
    exact ⟨hw,fun d hd=>hK' ⟨d,hd⟩⟩
  · intro d hd
    by_contra hd'
    exact hd ((hK d).mpr hd')

end InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.Chapter8.LocalSelection

def sliceRosterDecode {k : ℕ} (p : Tape) (i : Fin k) : Tape :=
  fun n=>p (Nat.pair i.val n)

theorem sliceRosterDecode_surjective (k : ℕ) :
    Function.Surjective (@sliceRosterDecode k) := by
  intro R
  let p : Tape := fun n=>if h : n.unpair.1<k then R ⟨n.unpair.1,h⟩ n.unpair.2 else false
  refine ⟨p,?_⟩
  funext i n
  simp [sliceRosterDecode,p,Nat.unpair_pair,i.isLt]

def finiteSliceRosterRequest {A : Type*} (q : Tape→A) (Q : Tape→Finset A) (k : ℕ)
    (w p : Tape) : Prop :=
  (Q w).card=k →
    Function.Injective (fun i : Fin k=>q (sliceRosterDecode p i)) ∧
    ∀ d,d∈Q w ↔ ∃ i : Fin k,q (sliceRosterDecode p i)=d

theorem finiteSliceRosterRequest_total {A : Type*} (q : Tape→A)
    (hq : Function.Surjective q) (Q : Tape→Finset A) (k : ℕ) :
    ∀ w,∃ p,finiteSliceRosterRequest q Q k w p := by
  classical
  intro w
  by_cases h : (Q w).card=k
  · let e : Fin k≃↥(Q w) := Fintype.equivOfCardEq (by simp [h])
    choose f hf using hq
    obtain ⟨p,hp⟩:=sliceRosterDecode_surjective k (fun i=>f ((e i).1))
    refine ⟨p,fun _=>⟨?_,?_⟩⟩
    · intro i j hj
      apply e.injective
      apply Subtype.ext
      simpa only [hp,hf] using hj
    · intro d
      constructor
      · intro hd
        obtain ⟨i,hi⟩:=e.surjective ⟨d,hd⟩
        exact ⟨i,by rw [hp,hf,hi]⟩
      · rintro ⟨i,hi⟩
        rw [hp,hf] at hi
        exact hi ▸ (e i).2
  · exact ⟨fun _=>false,fun hc=>(h hc).elim⟩

/-- Local AD games are exactly those of the original Borel selector,
on the actual finite roster relation. No Borel measurability of Q is
assumed and no externally selected global degree representative used. -/
theorem actual_borel_finite_slice_roster {A : Type*} (q : Tape→A)
    (hq : Function.Surjective q) (Q : Tape→Finset A) (k : ℕ)
    (hCard : ∀ᵐ w ∂fairHaar,(Q w).card=k)
    (ad : RawTapeDeterminacy)
    (det : MeasureSelectionGames (finiteSliceRosterRequest q Q k)) :
    ∃ (D : Tape→Fin k→Tape) (G : Set Tape),MeasurableSet G ∧ fairHaar Gᶜ=0 ∧
      (∀ i,Measurable (fun w=>D w i)) ∧ ∀ w∈G,
        Function.Injective (fun i=>q (D w i)) ∧ ∀ d,d∈Q w↔∃ i,q (D w i)=d := by
  obtain ⟨g,hg,hR⟩:=local_selection_measure ad _ (finiteSliceRosterRequest_total q hq Q k) det
  let D (w : Tape) (i : Fin k) := sliceRosterDecode (g w) i
  let P (w : Tape) := Function.Injective (fun i=>q (D w i)) ∧
    ∀ d,d∈Q w↔∃ i,q (D w i)=d
  have hAE : ∀ᵐ w ∂fairHaar,P w := by
    filter_upwards [hCard,hR] with w hw h
    exact h hw
  let N := toMeasurable fairHaar {w | ¬P w}
  have hN : fairHaar N=0 := (measure_toMeasurable _).trans (ae_iff.mp hAE)
  refine ⟨D,Nᶜ,(measurableSet_toMeasurable _ _).compl,
    by simpa only [compl_compl] using hN,?_ ,?_⟩
  · intro i
    exact measurable_pi_iff.mpr fun n=>(measurable_pi_apply (Nat.pair i.val n)).comp hg
  · intro w hw
    by_contra hn
    exact hw ((subset_toMeasurable _ _) hn)

end InvariantsUniversality.InvariantChoice.FiniteSlices

#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.finite_slice_cardinality_and_atom_core
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.actual_borel_finite_slice_roster


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open scoped Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.MissingMass (RawTapeDeterminacy rawTapeDet_nullMeasurable join)
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.Chapter8.DegreeObstructions

/-- The exact Borel subproblem in the original finite-slices proof.
The finite list is nonempty at this stage, on its own Borel conull
carrier; no arbitrary-data Borel selection is assumed. -/
def LiteralBorelResidualSlice (a : Tape) : Prop :=
  ∀ n : ℕ,0<n → ∀ (D : Tape→Fin n→Tape) (G : Set Tape),
    (∀ i,Measurable (fun w=>D w i)) → MeasurableSet G → fairHaar Gᶜ=0 →
    (∀ w∈G,Function.Injective (fun i=>actualDegree (D w i))) →
    (∀ w∈G,∀ z∈G,actualDegree (join (a,w))=actualDegree (join (a,z)) →
      ∀ d,(∃ i,actualDegree (D w i)=d) ↔ ∃ i,actualDegree (D z i)=d) →
    (∀ d,fairHaar {w | ∃ i,actualDegree (D w i)=d}=0) →
    ∀ᵐ w ∂fairHaar,∀ i,ActualTuringLe (join (a,w)) (D w i)

/-- This exact wrapper must not be counted as the printed theorem
until the Borel residual engine is itself unconditionally proved. -/
theorem literal_finite_slices_from_borel_residual (a : Tape)
    (H : QuotientCarrier ActualDegrees→Finset (QuotientCarrier ActualDegrees))
    (ad : RawTapeDeterminacy)
    (hGames : ∀ K n,MeasureSelectionGames (finiteSliceRosterRequest actualDegree
      (fun w=>H (actualDegree (join (a,w))) \ K) n))
    (hResidual : LiteralBorelResidualSlice a) :
    ∃ K : Finset (QuotientCarrier ActualDegrees),
      ∀ᵐ w ∂fairHaar,K⊆H (actualDegree (join (a,w))) ∧ ∀ d,
        d∈H (actualDegree (join (a,w)))\K →
          ∀ y,actualDegree y=d→ActualTuringLe (join (a,w)) y := by
  classical
  let Q : Tape→Finset (QuotientCarrier ActualDegrees) := fun w=>H (actualDegree (join (a,w)))
  have hInv (g : Tape) (hg : ∃ n,∀ i≥n,g i=false) (w : Tape) :
      Q (rawXor g w)=Q w := by
    obtain ⟨h₁,h₂⟩:=(actualDegree_eq_iff _ _).mp (actual_degree_finite_flip w g hg)
    have hh : actualDegree (join (a,rawXor g w))=actualDegree (join (a,w)) :=
      (actualDegree_eq_iff _ _).mpr
        ⟨physicalInterleaveTape_fixedBase_mono h₁,physicalInterleaveTape_fixedBase_mono h₂⟩
    change H (actualDegree (join (a,rawXor g w)))=H (actualDegree (join (a,w)))
    rw [hh]
  obtain ⟨n,K,hCore,hZero⟩:=finite_slice_cardinality_and_atom_core Q
    (fun t=>rawTapeDet_nullMeasurable ad fairHaar {w | (Q w).card=t})
    (fun d=>rawTapeDet_nullMeasurable ad fairHaar {w | d∈Q w}) hInv
  let k := n-K.card
  let P : Tape→Finset (QuotientCarrier ActualDegrees) := fun w=>Q w\K
  have hPC : ∀ᵐ w ∂fairHaar,(P w).card=k := by
    filter_upwards [hCore] with w hw
    exact (Finset.card_sdiff_of_subset hw.2).trans (congrArg (fun m=>m-K.card) hw.1)
  refine ⟨K,?_⟩
  by_cases hk : k=0
  · filter_upwards [hCore,hPC] with w hw hc
    refine ⟨hw.2,fun d hd=>?_⟩
    have hempty : P w=∅ := Finset.card_eq_zero.mp (hc.trans hk)
    exact (Finset.notMem_empty d (hempty ▸ (show d∈P w from hd))).elim
  have hK : 0<k := Nat.pos_of_ne_zero hk
  obtain ⟨D,G,hG,hG₀,hD,hGRead⟩:=actual_borel_finite_slice_roster actualDegree
    actualDegree_surjective P k hPC ad (hGames K k)
  have hN (d : QuotientCarrier ActualDegrees) :
      fairHaar {w | ∃ i,actualDegree (D w i)=d}=0 := by
    by_cases hd : d∈K
    · refine measure_mono_null ?_ hG₀
      rintro w ⟨i,hi⟩ hw
      exact (Finset.mem_sdiff.mp ((hGRead w hw).2 d |>.mpr ⟨i,hi⟩)).2 hd
    · refine measure_mono_null ?_ (measure_union_null (hZero d hd) hG₀)
      rintro w ⟨i,hi⟩
      by_cases hw : w∈G
      · exact Or.inl (Finset.mem_sdiff.mp ((hGRead w hw).2 d |>.mpr ⟨i,hi⟩)).1
      · exact Or.inr hw
  have hRest := hResidual k hK D G hD hG hG₀ (fun w hw=>(hGRead w hw).1)
    (fun w hw z hz he d=>by
      rw [←(hGRead w hw).2 d,←(hGRead z hz).2 d]
      change d∈H (actualDegree (join (a,w)))\K ↔ d∈H (actualDegree (join (a,z)))\K
      rw [he]) hN
  have hCarrier : ∀ᵐ w ∂fairHaar,w∈G :=
    (measure_eq_zero_iff_ae_notMem.mp hG₀).mono (fun _ h=>not_not.mp h)
  filter_upwards [hRest,hCarrier,hCore] with w hle hw hC
  refine ⟨hC.2,?_⟩
  intro d hd y hy
  obtain ⟨i,hi⟩:=((hGRead w hw).2 d).mp hd
  exact (hle i).trans ((actualDegree_eq_iff _ _).mp (hi.trans hy.symm)).1

end InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open scoped Classical ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.InvariantChoice.DyadicSpectralGap

/-- Exact bridge from the original selected Borel family to the
native nonatom-fibre and true recursive decoder arms. -/
theorem literalBorelResidualSlice_actual (a : Tape) : LiteralBorelResidualSlice a := by
  intro n hn R G hR hG hG₀ hDist hInv hNotAtom
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let D : Tape×Fin n→Tape := fun x=>R x.1 x.2
  have hD : Measurable D := by
    intro U hU
    have hEq : D⁻¹'U=
        ⋃ i : Fin n,((fun t : Tape×Fin n=>R t.1 i) ⁻¹'U)∩Prod.snd⁻¹'{i} := by
      ext x
      constructor
      · intro hx
        exact mem_iUnion.mpr ⟨x.2,hx,rfl⟩
      · intro hx
        obtain ⟨i,hi,he⟩:=mem_iUnion.mp hx
        have e : x.2=i := he
        change R x.1 x.2∈U
        rwa [e]
    rw [hEq]
    exact MeasurableSet.iUnion fun i=>(((hR i).comp measurable_fst) hU).inter
      (measurable_snd (measurableSet_singleton i))
  have hDE (w : Tape) (hw : w∈G) (i j : Fin n)
      (he : actualTapeDegreeSame (D (w,i)) (D (w,j))) : i=j :=
    hDist w hw ((actualDegree_eq_iff _ _).mpr he)
  have hMatch (w : Tape) (hw : w∈G) (z : Tape) (hz : z∈G)
      (he : actualTapeDegreeSame (physicalInterleaveTape a w) (physicalInterleaveTape a z))
      (i : Fin n) : ∃ j,actualTapeDegreeSame (D (w,i)) (D (z,j)) := by
    have hd : actualDegree (join (a,w))=actualDegree (join (a,z)) :=
      (actualDegree_eq_iff _ _).mpr he
    have hk := (hInv w hw z hz hd (actualDegree (D (w,i)))).mp ⟨i,rfl⟩
    obtain ⟨j,hj⟩:=hk
    exact ⟨j,(actualDegree_eq_iff _ _).mp hj.symm⟩
  have hNA (y : Tape) : ((fairHaar.prod (finiteUniform (Fin n))).map D) {y}=0 := by
    rw [Measure.map_apply hD (measurableSet_singleton y)]
    let U := {w : Tape | ∃ i,actualDegree (R w i)=actualDegree y}
    have hU : fairHaar U=0 := hNotAtom (actualDegree y)
    have h0 : fairHaar.prod (finiteUniform (Fin n)) (U×ˢ(Set.univ : Set (Fin n)))=0 := by
      rw [Measure.prod_prod,hU,zero_mul]
    refine measure_mono_null ?_ h0
    intro w hw
    have hw' : D w=y := hw
    exact ⟨⟨w.2,congrArg actualDegree hw'⟩,trivial⟩
  obtain ⟨C,hC,hC₀,hF⟩:=actualBorelResidualRoster_countable_fibres a hn D hD G hG₀ hDE hMatch hNA
  exact actualRoster_countable_fibres_two_halves a D hD G hG hG₀ hMatch C hC hC₀ hF

end InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter8.MissingMass (join split split_join)
open InvariantsUniversality.Chapter8.ClassHitTests (fairHaar_atomless)

theorem physicalTapeDominatesFixedDegree_slice_null (a r : Cantor) :
    fairHaar {z | physicalTapeReducesTo (physicalInterleaveTape a z) r}=0 := by
  have hJ : Function.Injective (fun z=>physicalInterleaveTape a z) := by
    intro x y h
    change join (a,x)=join (a,y) at h
    exact congrArg Prod.snd (by simpa only [split_join] using congrArg split h :
      (a,x)=(a,y))
  let _ : NullSingletonClass fairHaar := fairHaar_atomless
  exact ((actualTapeReducesTo_countable r).preimage hJ).measure_zero _

theorem actualFiniteSlice_singleton_alternatives_disjoint
    (a : Cantor) (R : Cantor→Cantor) (r : Cantor)
    (hConst : ∀ᵐ z ∂fairHaar,actualTapeDegreeSame (R z) r)
    (hAbove : ∀ᵐ z ∂fairHaar,physicalTapeReducesTo (physicalInterleaveTape a z) (R z)) :
    False := by
  have hn : ∀ᵐ z ∂fairHaar,¬physicalTapeReducesTo (physicalInterleaveTape a z) r :=
    (measure_eq_zero_iff_ae_notMem.mp (physicalTapeDominatesFixedDegree_slice_null a r)).mono
      (fun _ h=>h)
  have hh : ∀ᵐ z ∂fairHaar,False := by
    filter_upwards [hConst,hAbove,hn] with z hz hy ht
    exact ht (physicalTapeReducesTo_trans hy hz.1)
  exact hh.exists.elim (fun _ h=>h)

end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open scoped Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions

/-- Single outputs use the stated disjoint alternatives, not a
different Borel-lift-only formulation. -/
theorem literalFiniteSlices_singleton_join
    (a : Tape) (H : QuotientCarrier ActualDegrees→QuotientCarrier ActualDegrees)
    (h : ∃ K : Finset (QuotientCarrier ActualDegrees),∀ᵐ w ∂fairHaar,
      K⊆({H (actualDegree (join (a,w)))} : Finset (QuotientCarrier ActualDegrees)) ∧
      ∀ d,d∈({H (actualDegree (join (a,w)))} : Finset (QuotientCarrier ActualDegrees))\K →
        ∀ y,actualDegree y=d→ActualTuringLe (join (a,w)) y) :
    let constant := ∃ d,∀ᵐ w ∂fairHaar,H (actualDegree (join (a,w)))=d
    let above := ∀ᵐ w ∂fairHaar,∀ y,actualDegree y=H (actualDegree (join (a,w)))→
      ActualTuringLe (join (a,w)) y
    (constant ∨ above) ∧ ¬(constant ∧ above) := by
  obtain ⟨K,hK⟩:=h
  constructor
  · by_cases hp : K.Nonempty
    · obtain ⟨d,hd⟩:=hp
      exact Or.inl ⟨d,hK.mono (fun w hw=>(Finset.mem_singleton.mp (hw.1 hd)).symm)⟩
    · have he : K=∅ := Finset.not_nonempty_iff_eq_empty.mp hp
      refine Or.inr ?_
      filter_upwards [hK] with w hw
      intro y hy
      apply hw.2 (H (actualDegree (join (a,w)))) _ y hy
      simp [he]
  · rintro ⟨⟨d,hD⟩,hA⟩
    obtain ⟨r,hr⟩:=actualDegree_surjective d
    have hn := (measure_eq_zero_iff_ae_notMem.mp (physicalTapeDominatesFixedDegree_slice_null a r))
    have hbad : ∀ᵐ w ∂fairHaar,False := by
      filter_upwards [hD,hA,hn] with w hw h' hFalse
      exact hFalse (h' r (hr.trans hw.symm))
    exact hbad.exists.elim (fun _ h=>h)

end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open scoped Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.MissingMass (RawTapeDeterminacy join)
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.Chapter8.DegreeObstructions

/-- The finite subsets of actual Turing degrees have no given Borel
lift. Selection and subsequent recovery use only the original fair
slice at the fixed real a. The explicit local game hypotheses are
instances of the chapter's standing determinacy. -/
theorem printed_finite_slices_8_3_1 (a : Tape)
    (H : QuotientCarrier ActualDegrees→Finset (QuotientCarrier ActualDegrees))
    (ad : RawTapeDeterminacy)
    (hGames : ∀ K n,MeasureSelectionGames (finiteSliceRosterRequest actualDegree
      (fun w=>H (actualDegree (join (a,w))) \ K) n)) :
    ∃ K : Finset (QuotientCarrier ActualDegrees),
      ∀ᵐ w ∂fairHaar,K⊆H (actualDegree (join (a,w))) ∧ ∀ d,
        d∈H (actualDegree (join (a,w)))\K →
          ∀ y,actualDegree y=d→ActualTuringLe (join (a,w)) y :=
  literal_finite_slices_from_borel_residual a H ad hGames (literalBorelResidualSlice_actual a)

theorem printed_finite_slices_8_3_1_singleton (a : Tape)
    (H : QuotientCarrier ActualDegrees→QuotientCarrier ActualDegrees)
    (ad : RawTapeDeterminacy)
    (hGames : ∀ K n,MeasureSelectionGames (finiteSliceRosterRequest actualDegree
      (fun w=>({H (actualDegree (join (a,w)))} : Finset (QuotientCarrier ActualDegrees)) \ K) n)) :
    let constant := ∃ d,∀ᵐ w ∂fairHaar,H (actualDegree (join (a,w)))=d
    let above := ∀ᵐ w ∂fairHaar,∀ y,actualDegree y=H (actualDegree (join (a,w)))→
      ActualTuringLe (join (a,w)) y
    (constant ∨ above) ∧ ¬(constant ∧ above) :=
  literalFiniteSlices_singleton_join a H
    (printed_finite_slices_8_3_1 a (fun d=>{H d}) ad hGames)

end InvariantsUniversality.InvariantChoice.FiniteSlices

#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.printed_finite_slices_8_3_1
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.printed_finite_slices_8_3_1_singleton

open Set Function MeasureTheory
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Chapter8.OrdinaryAD

abbrev StrategyI (X Y : Type) := (n : ℕ) → (Fin n → Y) → X
abbrev StrategyII (X Y : Type) := (n : ℕ) → (Fin (n+1) → X) → Y

def playI {X Y : Type} (s : StrategyI X Y) (y : ℕ → Y) (n : ℕ) : X × Y :=
  (s n (fun i => y i), y n)

def playII {X Y : Type} (s : StrategyII X Y) (x : ℕ → X) (n : ℕ) : X × Y :=
  (x n, s n (fun i => x i))

def Determined {X Y : Type} (P : (ℕ → X × Y) → Prop) : Prop :=
  (∃ s : StrategyI X Y, ∀ y, P (playI s y)) ∨
    ∃ s : StrategyII X Y, ∀ x, ¬ P (playII s x)

def flatten (z : ℕ → ℕ × ℕ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then (z (n/2)).1 else (z (n/2)).2

def groupRounds (z : ℕ → ℕ) (n : ℕ) : ℕ × ℕ := (z (2*n),z (2*n+1))

@[simp] theorem groupRounds_flatten (z : ℕ → ℕ × ℕ) : groupRounds (flatten z) = z := by
  funext n
  have h₀ : 2*n % 2 = 0 := by omega
  have q₀ : 2*n / 2 = n := by omega
  have q₁ : (2*n+1) / 2 = n := by omega
  simp [groupRounds,flatten,h₀,q₀,q₁]

/-- Ordinary AD: every arbitrary subset of Baire space is an alternating
natural-move payoff. Strategies can use the opponent's finite history since
their own previous actions are recursively recovered from it. -/
def NaturalAD : Prop := ∀ W : Set (ℕ → ℕ), Determined (fun z => flatten z ∈ W)

theorem naturalAD_rounds (ad : NaturalAD) (P : (ℕ → ℕ × ℕ) → Prop) : Determined P := by
  simpa only [Set.mem_ofPred_eq, groupRounds_flatten] using
    ad {w | P (groupRounds w)}

private theorem determined_transport (ad : NaturalAD)
    {X Y : Type} (eX : X → ℕ) (dX : ℕ → X) (hX : LeftInverse dX eX)
    (eY : Y → ℕ) (dY : ℕ → Y) (hY : LeftInverse dY eY)
    (P : (ℕ → X × Y) → Prop) : Determined P := by
  rcases naturalAD_rounds ad (fun z => P (fun n => (dX (z n).1, dY (z n).2))) with ⟨s, hs⟩ | ⟨s, hs⟩
  · let t : StrategyI X Y := fun n y => dX (s n (fun i => eY (y i)))
    refine Or.inl ⟨t, fun y => ?_⟩
    let yn : ℕ → ℕ := fun n => eY (y n)
    have he : (fun n => (dX (playI s yn n).1,dY (playI s yn n).2)) = playI t y := by
      funext n
      exact Prod.ext rfl (hY (y n))
    exact he ▸ hs yn
  · let t : StrategyII X Y := fun n x => dY (s n (fun i => eX (x i)))
    refine Or.inr ⟨t, fun x => ?_⟩
    let xn : ℕ → ℕ := fun n => eX (x n)
    have he : (fun n => (dX (playII s xn n).1,dY (playII s xn n).2)) = playII t x := by
      funext n
      exact Prod.ext (hX (x n)) rfl
    exact he ▸ hs xn

theorem determined_encodable (ad : NaturalAD) {X Y : Type}
    [Encodable X] [Encodable Y] (x₀ : X) (y₀ : Y)
    (P : (ℕ → X × Y) → Prop) : Determined P := by
  exact determined_transport ad Encodable.encode
    (fun n => (Encodable.decode n).getD x₀) (fun x => by simp)
    Encodable.encode (fun n => (Encodable.decode n).getD y₀) (fun y => by simp) P

def history {X : Type} (x : ℕ → X) (n : ℕ) : List X :=
  List.ofFn (fun i : Fin n => x i)

@[simp] theorem history_zero {X : Type} (x : ℕ → X) : history x 0 = [] := by
  simp [history]

@[simp] theorem history_succ {X : Type} (x : ℕ → X) (n : ℕ) :
    history x (n+1) = history x n ++ [x n] := by
  simp only [history, List.ofFn_succ', List.concat_eq_append]
  rfl

@[simp] theorem history_length {X : Type} (x : ℕ → X) (n : ℕ) :
    (history x n).length = n := List.length_ofFn


def FullHistoryNaturalAD : Prop :=
  ∀ W : Set (ℕ → ℕ),
    (∃ s : List (ℕ × ℕ) → ℕ, ∀ z : ℕ → ℕ × ℕ,
      (∀ n, (z n).1 = s (history z n)) → flatten z ∈ W) ∨
    ∃ s : List (ℕ × ℕ) → ℕ → ℕ, ∀ z : ℕ → ℕ × ℕ,
      (∀ n, (z n).2 = s (history z n) (z n).1) → flatten z ∉ W

private def fullHistI (s : List (ℕ × ℕ) → ℕ) (y : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n+1 => fullHistI s y n ++ [(s (fullHistI s y n), y n)]

private def fullHistII (s : List (ℕ × ℕ) → ℕ → ℕ) (x : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n+1 => fullHistII s x n ++ [(x n, s (fullHistII s x n) (x n))]

private theorem fullHistI_congr (s : List (ℕ × ℕ) → ℕ) {y y' : ℕ → ℕ} {n : ℕ}
    (h : ∀ j < n, y j = y' j) : fullHistI s y n = fullHistI s y' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fullHistI, fullHistI, ih (fun j hj => h j (hj.trans (Nat.lt_succ_self n))),
      h n (Nat.lt_succ_self n)]

private theorem fullHistII_congr (s : List (ℕ × ℕ) → ℕ → ℕ) {x x' : ℕ → ℕ} {n : ℕ}
    (h : ∀ j < n, x j = x' j) : fullHistII s x n = fullHistII s x' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fullHistII, fullHistII, ih (fun j hj => h j (hj.trans (Nat.lt_succ_self n))),
      h n (Nat.lt_succ_self n)]

private def padNat {n : ℕ} (w : Fin n → ℕ) (k : ℕ) : ℕ :=
  if h : k < n then w ⟨k,h⟩ else 0

theorem naturalAD_of_fullHistory (ad : FullHistoryNaturalAD) : NaturalAD := by
  intro W
  rcases ad W with ⟨S,hS⟩ | ⟨S,hS⟩
  · let s : StrategyI ℕ ℕ := fun n w => S (fullHistI S (padNat w) n)
    refine Or.inl ⟨s, fun y => hS (playI s y) ?_⟩
    have read (n : ℕ) : (playI s y n).1 = S (fullHistI S y n) := by
      change S (fullHistI S (padNat (fun i : Fin n => y i)) n) = _
      rw [fullHistI_congr S (y := padNat (fun i : Fin n => y i)) (y' := y)
        (fun j hj => by simp only [padNat, dite_eq_left hj])]
    have exactHistory (n : ℕ) : history (playI s y) n = fullHistI S y n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [history_succ, fullHistI, ih]
        exact congrArg (fun a => fullHistI S y n ++ [(a,y n)]) (read n)
    exact fun n => (read n).trans (congrArg S (exactHistory n).symm)
  · let s : StrategyII ℕ ℕ := fun n w => S (fullHistII S (padNat w) n) (w (Fin.last n))
    refine Or.inr ⟨s, fun x => hS (playII s x) ?_⟩
    have read (n : ℕ) : (playII s x n).2 = S (fullHistII S x n) (x n) := by
      change S (fullHistII S (padNat (fun i : Fin (n+1) => x i)) n) (x n) = _
      rw [fullHistII_congr S (x := padNat (fun i : Fin (n+1) => x i)) (x' := x)
        (fun j hj => by simp only [padNat, dite_eq_left (hj.trans (Nat.lt_succ_self n))])]
    have exactHistory (n : ℕ) : history (playII s x) n = fullHistII S x n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [history_succ, fullHistII, ih]
        exact congrArg (fun b => fullHistII S x n ++ [(x n,b)]) (read n)
    exact fun n => (read n).trans (congrArg (fun H => S H (x n)) (exactHistory n).symm)

abbrev LegalI (X Y : Type) := List (X × Y) → X → Prop
abbrev LegalII (X Y : Type) := List (X × Y) → X → Y → Prop

def Before {X Y : Type} (I : LegalI X Y) (J : LegalII X Y)
    (z : ℕ → X × Y) (n : ℕ) : Prop :=
  ∀ j < n, I (history z j) (z j).1 ∧ J (history z j) (z j).1 (z j).2

/-- The first illegal move loses immediately; if all moves are legal, use P. -/
def guardedPayoff {X Y : Type} (I : LegalI X Y) (J : LegalII X Y)
    (P : (ℕ → X × Y) → Prop) (z : ℕ → X × Y) : Prop :=
  (∃ k, Before I J z k ∧ I (history z k) (z k).1 ∧ ¬ J (history z k) (z k).1 (z k).2) ∨
    (∀ n, I (history z n) (z n).1 ∧ J (history z n) (z n).1 (z n).2) ∧ P z

theorem guarded_I_legal {X Y : Type} {I : LegalI X Y} {J : LegalII X Y}
    {P : (ℕ → X × Y) → Prop} {z : ℕ → X × Y} (win : guardedPayoff I J P z)
    {n : ℕ} (h : Before I J z n) : I (history z n) (z n).1 := by
  rcases win with ⟨k,hk,hi,hj⟩ | ⟨all,_⟩
  · rcases lt_trichotomy k n with lt | he | gt
    · exact (hj (h k lt).2).elim
    · simpa only [he] using hi
    · exact (hk n gt).1
  · exact (all n).1

theorem guarded_II_legal {X Y : Type} {I : LegalI X Y} {J : LegalII X Y}
    {P : (ℕ → X × Y) → Prop} {z : ℕ → X × Y} (win : ¬ guardedPayoff I J P z)
    {n : ℕ} (h : Before I J z n) (hi : I (history z n) (z n).1) :
    J (history z n) (z n).1 (z n).2 := by
  by_contra hj
  exact win (Or.inl ⟨n,h,hi,hj⟩)

theorem guarded_I_payoff {X Y : Type} {I : LegalI X Y} {J : LegalII X Y}
    {P : (ℕ → X × Y) → Prop} {z : ℕ → X × Y} (win : guardedPayoff I J P z)
    (hj : ∀ n, J (history z n) (z n).1 (z n).2) : P z := by
  rcases win with ⟨k,_,_,hn⟩ | ⟨_,ok⟩
  · exact (hn (hj k)).elim
  · exact ok

theorem guarded_II_payoff {X Y : Type} {I : LegalI X Y} {J : LegalII X Y}
    {P : (ℕ → X × Y) → Prop} {z : ℕ → X × Y} (win : ¬ guardedPayoff I J P z)
    (all : ∀ n, I (history z n) (z n).1 ∧ J (history z n) (z n).1 (z n).2) :
    ¬ P z := fun h => win (Or.inr ⟨all,h⟩)

theorem measureSelectionGames_of_naturalAD (ad : NaturalAD) (R : Tape → Tape → Prop) :
    MeasureSelectionGames R := by
  intro A ε _ _
  let I : LegalI (Bool × Bool) ClopenCode := fun _ _ => True
  let J : LegalII (Bool × Bool) ClopenCode := fun H _ C => fairHaar C.carrier ≤ ε H.length
  let P : (ℕ → (Bool × Bool) × ClopenCode) → Prop := fun z =>
    let r : Tape := fun n => (z n).1.1
    let t : Tape := fun n => (z n).1.2
    r ∈ A ∧ R r t ∧ ∀ n, r ∉ (z n).2.carrier
  rcases determined_encodable ad (false,false) (∅ : ClopenCode) (guardedPayoff I J P) with
    ⟨s, hs⟩ | ⟨s, hs⟩
  · refine Or.inl ⟨s, fun bans h => ?_⟩
    exact guarded_I_payoff (hs bans) (by simpa only [J, playI, history_length, measureLegalBans] using h)
  · refine Or.inr ⟨s, fun xs => ?_⟩
    have all (n : ℕ) : Before I J (playII s xs) n := by
      induction n with
      | zero => intro j h; omega
      | succ n ih =>
          intro j h
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with lt | e
          · exact ih j lt
          · subst j
            exact ⟨trivial, guarded_II_legal (hs xs) ih trivial⟩
    have both (n : ℕ) := all (n+1) n (Nat.lt_succ_self n)
    exact ⟨fun n => by simpa only [J, playII, history_length, measureSelectionBan] using (both n).2,
      guarded_II_payoff (hs xs) both⟩

private def claimPair : Claim ≃ ℚ × ℚ where
  toFun c := (c false,c true)
  invFun p b := if b then p.2 else p.1
  left_inv c := by funext b; cases b <;> rfl
  right_inv p := by cases p; rfl

local instance : Encodable Claim := Encodable.ofEquiv _ claimPair

private def asRound (p : Claim × Bool) : Round := ⟨p.1,p.2⟩

private def rawHistory (z : ℕ → Claim × Bool) (n : ℕ) : History :=
  (history z n).map asRound

@[simp] private theorem rawHistory_succ (z : ℕ → Claim × Bool) (n : ℕ) :
    rawHistory z (n+1) = rawHistory z n ++ [asRound (z n)] := by
  simp [rawHistory]

private def budgetI (ρ : Measure Tape) (v : ℚ) : LegalI Claim Bool :=
  fun H c => LegalClaim ρ v (H.map asRound) c

private def budgetII : LegalII Claim Bool := fun _ c b => 0 < c b

private def Iread (s : StrategyI Claim Bool) (H : History) : Claim :=
  s H.length (fun i => H[(i : ℕ)].answer)

private def IIread (s : StrategyII Claim Bool) (H : History) (c : Claim) : Bool :=
  s H.length (fun i => if h : (i : ℕ) < H.length then H[(i : ℕ)].ask else c)

private def extendHistory {A : Type} (H : History) (f : Round → A) (d : A)
    (n : ℕ) : A :=
  if h : n < H.length then f H[n] else d

@[simp] private theorem extendHistory_prefix {A : Type} (H : History) (f : Round → A)
    (d : A) : history (extendHistory H f d) H.length = H.map f := by
  simp only [history, extendHistory, Fin.isLt, dite_eq_left]
  exact List.ofFn_getElem_eq_map H f

private theorem prefix_values {A : Type} {H : History} {p : ℕ → A} {f : Round → A}
    (hp : history p H.length = H.map f) :
    (fun i : Fin H.length => p i) = (fun i : Fin H.length => f H[(i : ℕ)]) := by
  apply List.ofFn_injective
  exact hp.trans (List.ofFn_getElem_eq_map H f).symm

private theorem prefix_append_values {A : Type} {H : History} {r : Round}
    {p : ℕ → A} {f : Round → A}
    (hp : history p (H++[r]).length = (H++[r]).map f) :
    history p H.length = H.map f ∧ p H.length = f r := by
  have h : history p H.length ++ [p H.length] = H.map f ++ [f r] := by
    simpa only [List.length_append, List.length_singleton, history_succ, List.map_append,
      List.map_cons, List.map_nil] using hp
  obtain ⟨h₁,h₂⟩ := List.append_inj h (by simp)
  exact ⟨h₁,(List.cons.inj h₂).1⟩

private theorem I_move {s : StrategyI Claim Bool} {H : History} {p : Tape}
    (hp : history p H.length = H.map Round.answer) :
    (playI s p H.length).1 = Iread s H := by
  unfold playI Iread
  rw [prefix_values hp]

private theorem II_move {s : StrategyII Claim Bool} {H : History}
    {p : ℕ → Claim} {c : Claim}
    (hp : history p H.length = H.map Round.ask) (hc : p H.length = c) :
    (playII s p H.length).2 = IIread s H c := by
  unfold playII IIread
  change s H.length (fun i => p i) =
    s H.length (fun i => if h : (i : ℕ) < H.length then H[(i : ℕ)].ask else c)
  congr 1
  funext i
  by_cases hi : (i : ℕ) < H.length
  · rw [dite_eq_left hi]
    exact congrFun (prefix_values hp) ⟨i,hi⟩
  · rw [dite_eq_right hi]
    have ei : (i : ℕ) = H.length := by have := i.isLt; omega
    rw [ei, hc]

private theorem raw_prefix_I (ρ : Measure Tape) (v : ℚ) (s : StrategyI Claim Bool)
    (p : Tape) {H : History} (ok : LegalFollowing ρ v (AgreesI (Iread s)) H)
    (hp : history p H.length = H.map Round.answer) :
    rawHistory (playI s p) H.length = H ∧ Before (budgetI ρ v) budgetII (playI s p) H.length := by
  induction ok with
  | nil => simp [rawHistory,Before]
  | @append H c b old hi hj ha ih =>
    change c = Iread s H at ha
    obtain ⟨hprefix,hb⟩ := prefix_append_values hp
    obtain ⟨hH,hbefore⟩ := ih hprefix
    have first : (playI s p H.length).1 = c := (I_move hprefix).trans ha.symm
    have second : (playI s p H.length).2 = b := hb
    refine ⟨?_,?_⟩
    · simp only [List.length_append, List.length_singleton,rawHistory_succ,hH,asRound,first,second]
    · intro j hj'
      rw [List.length_append,List.length_singleton] at hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with lt | e
      · exact hbefore j lt
      · subst j
        refine ⟨?_, by simpa only [budgetII, first, second] using hj⟩
        change LegalClaim ρ v (rawHistory (playI s p) H.length) (playI s p H.length).1
        rwa [hH, first]

private theorem raw_prefix_II (ρ : Measure Tape) (v : ℚ) (s : StrategyII Claim Bool)
    (p : ℕ → Claim) {H : History} (ok : LegalFollowing ρ v (AgreesII (IIread s)) H)
    (hp : history p H.length = H.map Round.ask) :
    rawHistory (playII s p) H.length = H ∧ Before (budgetI ρ v) budgetII (playII s p) H.length := by
  induction ok with
  | nil => simp [rawHistory,Before]
  | @append H c b old hi hj ha ih =>
    change b = IIread s H c at ha
    obtain ⟨hprefix,hc⟩ := prefix_append_values hp
    obtain ⟨hH,hbefore⟩ := ih hprefix
    have first : (playII s p H.length).1 = c := hc
    have second : (playII s p H.length).2 = b := (II_move hprefix hc).trans ha.symm
    refine ⟨?_,?_⟩
    · simp only [List.length_append, List.length_singleton,rawHistory_succ,hH,asRound,first,second]
    · intro j hj'
      rw [List.length_append,List.length_singleton] at hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with lt | e
      · exact hbefore j lt
      · subst j
        refine ⟨?_, by simpa only [budgetII, first, second] using hj⟩
        change LegalClaim ρ v (rawHistory (playII s p) H.length) (playII s p H.length).1
        rwa [hH, first]

private theorem transcript_claims {x : Tape} {H : ℕ → History}
    (step : ∀ n, ∃ c : Claim, H (n+1) = H n ++ [⟨c,x n⟩]) :
    ∃ c : ℕ → Claim, ∀ n, H (n+1) = H n ++ [⟨c n,x n⟩] := by
  let c (n : ℕ) : Claim := (H (n+1)).getLast?.elim (fun _ => 0) Round.ask
  refine ⟨c, fun n => ?_⟩
  obtain ⟨u,hu⟩ := step n
  have eq : c n = u := by
    change (H (n+1)).getLast?.elim (fun _ => 0) Round.ask = u
    rw [hu,List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  rwa [eq]

private theorem transcript_reads {f : Type} (read : Round → f) {H : ℕ → History}
    {w : ℕ → f} {r : ℕ → Round} (h₀ : H 0 = [])
    (step : ∀ n, H (n+1) = H n ++ [r n]) (read_step : ∀ n, read (r n) = w n) :
    ∀ n, (H n).length = n ∧ history w n = (H n).map read := by
  intro n
  induction n with
  | zero => simp [h₀]
  | succ n ih => simp only [step n, List.length_append, List.length_singleton, ih.1,
      history_succ, List.map_append, List.map_cons, List.map_nil, ih.2, read_step n, and_self]

theorem budgetGameDetermined_of_naturalAD (ad : NaturalAD)
    (ρ : Measure Tape) (v : ℚ) (A : Set Tape) : BudgetGameDetermined ρ v A := by
  let I := budgetI ρ v
  let J := budgetII
  let P : (ℕ → Claim × Bool) → Prop := fun z => (fun n => (z n).2) ∈ A
  rcases determined_encodable ad (fun _ : Bool => (0 : ℚ)) false (guardedPayoff I J P) with
    ⟨s, hs⟩ | ⟨s, hs⟩
  · refine Or.inl ⟨Iread s, ?_, ?_⟩
    · intro H ok
      let p := extendHistory H Round.answer false
      have hp : history p H.length = H.map Round.answer := extendHistory_prefix ..
      obtain ⟨hH,hbefore⟩ := raw_prefix_I ρ v s p ok hp
      have this := guarded_I_legal (hs p) hbefore
      change LegalClaim ρ v (rawHistory (playI s p) H.length) (playI s p H.length).1 at this
      rwa [hH, I_move hp] at this
    · intro x H play
      obtain ⟨c,hc⟩ := transcript_claims (fun n => (play.2 n).2)
      have reads := transcript_reads Round.answer play.1 hc (fun n => rfl)
      have all (n : ℕ) : Before I J (playI s x) n := by
        have hp : history x (H n).length = (H n).map Round.answer := by
          rw [(reads n).1]; exact (reads n).2
        simpa only [(reads n).1] using (raw_prefix_I ρ v s x (play.2 n).1 hp).2
      exact guarded_I_payoff (hs x) (fun n => (all (n+1) n (Nat.lt_succ_self n)).2)
  · refine Or.inr ⟨IIread s, ?_, ?_⟩
    · intro H ok c legal
      let E : History := H ++ [⟨c,false⟩]
      let p := extendHistory E Round.ask (fun _ => 0)
      have hp : history p E.length = E.map Round.ask := extendHistory_prefix ..
      obtain ⟨hpre,hc⟩ := prefix_append_values hp
      obtain ⟨hH,hbefore⟩ := raw_prefix_II ρ v s p ok hpre
      have first : (playII s p H.length).1 = c := hc
      have hi : I (history (playII s p) H.length) (playII s p H.length).1 := by
        change LegalClaim ρ v (rawHistory (playII s p) H.length) (playII s p H.length).1
        rwa [hH, first]
      have this := guarded_II_legal (hs p) hbefore hi
      simpa only [J,budgetII,first,II_move hpre hc] using this
    · intro x H play
      obtain ⟨c,hc⟩ := transcript_claims (fun n => (play.2 n).2)
      have reads := transcript_reads Round.ask play.1 hc (fun n => rfl)
      have matchHist (n : ℕ) : rawHistory (playII s c) n = H n ∧
          Before I J (playII s c) n := by
        have hp : history c (H n).length = (H n).map Round.ask := by
          rw [(reads n).1]; exact (reads n).2
        simpa only [(reads n).1] using raw_prefix_II ρ v s c (play.2 n).1 hp
      have eqBits : (fun n => (playII s c n).2) = x := by
        funext n
        have eq := (matchHist (n+1)).1
        rw [rawHistory_succ, (matchHist n).1, hc n] at eq
        exact congrArg Round.answer (List.cons.inj (List.append_cancel_left eq)).1
      have no := guarded_II_payoff (hs c) (fun n => (matchHist (n+1)).2 n (Nat.lt_succ_self n))
      change (fun n => (playII s c n).2) ∉ A at no
      rwa [eqBits] at no

theorem rawTapeDeterminacy_of_naturalAD (ad : NaturalAD) : RawTapeDeterminacy := by
  intro ρ _ A v _ _
  exact budgetGameDetermined_of_naturalAD ad ρ v _


/-- The same ordinary AD hypothesis provides both actual game families.
In particular its second component applies to each finite-roster request. -/
theorem chapter8_game_instances_of_naturalAD (ad : NaturalAD) :
    RawTapeDeterminacy ∧ ∀ R : Tape → Tape → Prop, MeasureSelectionGames R :=
  ⟨rawTapeDeterminacy_of_naturalAD ad, fun R => measureSelectionGames_of_naturalAD ad R⟩

theorem chapter8_game_instances_of_fullHistoryAD (ad : FullHistoryNaturalAD) :
    RawTapeDeterminacy ∧ ∀ R : Tape → Tape → Prop, MeasureSelectionGames R :=
  chapter8_game_instances_of_naturalAD (naturalAD_of_fullHistory ad)

end InvariantsUniversality.Chapter8.OrdinaryAD

#print axioms InvariantsUniversality.Chapter8.OrdinaryAD.naturalAD_of_fullHistory
#print axioms InvariantsUniversality.Chapter8.OrdinaryAD.determined_encodable
#print axioms InvariantsUniversality.Chapter8.OrdinaryAD.measureSelectionGames_of_naturalAD
#print axioms InvariantsUniversality.Chapter8.OrdinaryAD.budgetGameDetermined_of_naturalAD
#print axioms InvariantsUniversality.Chapter8.OrdinaryAD.rawTapeDeterminacy_of_naturalAD

#print axioms InvariantsUniversality.Chapter8.OrdinaryAD.chapter8_game_instances_of_naturalAD

#print axioms InvariantsUniversality.Chapter8.OrdinaryAD.chapter8_game_instances_of_fullHistoryAD

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open scoped Classical
open Set Function Filter MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions

theorem printed_finite_slices_8_3_1_of_fullHistoryAD (a : Tape)
    (H : QuotientCarrier ActualDegrees→Finset (QuotientCarrier ActualDegrees))
    (ad : InvariantsUniversality.Chapter8.OrdinaryAD.FullHistoryNaturalAD) :
    ∃ K : Finset (QuotientCarrier ActualDegrees),
      ∀ᵐ w ∂fairHaar,K⊆H (actualDegree (join (a,w))) ∧ ∀ d,
        d∈H (actualDegree (join (a,w)))\K →
          ∀ y,actualDegree y=d→ActualTuringLe (join (a,w)) y :=
  printed_finite_slices_8_3_1 a H
    (InvariantsUniversality.Chapter8.OrdinaryAD.chapter8_game_instances_of_fullHistoryAD ad).1
    (fun _ _ => (InvariantsUniversality.Chapter8.OrdinaryAD.chapter8_game_instances_of_fullHistoryAD ad).2 _)

theorem printed_finite_slices_8_3_1_singleton_of_fullHistoryAD (a : Tape)
    (H : QuotientCarrier ActualDegrees→QuotientCarrier ActualDegrees)
    (ad : InvariantsUniversality.Chapter8.OrdinaryAD.FullHistoryNaturalAD) :
    let constant := ∃ d,∀ᵐ w ∂fairHaar,H (actualDegree (join (a,w)))=d
    let above := ∀ᵐ w ∂fairHaar,∀ y,actualDegree y=H (actualDegree (join (a,w)))→
      ActualTuringLe (join (a,w)) y
    (constant ∨ above) ∧ ¬(constant ∧ above) :=
  printed_finite_slices_8_3_1_singleton a H
    (InvariantsUniversality.Chapter8.OrdinaryAD.chapter8_game_instances_of_fullHistoryAD ad).1
    (fun _ _ => (InvariantsUniversality.Chapter8.OrdinaryAD.chapter8_game_instances_of_fullHistoryAD ad).2 _)

end InvariantsUniversality.InvariantChoice.FiniteSlices

#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.printed_finite_slices_8_3_1_of_fullHistoryAD
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.printed_finite_slices_8_3_1_singleton_of_fullHistoryAD

namespace InvariantsUniversality.Chapter8.OrdinaryAD

abbrev FullStrategyI (X Y : Type) := List (X × Y) → X
abbrev FullStrategyII (X Y : Type) := List (X × Y) → X → Y

def FullDetermined {X Y : Type} (P : (ℕ → X × Y) → Prop) : Prop :=
  (∃ s : FullStrategyI X Y, ∀ z, (∀ n, (z n).1 = s (history z n)) → P z) ∨
  (∃ s : FullStrategyII X Y, ∀ z, (∀ n, (z n).2 = s (history z n) (z n).1) → ¬ P z)

private theorem strategyI_index_cast {X Y : Type} (s : StrategyI X Y) {m n : ℕ}
    (e : m = n) (f : Fin n → Y) : s m (fun i => f (Fin.cast e i)) = s n f := by
  subst n
  rfl

private theorem strategyII_index_cast {X Y : Type} (s : StrategyII X Y) {m n : ℕ}
    (e : m = n) (f : Fin (n+1) → X) :
    s m (fun i => f (Fin.cast (congrArg (·+1) e) i)) = s n f := by
  subst n
  rfl

private theorem history_value {Z : Type} (z : ℕ → Z) (n : ℕ)
    (i : Fin (history z n).length) : (history z n)[(i : ℕ)] = z i := by
  change (List.ofFn (fun j : Fin n => z j))[(i : ℕ)] = _
  rw [List.getElem_ofFn]

theorem fullDetermined_of_determined {X Y : Type} {P : (ℕ → X × Y) → Prop}
    (det : Determined P) : FullDetermined P := by
  rcases det with ⟨s,hs⟩ | ⟨s,hs⟩
  · let t : FullStrategyI X Y := fun H => s H.length (fun i => H[(i : ℕ)].2)
    refine Or.inl ⟨t, fun z agrees => ?_⟩
    let y : ℕ → Y := fun n => (z n).2
    have move (n : ℕ) : t (history z n) = s n (fun i => y i) := by
      have hn := history_length z n
      change s (history z n).length (fun i => (history z n)[(i : ℕ)].2) = _
      have eq : (fun i : Fin (history z n).length => (history z n)[(i : ℕ)].2) =
          (fun i => y (Fin.cast hn i)) := by
        funext i
        exact congrArg Prod.snd (history_value z n i)
      rw [eq]
      exact strategyI_index_cast s hn (fun i : Fin n => y i)
    have eq : playI s y = z := by
      funext n
      exact Prod.ext ((move n).symm.trans (agrees n).symm) rfl
    exact eq ▸ hs y
  · let t : FullStrategyII X Y := fun H x =>
      s H.length (fun i => if h : (i : ℕ) < H.length then H[(i : ℕ)].1 else x)
    refine Or.inr ⟨t, fun z agrees => ?_⟩
    let x : ℕ → X := fun n => (z n).1
    have move (n : ℕ) : t (history z n) (z n).1 = s n (fun i => x i) := by
      have hn := history_length z n
      have eq : (fun i : Fin ((history z n).length+1) =>
          if h : (i : ℕ) < (history z n).length then (history z n)[(i : ℕ)].1 else (z n).1) =
          (fun i => x (Fin.cast (congrArg (·+1) hn) i)) := by
        funext i
        by_cases hi : (i : ℕ) < (history z n).length
        · rw [dite_eq_left hi]
          exact congrArg Prod.fst (history_value z n ⟨i,hi⟩)
        · rw [dite_eq_right hi]
          have e : (i : ℕ) = n := by have := i.isLt; omega
          change (z n).1 = (z (i : ℕ)).1
          rw [e]
      dsimp [t]
      rw [eq]
      exact strategyII_index_cast s hn (fun i : Fin (n+1) => x i)
    have eq : playII s x = z := by
      funext n
      exact Prod.ext rfl ((move n).symm.trans (agrees n).symm)
    exact eq ▸ hs x

def extendList {X : Type} (H : List X) (d : X) (n : ℕ) : X :=
  (H[n]?).getD d

theorem history_extendList {X : Type} (H : List X) (d : X) :
    history (extendList H d) H.length = H := by
  unfold history extendList
  calc
    _ = List.ofFn (fun i : Fin H.length => H[(i : ℕ)]) := by
      congr 1
      funext i
      simp only [List.getElem?_eq_getElem i.isLt, Option.getD_some]
    _ = H := List.ofFn_getElem

theorem extendList_at_length {X : Type} (H : List X) (d : X) :
    extendList H d H.length = d := by simp [extendList]

end InvariantsUniversality.Chapter8.OrdinaryAD

namespace InvariantsUniversality.Chapter8.ClassHitTests

open InvariantsUniversality.Chapter8.OrdinaryAD

private def sparseIPlay (s : TreeI) (v : ℕ → TreeReply) (n : ℕ) : ℕ × TreeReply :=
  (s (againstI s v n), v n)

private def sparseIIPlay (s : TreeII) (v : Baire) (n : ℕ) : ℕ × TreeReply :=
  (v n, s (againstII s v n) (v n))

private theorem sparseIPlay_history (s : TreeI) (v : ℕ → TreeReply) (n : ℕ) :
    history (sparseIPlay s v) n = againstI s v n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [history_succ,againstI,historyStep,sparseIPlay,ih]

private theorem sparseIIPlay_history (s : TreeII) (v : Baire) (n : ℕ) :
    history (sparseIIPlay s v) n = againstII s v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change history (sparseIIPlay s v) (n+1) = expectedII s (history v (n+1))
    rw [history_succ, history_succ, expectedII_append, ih]
    rfl

theorem sparseTreeGameDetermined_of_naturalAD (ad : NaturalAD) (G : Set NatWord → Prop) :
    SparseTreeGameDetermined G := by
  let I : LegalI ℕ TreeReply := fun _ _ => True
  let J : LegalII ℕ TreeReply := legalTreeReply
  let P : (ℕ → ℕ × TreeReply) → Prop := fun z => ¬ Nonempty (SparseTreeSuccess G (history z))
  rcases fullDetermined_of_determined
    (determined_encodable ad 0 ((0,[]) : TreeReply) (guardedPayoff I J P)) with
      ⟨s,hs⟩ | ⟨s,hs⟩
  · refine Or.inl ⟨s,fun v hv => ?_⟩
    let z := sparseIPlay s v
    have win : guardedPayoff I J P z := hs z fun n => by
      simp only [z,sparseIPlay_history,sparseIPlay]
    have hJ : ∀ n, J (history z n) (z n).1 (z n).2 := fun n => by
      simpa only [J,z,sparseIPlay_history,sparseIPlay] using hv n
    have eq : history z = againstI s v := funext (sparseIPlay_history s v)
    have out := guarded_I_payoff win hJ
    change ¬ Nonempty (SparseTreeSuccess G (history z)) at out
    rwa [eq] at out
  · have win (v : Baire) : ¬guardedPayoff I J P (sparseIIPlay s v) :=
      hs (sparseIIPlay s v) fun n => by
        simp only [sparseIIPlay_history,sparseIIPlay]
    have legal (v : Baire) (n : ℕ) : Before I J (sparseIIPlay s v) n := by
      induction n with
      | zero => intro j nj; omega
      | succ n ih =>
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact ih j h
        · subst j
          exact ⟨trivial,guarded_II_legal (win v) ih trivial⟩
    have all (v : Baire) (n : ℕ) := legal v (n+1) n (Nat.lt_succ_self n)
    refine Or.inr ⟨s, ?_, ?_⟩
    · intro D d
      let v : Baire := extendList D d
      have e : againstII s v D.length = expectedII s D := by
        change expectedII s (history v D.length) = expectedII s D
        rw [history_extendList]
      have r : v D.length = d := extendList_at_length D d
      simpa only [J,sparseIIPlay_history,sparseIIPlay,e,r] using (all v D.length).2
    · intro v
      have out := guarded_II_payoff (win v) (all v)
      change ¬ ¬ Nonempty (SparseTreeSuccess G (history (sparseIIPlay s v))) at out
      have eq : history (sparseIIPlay s v) = againstII s v := funext (sparseIIPlay_history s v)
      rw [eq] at out
      exact not_not.mp out

theorem locallyDeterminedSparseGames_of_naturalAD (ad : NaturalAD) {Y : Type*}
    (q : Tape → QuotientCarrier Y) (τ : Measure (QuotientCarrier Y)) :
    LocallyDeterminedSparseGames q τ := by
  intro A g hg
  exact sparseTreeGameDetermined_of_naturalAD ad _

end InvariantsUniversality.Chapter8.ClassHitTests

namespace InvariantsUniversality.Chapter8.ClassHitTests

open InvariantsUniversality.Chapter8.OrdinaryAD

private def lotteryIPlay (s : LotteryI) (v : ℕ → ClopenCode) (n : ℕ) :
    DyadicOffer × ClopenCode := (s (playAgainstLotteryI s v n), v n)

private def lotteryIIPlay (s : LotteryII) (v : ℕ → DyadicOffer) (n : ℕ) :
    DyadicOffer × ClopenCode := (v n, actualLotteryII s v n)

private theorem lotteryIPlay_history (s : LotteryI) (v : ℕ → ClopenCode) (n : ℕ) :
    history (lotteryIPlay s v) n = playAgainstLotteryI s v n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [history_succ,playAgainstLotteryI,lotteryHistStep,lotteryIPlay,ih]

private theorem lotteryIIPlay_history (s : LotteryII) (v : ℕ → DyadicOffer) (n : ℕ) :
    history (lotteryIIPlay s v) n = playPrefixLotteryII s (offerPrefix v n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [history_succ, offerPrefix_succ, ih, playPrefixLotteryII, List.foldl_append,
      List.foldl_cons, List.foldl_nil, lotteryHistStep, lotteryIIPlay,actualLotteryII]

theorem lotteryGameDetermined_of_naturalAD (ad : NaturalAD) {Y : Type*}
    (q : Tape → QuotientCarrier Y) (τ : Measure (QuotientCarrier Y)) :
    LotteryGameDetermined q τ := by
  let I : LegalI DyadicOffer ClopenCode := fun H L => legalOffer H.length L
  let J : LegalII DyadicOffer ClopenCode := fun _ L C => lotterySupport L C
  let P : (ℕ → DyadicOffer × ClopenCode) → Prop := fun z =>
    ClassSmall q τ (coversInfinitely (fun n => (z n).2))
  let L₀ : DyadicOffer := ⟨0,fun _ => ∅⟩
  rcases fullDetermined_of_determined
      (determined_encodable ad L₀ (∅ : ClopenCode) (guardedPayoff I J P)) with
      ⟨s,hs⟩ | ⟨s,hs⟩
  · have win (v : ℕ → ClopenCode) : guardedPayoff I J P (lotteryIPlay s v) :=
      hs (lotteryIPlay s v) fun n => by simp only [lotteryIPlay_history,lotteryIPlay]
    refine Or.inl ⟨s,?_,?_⟩
    · intro v n hv
      let z := lotteryIPlay s v
      have legalBefore (k : ℕ) (kn : k≤n) : Before I J z k := by
        induction k with
        | zero => intro j hj; omega
        | succ k ih =>
          have b := ih (Nat.le_of_succ_le kn)
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
          · exact b j h
          · subst j
            refine ⟨guarded_I_legal (win v) b, ?_⟩
            simpa only [J,z,lotteryIPlay_history,lotteryIPlay] using hv k (by omega)
      have out := guarded_I_legal (win v) (legalBefore n le_rfl)
      simpa only [I,history_length,lotteryIPlay] using out
    · intro v legal
      have hJ : ∀ n, J (history (lotteryIPlay s v) n) (lotteryIPlay s v n).1
          (lotteryIPlay s v n).2 := by
        simpa only [J,lotteryIPlay_history,lotteryIPlay] using legal
      exact guarded_I_payoff (win v) hJ
  · have win (v : ℕ → DyadicOffer) : ¬guardedPayoff I J P (lotteryIIPlay s v) :=
      hs (lotteryIIPlay s v) fun n => by
        simp only [lotteryIIPlay_history,lotteryIIPlay,actualLotteryII]
    have legalBefore (v : ℕ → DyadicOffer) (n : ℕ) (hv : ∀ j<n,legalOffer j (v j)) :
        Before I J (lotteryIIPlay s v) n := by
      induction n with
      | zero => intro j hj; omega
      | succ n ih =>
        have b := ih (fun j hj => hv j (hj.trans (Nat.lt_succ_self n)))
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · exact b j h
        · subst j
          have hi : I (history (lotteryIIPlay s v) n) (lotteryIIPlay s v n).1 := by
            simpa only [I,history_length,lotteryIIPlay] using hv n (Nat.lt_succ_self n)
          exact ⟨hi,guarded_II_legal (win v) b hi⟩
    refine Or.inr ⟨s,?_,?_⟩
    · intro V hV L hL
      let v := extendList V L
      have read (n : ℕ) (h : n<V.length) : v n = V[n] := by
        simp only [v,extendList,List.getElem?_eq_getElem h,Option.getD_some]
      have current : v V.length = L := extendList_at_length V L
      have hall (n : ℕ) (hn : n<V.length) : legalOffer n (v n) := by
        rw [read n hn]
        exact hV ⟨n,hn⟩
      have b := legalBefore v V.length hall
      have hi : I (history (lotteryIIPlay s v) V.length) (lotteryIIPlay s v V.length).1 := by
        simpa only [I,history_length,lotteryIIPlay,current] using hL
      have out := guarded_II_legal (win v) b hi
      have e : offerPrefix v V.length = V := history_extendList V L
      simpa only [J,lotteryIIPlay,actualLotteryII,e,current] using out
    · intro v hv
      exact guarded_II_payoff (win v) (fun n =>
        legalBefore v (n+1) (fun j _ => hv j) n (Nat.lt_succ_self n))

end InvariantsUniversality.Chapter8.ClassHitTests

namespace InvariantsUniversality.Chapter8.MissingMass

open InvariantsUniversality.Chapter8.OrdinaryAD

theorem missingMassLocalGames_of_fullHistoryAD (ad : FullHistoryNaturalAD) {Y : Type*}
    (q : Tape → QuotientCarrier Y) : MissingMassLocalGames q := by
  have n := naturalAD_of_fullHistory ad
  exact ⟨rawTapeDeterminacy_of_naturalAD n,
    fun τ _ => locallyDeterminedSparseGames_of_naturalAD n q τ,
    fun τ _ => lotteryGameDetermined_of_naturalAD n q τ⟩

end InvariantsUniversality.Chapter8.MissingMass

#print axioms InvariantsUniversality.Chapter8.OrdinaryAD.fullDetermined_of_determined
#print axioms InvariantsUniversality.Chapter8.ClassHitTests.sparseTreeGameDetermined_of_naturalAD
#print axioms InvariantsUniversality.Chapter8.ClassHitTests.lotteryGameDetermined_of_naturalAD
#print axioms InvariantsUniversality.Chapter8.MissingMass.missingMassLocalGames_of_fullHistoryAD

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.DegreeObstructions
noncomputable section

def bitHistoryIndex : Word→ℕ
  | [] => 1
  | b::H => 2*bitHistoryIndex H+b.toNat

theorem bitHistoryIndex_pos (H : Word) : 0<bitHistoryIndex H := by
  induction H with
  | nil => decide
  | cons b H ih =>
    change 0<2*bitHistoryIndex H+b.toNat
    omega

theorem bitHistoryIndex_injective : Injective bitHistoryIndex := by
  intro H K h
  induction H generalizing K with
  | nil =>
    cases K with
    | nil => rfl
    | cons b K =>
      change 1=2*bitHistoryIndex K+b.toNat at h
      have p := bitHistoryIndex_pos K
      omega
  | cons b H ih =>
    cases K with
    | nil =>
      change 2*bitHistoryIndex H+b.toNat=1 at h
      have p := bitHistoryIndex_pos H
      omega
    | cons c K =>
      change 2*bitHistoryIndex H+b.toNat=2*bitHistoryIndex K+c.toNat at h
      have b0 : b.toNat≤1 := by cases b <;> decide
      have c0 : c.toNat≤1 := by cases c <;> decide
      have eq : bitHistoryIndex H=bitHistoryIndex K := by omega
      have eq' : b.toNat=c.toNat := by omega
      have bc : b=c := by cases b <;> cases c <;> simp_all
      rw [ih eq,bc]

theorem own_strategy_code (s : Word→Bool) :
    ∃ p : Tape,∀ H,p (bitHistoryIndex H)=s H := by
  classical
  refine ⟨fun i=>if h : ∃ H,bitHistoryIndex H=i then s h.choose else false,?_⟩
  intro H
  have h : ∃ J,bitHistoryIndex J=bitHistoryIndex H := ⟨H,rfl⟩
  change (if h : ∃ J,bitHistoryIndex J=bitHistoryIndex H then s h.choose else false)=s H
  rw [dite_eq_left h,bitHistoryIndex_injective h.choose_spec]

def playsOwnTurn (first : Bool) (n : ℕ) : Prop := n%2=(if first then 0 else 1)

instance playsOwnTurn_decidable (first : Bool) (n : ℕ) : Decidable (playsOwnTurn first n) :=
  inferInstanceAs (Decidable (_ = _))

def readTurn (first : Bool) (p r : Tape) (k h : ℕ) : Bool :=
  if playsOwnTurn first k then p h else r (k/2)

def runHistory (first : Bool) (p r : Tape) : ℕ→ℕ
  | 0 => 1
  | n+1 => 2*runHistory first p r n+(readTurn first p r n (runHistory first p r n)).toNat

def coneGamePlay (first : Bool) (p r : Tape) : Tape :=
  fun n=>readTurn first p r n (runHistory first p r n)

def partialConeGameHistory (first : Bool) (p r : Tape) : ℕ→Word
  | 0 => []
  | n+1 => coneGamePlay first p r n :: partialConeGameHistory first p r n

theorem runHistory_codes_exact (first : Bool) (p r : Tape) (n : ℕ) :
    runHistory first p r n=bitHistoryIndex (partialConeGameHistory first p r n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2*runHistory first p r n+(coneGamePlay first p r n).toNat=
      2*bitHistoryIndex (partialConeGameHistory first p r n)+(coneGamePlay first p r n).toNat
    rw [ih]

theorem readTurn_other (first : Bool) (p r : Tape) (n : ℕ) :
    coneGamePlay first p r (2*n+(if first then 1 else 0))=r n := by
  unfold coneGamePlay readTurn playsOwnTurn
  cases first <;> simp only [Bool.false_eq_true,ite_false,ite_true,add_zero] <;>
    split <;> congr 1 <;> omega

end
end InvariantsUniversality.Chapter8.DegreeObstructions

namespace InvariantsUniversality.Chapter8.DegreeObstructions

open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.Chapter8.MissingMass

private theorem chronological_cone_history (first : Bool) (p x : Tape) (n : ℕ) :
    (partialConeGameHistory first p x n).reverse = history (coneGamePlay first p x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [partialConeGameHistory, List.reverse_cons, ih, history_succ]

private theorem cone_partial_length (first : Bool) (p x : Tape) (n : ℕ) :
    (partialConeGameHistory first p x n).length = n := by
  simpa only [List.length_reverse, history_length] using
    congrArg List.length (chronological_cone_history first p x n)

private theorem history_read {X : Type} (x : ℕ → X) {n j : ℕ} (hj : j < n) :
    ((history x n)[j]?) = Option.some (x j) := by
  rw [List.getElem?_eq_getElem (by simpa only [history_length] using hj)]
  simp only [history, List.getElem_ofFn]

private def opponentWordRead (H : Word) (j : ℕ) : Bool := (H.reverse[j]?).getD false

private def codeOwnI (s : StrategyI Bool Bool) (H : Word) : Bool :=
  s (H.length/2) (fun i => opponentWordRead H (2*i+1))

private def codeOwnII (s : StrategyII Bool Bool) (H : Word) : Bool :=
  s (H.length/2) (fun i => opponentWordRead H (2*i))

private theorem ownI_reads (s : StrategyI Bool Bool) {p : Tape}
    (hp : ∀ H, p (bitHistoryIndex H) = codeOwnI s H) (r : Tape) (n : ℕ) :
    coneGamePlay true p r (2*n) = (playI s r n).1 := by
  have myTurn : playsOwnTurn true (2*n) := by change (2*n)%2=0; omega
  change readTurn true p r (2*n) (runHistory true p r (2*n)) = _
  rw [readTurn, ite_eq_left myTurn, runHistory_codes_exact, hp]
  unfold codeOwnI
  have length : (partialConeGameHistory true p r (2*n)).length/2 = n := by
    rw [cone_partial_length]; omega
  rw [length]
  change s n _ = s n _
  congr 1
  funext i
  have hi : 2 * (i : ℕ) + 1 < 2*n := by have := i.isLt; omega
  rw [opponentWordRead, chronological_cone_history, history_read _ hi]
  exact readTurn_other true p r i

private theorem ownII_reads (s : StrategyII Bool Bool) {p : Tape}
    (hp : ∀ H, p (bitHistoryIndex H) = codeOwnII s H) (r : Tape) (n : ℕ) :
    coneGamePlay false p r (2*n+1) = (playII s r n).2 := by
  have myTurn : playsOwnTurn false (2*n+1) := by change (2*n+1)%2=1; omega
  change readTurn false p r (2*n+1) (runHistory false p r (2*n+1)) = _
  rw [readTurn, ite_eq_left myTurn, runHistory_codes_exact, hp]
  unfold codeOwnII
  have length : (partialConeGameHistory false p r (2*n+1)).length/2 = n := by
    rw [cone_partial_length]; omega
  rw [length]
  change s n _ = s n _
  congr 1
  funext i
  have hi : 2 * (i : ℕ) < 2*n+1 := by have := i.isLt; omega
  rw [opponentWordRead, chronological_cone_history, history_read _ hi]
  change coneGamePlay false p r (2 * (i : ℕ)) = r i
  exact readTurn_other false p r i

/-- Ordinary AD for the real coded binary game, literally replayed using its
existing Turing-readable full history indices. -/
theorem binaryOracleGameDetermined_of_naturalAD (ad : NaturalAD) (Q : Tape → Prop) :
    (∃ p : Tape, ∀ r, Q (coneGamePlay true p r)) ∨
    (∃ p : Tape, ∀ r, ¬ Q (coneGamePlay false p r)) := by
  let P : (ℕ → Bool × Bool) → Prop := fun z =>
    Q (join ((fun n => (z n).1), (fun n => (z n).2)))
  rcases determined_encodable ad false false P with ⟨s,hs⟩ | ⟨s,hs⟩
  · obtain ⟨p,hp⟩ := own_strategy_code (codeOwnI s)
    refine Or.inl ⟨p,fun r => ?_⟩
    have h : split (coneGamePlay true p r) =
        ((fun n => (playI s r n).1),(fun n => (playI s r n).2)) := by
      refine Prod.ext (funext (ownI_reads s hp r)) (funext fun i => ?_)
      exact readTurn_other true p r i
    have h' := hs r
    change Q (join ((fun n => (playI s r n).1), (fun n => (playI s r n).2))) at h'
    rwa [← h, join_split] at h'
  · obtain ⟨p,hp⟩ := own_strategy_code (codeOwnII s)
    refine Or.inr ⟨p,fun r => ?_⟩
    have h : split (coneGamePlay false p r) =
        ((fun n => (playII s r n).1),(fun n => (playII s r n).2)) := by
      refine Prod.ext (funext fun i => ?_) (funext (ownII_reads s hp r))
      change coneGamePlay false p r (2 * i) = r i
      exact readTurn_other false p r i
    have h' := hs r
    change ¬ Q (join ((fun n => (playII s r n).1), (fun n => (playII s r n).2))) at h'
    rwa [← h, join_split] at h'

end InvariantsUniversality.Chapter8.DegreeObstructions

#print axioms InvariantsUniversality.Chapter8.DegreeObstructions.binaryOracleGameDetermined_of_naturalAD


open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open scoped ENNReal Topology BigOperators

namespace InvariantsUniversality.Chapter8.DegreeObstructions

open InvariantsUniversality.InvariantChoice.FiniteSlices

theorem join_tape_left_reducible (x y : Tape) : ActualTuringLe x (join (x,y)) :=
  physicalInterleaveTape_left_reduces x y

theorem join_tape_right_reducible (x y : Tape) : ActualTuringLe y (join (x,y)) :=
  physicalInterleaveTape_right_reduces x y

theorem lowerTapes_countable (y : Tape) : {x | ActualTuringLe x y}.Countable :=
  actualTapeReducesTo_countable y

theorem actualDegree_fibres_countable (d : QuotientCarrier ActualDegrees) :
    (actualDegree ⁻¹' {d}).Countable := by
  obtain ⟨y,rfl⟩ := actualDegree_surjective d
  exact (lowerTapes_countable y).mono fun x hx => ((actualDegree_eq_iff x y).mp hx).1

end InvariantsUniversality.Chapter8.DegreeObstructions

namespace InvariantsUniversality.Chapter8.EventualIdealMembership

open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.InvariantChoice.FiniteSlices

theorem actual_turing_join {a b x : Tape} (ha : ActualTuringLe a x) (hb : ActualTuringLe b x) :
    ActualTuringLe (join (a,b)) x :=
  physicalInterleaveTape_least ha hb

end InvariantsUniversality.Chapter8.EventualIdealMembership

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.DegreeObstructions
noncomputable section


open InvariantsUniversality.InvariantChoice.FiniteSlices (ActualTotalRecursiveIn)

theorem partRecursiveIn_change {O : Set (ℕ →. ℕ)} {f g : ℕ →. ℕ}
    (h : Nat.RecursiveIn O f) (he : ∀ n, f n = g n) : Nat.RecursiveIn O g :=
  (funext he) ▸ h

theorem totalRecursiveIn_change {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (h : TotalRecursiveIn O f) (he : ∀ n, f n = g n) : TotalRecursiveIn O g :=
  (funext he) ▸ h

theorem totalRecursiveIn_comp {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (hf : TotalRecursiveIn O f) (hg : TotalRecursiveIn O g) :
    TotalRecursiveIn O (f ∘ g) := ActualTotalRecursiveIn.comp hf hg

theorem totalRecursiveIn_pair {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (hf : TotalRecursiveIn O f) (hg : TotalRecursiveIn O g) :
    TotalRecursiveIn O (fun n => Nat.pair (f n) (g n)) := ActualTotalRecursiveIn.pair hf hg

/-- Both the alternating game history and the finite-prefix history use
exactly this native double-and-record loop. No generic Primrec API needed. -/
def doubleRecord (g : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * doubleRecord g n + g n (doubleRecord g n)

theorem doubleRecord_recursive {O : Set (ℕ →. ℕ)} {g : ℕ → ℕ → ℕ}
    (hg : TotalRecursiveIn O (fun z => g z.unpair.1 z.unpair.2)) :
    TotalRecursiveIn O (doubleRecord g) := by
  have hLast : TotalRecursiveIn O (fun z : ℕ => z.unpair.2.unpair.2) :=
    ActualTotalRecursiveIn.comp (O:=O) ActualTotalRecursiveIn.right ActualTotalRecursiveIn.right
  have hBit : TotalRecursiveIn O (fun z : ℕ => g z.unpair.2.unpair.1 z.unpair.2.unpair.2) :=
    ActualTotalRecursiveIn.comp hg ActualTotalRecursiveIn.right
  have step : TotalRecursiveIn O (fun z : ℕ => 2*z.unpair.2.unpair.2 +
      g z.unpair.2.unpair.1 z.unpair.2.unpair.2) :=
    ActualTotalRecursiveIn.sum (ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.mulConst 2) hLast) hBit
  have st := Nat.RecursiveIn.prec (ActualTotalRecursiveIn.const (O:=O) 1) step
  let step' (n : ℕ) (p : Part ℕ) := p.bind fun v => Part.some (2*v+g n v)
  have decoded (n : ℕ) : Nat.rec (motive:=fun _ => Part ℕ) (Part.some 1) step' n =
      Part.some (doubleRecord g n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        change step' n (Nat.rec (motive:=fun _ => Part ℕ) (Part.some 1) step' n) = _
        rw [ih]
        exact Part.bind_some _ _
  have e : TotalRecursiveIn O (fun n : ℕ => doubleRecord g n.unpair.2) := by
    apply partRecursiveIn_change st
    intro n
    simp only [Nat.unpair_pair]
    change Nat.rec (motive:=fun _ => Part ℕ) (Part.some 1) step' n.unpair.2 = _
    exact decoded n.unpair.2
  have inp : TotalRecursiveIn O (fun n : ℕ => Nat.pair 0 n) :=
    ActualTotalRecursiveIn.pair ActualTotalRecursiveIn.zero ActualTotalRecursiveIn.id
  exact totalRecursiveIn_change (totalRecursiveIn_comp e inp) (fun n => by
    simp only [Function.comp_apply, Nat.unpair_pair])

theorem coneGame_read_recursive (first : Bool) (p r : Tape) {O : Set (ℕ→.ℕ)}
    (pp : TotalRecursiveIn O (tapeNat p)) (rr : TotalRecursiveIn O (tapeNat r)) :
    TotalRecursiveIn O (fun n => (readTurn first p r n.unpair.1 n.unpair.2).toNat) := by
  have half : TotalRecursiveIn O (fun n : ℕ => n.unpair.1/2) :=
    ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.divideConst (base:=2) (by decide)) ActualTotalRecursiveIn.left
  have parity : TotalRecursiveIn O (fun n : ℕ => n.unpair.1%2) :=
    ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.modConst (base:=2) (by decide)) ActualTotalRecursiveIn.left
  have pc : TotalRecursiveIn O (fun n : ℕ => tapeNat p n.unpair.2) :=
    totalRecursiveIn_comp pp ActualTotalRecursiveIn.right
  have rc : TotalRecursiveIn O (fun n : ℕ => tapeNat r (n.unpair.1/2)) :=
    totalRecursiveIn_comp rr half
  apply totalRecursiveIn_change (ActualTotalRecursiveIn.branchEqConst
    (if first then 0 else 1) parity pc rc)
  intro n
  by_cases h : n.unpair.1%2 = (if first then 0 else 1) <;> simp [h,readTurn,playsOwnTurn,tapeNat]

theorem coneGame_history_recursive (first : Bool) (p r : Tape) {O : Set (ℕ→.ℕ)}
    (pp : TotalRecursiveIn O (tapeNat p)) (rr : TotalRecursiveIn O (tapeNat r)) :
    TotalRecursiveIn O (runHistory first p r) := by
  let g : ℕ → ℕ → ℕ := fun n h => (readTurn first p r n h).toNat
  apply totalRecursiveIn_change (doubleRecord_recursive (g:=g) (coneGame_read_recursive first p r pp rr))
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [doubleRecord,runHistory,ih,g]

theorem coneGame_play_recursive (first : Bool) (p r : Tape) {O : Set (ℕ→.ℕ)}
    (pp : TotalRecursiveIn O (tapeNat p)) (rr : TotalRecursiveIn O (tapeNat r)) :
    TotalRecursiveIn O (tapeNat (coneGamePlay first p r)) := by
  have inp := totalRecursiveIn_pair (ActualTotalRecursiveIn.id (O:=O))
    (coneGame_history_recursive first p r pp rr)
  apply totalRecursiveIn_change (totalRecursiveIn_comp (coneGame_read_recursive first p r pp rr) inp)
  intro n
  simp only [Function.comp_apply,Nat.unpair_pair,tapeNat,coneGamePlay]

theorem play_degree_recovers_opponent (first : Bool) (p r : Tape) (pr : ActualTuringLe p r) :
    actualDegree (coneGamePlay first p r) = actualDegree r := by
  apply (actualDegree_eq_iff _ _).mpr
  refine ⟨coneGame_play_recursive first p r pr (ActualTuringLe.refl r),?_⟩
  let nslot (n : ℕ) := 2*n+(if first then 1 else 0)
  have slot : TotalRecursiveIn (tapeOracle (coneGamePlay first p r)) nslot :=
    ActualTotalRecursiveIn.sum (ActualTotalRecursiveIn.mulConst 2) (ActualTotalRecursiveIn.const _)
  have comp := totalRecursiveIn_comp (ActualTuringLe.refl (coneGamePlay first p r)) slot
  exact totalRecursiveIn_change comp (fun n => congrArg Bool.toNat (readTurn_other first p r n))

#print axioms doubleRecord_recursive
#print axioms play_degree_recovers_opponent

end
end InvariantsUniversality.Chapter8.DegreeObstructions



open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.DegreeObstructions
noncomputable section

def ContainsActualCone (A : Set (QuotientCarrier ActualDegrees)) : Prop :=
  ∃ x : Tape,∀ r,ActualTuringLe x r→actualDegree r∈A

def ActualConeGameDetermined (A : Set (QuotientCarrier ActualDegrees)) : Prop :=
  (∃ p : Tape,∀ r,actualDegree (coneGamePlay true p r)∈A) ∨
  (∃ p : Tape,∀ r,actualDegree (coneGamePlay false p r)∉A)

def ActualConeGames : Prop := ∀ A,ActualConeGameDetermined A

theorem cone_game_yields_cone {A : Set (QuotientCarrier ActualDegrees)}
    (d : ActualConeGameDetermined A) : ContainsActualCone A∨ContainsActualCone Aᶜ := by
  rcases d with ⟨p,h⟩|⟨p,h⟩
  · exact Or.inl ⟨p,fun r pr=>play_degree_recovers_opponent true p r pr ▸ h r⟩
  · exact Or.inr ⟨p,fun r pr=>play_degree_recovers_opponent false p r pr ▸ h r⟩

theorem ContainsActualCone.mono {A B : Set (QuotientCarrier ActualDegrees)}
    (h : ContainsActualCone A) (sub : A⊆B) : ContainsActualCone B := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,fun r l=>sub (hx r l)⟩

theorem ContainsActualCone.inter {A B : Set (QuotientCarrier ActualDegrees)}
    (h : ContainsActualCone A) (j : ContainsActualCone B) : ContainsActualCone (A∩B) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := j
  exact ⟨join (x,y),fun r l=>⟨hx r ((join_tape_left_reducible _ _).trans l),
    hy r ((join_tape_right_reducible _ _).trans l)⟩⟩

theorem no_empty_actualCone : ¬ContainsActualCone ∅ := by
  rintro ⟨r,h⟩
  exact h r (ActualTuringLe.refl r)

end
end InvariantsUniversality.Chapter8.DegreeObstructions



open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators Classical
namespace InvariantsUniversality.Chapter8.DiagonalEvaluation
noncomputable section

/-- A physical, two-sided modulo-zero chart, not a uniformizing operation. -/
structure MeasureTapeChart (μ : Measure Tape) where
  read : Tape → Tape × Tape
  write : Tape × Tape → Tape
  readMP : MeasurePreserving read fairHaar (fairHaar.prod μ)
  writeMP : MeasurePreserving write (fairHaar.prod μ) fairHaar
  readWrite : ∀ᵐ q ∂fairHaar.prod μ, read (write q) = q

theorem exists_measureTapeChart (μ : Measure Tape) [IsProbabilityMeasure μ] :
    Nonempty (MeasureTapeChart μ) := by
  let _ : NullSingletonClass fairHaar := fairHaar_atomless
  obtain ⟨F,G,hF,hG,_,hFG⟩ :=
    InvariantsUniversality.Transport.Transfer.exists_unconditional_uniform_iso fairHaar
  obtain ⟨U,Q,hU,hQ,hQU,_⟩ :=
    InvariantsUniversality.Transport.Transfer.exists_unconditional_uniform_iso (fairHaar.prod μ)
  refine ⟨⟨Q ∘ F,G ∘ U,hQ.comp hF,hG.comp hU,?_⟩⟩
  filter_upwards [hU.quasiMeasurePreserving.ae hFG,hQU] with q hq hq'
  change Q (F (G (U q))) = q
  change F (G (U q)) = U q at hq
  rw [hq,hq']

def measureTapeChart (μ : Measure Tape) [IsProbabilityMeasure μ] : MeasureTapeChart μ :=
  Classical.choice (exists_measureTapeChart μ)

def ChartSelectionRelation {μ : Measure Tape} (C : MeasureTapeChart μ)
    (R : Tape → Tape → Prop) : Tape → Tape → Prop :=
  fun x w => R (C.read x).2 w

theorem selection_for_prescribed_law {μ : Measure Tape} [IsProbabilityMeasure μ]
    (C : MeasureTapeChart μ) (ad : RawTapeDeterminacy) (R : Tape → Tape → Prop)
    (total : ∀ r,∃ w,R r w) (det : MeasureSelectionGames (ChartSelectionRelation C R)) :
    ∃ f : Tape → Tape, Measurable f ∧ ∀ᵐ r ∂μ,R r (f r) := by
  obtain ⟨g,mg,good⟩ := local_selection_measure ad _ (fun _ => total _) det
  have valid : ∀ᵐ q ∂fairHaar.prod μ, R q.2 (g (C.write q)) := by
    filter_upwards [C.writeMP.quasiMeasurePreserving.ae good,C.readWrite] with q h e
    change R (C.read (C.write q)).2 (g (C.write q)) at h
    rwa [e] at h
  have a := Measure.ae_ae_of_ae_prod valid
  obtain ⟨s,hs⟩ := a.exists
  exact ⟨fun r=>g (C.write (s,r)),
    mg.comp (C.writeMP.measurable.comp (measurable_const.prodMk measurable_id)),hs⟩

/-- At every point in a named piece each output bit is fixed by a finite
input prefix relative to that piece. -/
def HasPrefixReads (f : Tape → Tape) (D : Set Tape) : Prop :=
  ∀ x∈D,∀ n : ℕ,∃ k : ℕ,∀ y∈D,tapePrefix y k=tapePrefix x k → f y n=f x n

theorem hasPrefixReads_of_continuousOn (f : Tape → Tape) (D : Set Tape)
    (hf : ContinuousOn f D) : HasPrefixReads f D := by
  intro x hx n
  have hh : ContinuousWithinAt (fun y=>f y n) D x :=
    ((continuous_apply n : Continuous (fun w : Tape=>w n)).continuousAt).comp_continuousWithinAt (hf x hx)
  have e : {y : Tape | f y n=f x n} ∈ 𝓝[D] x := by
    exact hh ((isOpen_discrete ({f x n} : Set Bool)).mem_nhds rfl)
  obtain ⟨O,ho,hxo,sub⟩ := mem_nhdsWithin.mp e
  obtain ⟨k,_,hsub⟩ := InvariantsUniversality.JPCube.exists_prefix ho hxo 0
  have sub' : rawCylinder (tapePrefix x k) ⊆ O := by
    rw [rawCylinder_at']
    exact hsub
  exact ⟨k,fun y hy eq=>sub ⟨sub' (by change tapePrefix y (tapePrefix x k).length = tapePrefix x k; rwa [prefix_length]),hy⟩⟩

theorem category_prefix_read_piece (f : Tape → Tape) (hf : Measurable f) :
    ∃ D : Set Tape, D∈residual Tape ∧ HasPrefixReads f D := by
  have o (j : ℕ × Bool) : ∃ U : Set Tape, IsOpen U ∧
      {x : Tape | f x j.1 = j.2} =ᵇ U :=
    (measurableSet_eq_fun ((measurable_pi_apply j.1).comp hf) measurable_const).residualEq_isOpen
  choose U hU he using o
  let D : Set Tape := {x | ∀ j : ℕ × Bool, (f x j.1 = j.2) ↔ x∈U j}
  have hd : D∈residual Tape := by
    change ∀ᶠ x in residual Tape, ∀ j : ℕ×Bool, (f x j.1 = j.2) ↔ x∈U j
    exact (eventually_countable_forall).mpr (fun j=>(he j).mono fun _ h=>Iff.of_eq h)
  refine ⟨D,hd,?_⟩
  intro x hx n
  let j : ℕ×Bool := (n,f x n)
  have hxo : x∈U j := (hx j).mp rfl
  obtain ⟨k,_,hk⟩ := InvariantsUniversality.JPCube.exists_prefix (hU j) hxo 0
  have sub : rawCylinder (tapePrefix x k) ⊆ U j := by
    rw [rawCylinder_at']
    exact hk
  exact ⟨k,fun y hy q=>(hy j).mpr (sub (by change tapePrefix y (tapePrefix x k).length = tapePrefix x k; rwa [prefix_length]))⟩

section DerivedLusin
variable {Z W : Type*} [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    [TopologicalSpace W] [SecondCountableTopology W] [MeasurableSpace W] [OpensMeasurableSpace W]

/-- Pointwise Lusin restriction for a measurable map: there is a compact
set of arbitrarily small complementary measure, without a boundedness
assumption or altering the map on any null set. -/
theorem exists_compact_continuousOn_measure_compl_lt
    (μ : Measure Z) [IsFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ]
    (f : Z → W) (hf : Measurable f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K : Set Z, IsCompact K ∧ ContinuousOn f K ∧ μ Kᶜ < ε := by
  let A : Set (Set W) := insert univ (countableBasis W)
  let B := ↥A
  have : Countable B := ((countable_countableBasis W).insert _).to_subtype
  let b₀ : B := ⟨univ,mem_insert univ (countableBasis W)⟩
  obtain ⟨e,he,hes⟩ := ENNReal.exists_pos_sum_of_countable' hε (B × Bool)
  let E (j : B × Bool) : Set Z :=
    if j.2 then f ⁻¹' j.1.val else (f ⁻¹' j.1.val)ᶜ
  have hE (j : B × Bool) : MeasurableSet (E j) := by
    have ho : IsOpen j.1.val := by
      rcases mem_insert_iff.mp j.1.property with h | h
      · rw [h]
        exact isOpen_univ
      · exact (isBasis_countableBasis W).isOpen h
    have hm : MeasurableSet (f ⁻¹' j.1.val) := hf ho.measurableSet
    dsimp [E]
    split <;> first | exact hm | exact hm.compl
  have hL (j : B × Bool) :
      ∃ L : Set Z, L ⊆ E j ∧ IsCompact L ∧ μ (E j \ L) < e j :=
    (hE j).exists_isCompact_sdiff_lt (measure_ne_top μ _) (ne_of_gt (he j))
  choose L hsub hLc hmass using hL
  let U (j : B) := L (j,true) ∪ L (j,false)
  have hU (j : B) : IsCompact (U j) := (hLc (j,true)).union (hLc (j,false))
  let K : Set Z := ⋂ j, U j
  have hKc : IsCompact K :=
    (hU b₀).of_isClosed_subset (isClosed_iInter fun j => (hU j).isClosed) (iInter_subset U b₀)
  have hKmass : μ Kᶜ < ε := by
    have hcov : Kᶜ ⊆ ⋃ j : B × Bool, E j \ L j := by
      intro x hx
      have hn : ¬ ∀ j, x ∈ U j := fun H => hx (mem_iInter.mpr H)
      obtain ⟨j,hj⟩ := not_forall.mp hn
      by_cases h : x ∈ f ⁻¹' j.val
      · refine mem_iUnion.mpr ⟨(j,true),?_,fun ha => hj (Or.inl ha)⟩
        simpa [E] using h
      · refine mem_iUnion.mpr ⟨(j,false),?_,fun ha => hj (Or.inr ha)⟩
        simpa [E] using h
    exact ((measure_mono hcov).trans ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun j => (hmass j).le))).trans_lt hes
  refine ⟨K,hKc,(isBasis_countableBasis W).continuousOn_iff.mpr ?_,hKmass⟩
  intro C hC
  let j : B := ⟨C,mem_insert_of_mem _ hC⟩
  have ht : L (j,true) ⊆ f ⁻¹' C := by
    simpa [E,j] using hsub (j,true)
  have hh : L (j,false) ⊆ (f ⁻¹' C)ᶜ := by
    simpa [E,j] using hsub (j,false)
  refine ⟨(L (j,false))ᶜ,(hLc (j,false)).isClosed.isOpen_compl,?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨fun h => hh h hx.1,hx.2⟩
  · intro hx
    rcases mem_iInter.mp hx.2 j with hx' | hx'
    · exact ⟨ht hx',hx.2⟩
    · exact (hx.1 hx').elim


end DerivedLusin

theorem measure_prefix_read_pieces (μ : Measure Tape) [IsProbabilityMeasure μ]
    (f : Tape → Tape) (hf : Measurable f) :
    ∃ D : ℕ → Set Tape, (∀ j, IsCompact (D j) ∧ HasPrefixReads f (D j)) ∧
      ∀ᵐ x ∂μ,∃ j,x∈D j := by
  classical
  have small (j : ℕ) : ∃ K : Set Tape, IsCompact K ∧ ContinuousOn f K ∧
      μ Kᶜ < ((j+1 : ℕ) : ℝ≥0∞)⁻¹ :=
    exists_compact_continuousOn_measure_compl_lt μ f hf (ENNReal.inv_ne_zero.mpr (by simp))
  choose D C cont mass using small
  refine ⟨D,fun j=>⟨C j,hasPrefixReads_of_continuousOn f (D j) (cont j)⟩,?_⟩
  apply ae_iff.mpr
  by_contra e
  obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt e
  have sub : {x : Tape | ¬ ∃ j,x∈D j} ⊆ (D n)ᶜ := fun _ hx hn' => hx ⟨n,hn'⟩
  have hb := (measure_mono sub).trans_lt (mass n)
  exact (not_lt_of_ge (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)))
    (hn.trans hb)

#print axioms measure_prefix_read_pieces

#print axioms selection_for_prescribed_law
#print axioms category_prefix_read_piece
end
end InvariantsUniversality.Chapter8.DiagonalEvaluation



open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.DegreeObstructions
open scoped ENNReal Topology Classical
namespace InvariantsUniversality.Chapter8.DiagonalEvaluation
noncomputable section
open InvariantsUniversality.InvariantChoice.FiniteSlices (ActualTotalRecursiveIn)

def prefixReadState (r : Tape) : ℕ → ℕ
  | 0 => 1
  | n+1 => 2*prefixReadState r n+tapeNat r n

theorem prefixReadState_exact (r : Tape) (n : ℕ) :
    prefixReadState r n=bitHistoryIndex (tapePrefix r n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixReadState,prefix_succ,List.reverse_append]
    change 2*prefixReadState r n + (r n).toNat =
      2*bitHistoryIndex (tapePrefix r n).reverse + (r n).toNat
    rw [ih]

theorem prefixReadState_recursive (r : Tape) {O : Set (ℕ→.ℕ)}
    (hr : TotalRecursiveIn O (tapeNat r)) :
    TotalRecursiveIn O (prefixReadState r) := by
  let g : ℕ → ℕ → ℕ := fun n _ => tapeNat r n
  have hg : TotalRecursiveIn O (fun z => g z.unpair.1 z.unpair.2) :=
    totalRecursiveIn_comp hr ActualTotalRecursiveIn.left
  apply totalRecursiveIn_change (doubleRecord_recursive (g:=g) hg)
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [doubleRecord,prefixReadState,ih,g]

/-- The data are a single actual binary tape. A set bit certifies one
relative prefix read, with its piece, output bit, prefix length and state. -/
def prefixDecoderTape (f : Tape → Tape) (D : ℕ → Set Tape) : Tape := fun i=>
  decide (∀ x∈D i.unpair.1.unpair.1,
    prefixReadState x i.unpair.2.unpair.1.unpair.1=i.unpair.2.unpair.1.unpair.2 →
    tapeNat (f x) i.unpair.1.unpair.2=i.unpair.2.unpair.2)

def prefixDecoderKey (j n k h b : ℕ) : ℕ :=
  Nat.pair (Nat.pair j n) (Nat.pair (Nat.pair k h) b)

theorem prefixDecoderTape_key (f : Tape → Tape) (D : ℕ → Set Tape) (j n k h b : ℕ) :
    prefixDecoderTape f D (prefixDecoderKey j n k h b)=true ↔
      ∀ x∈D j,prefixReadState x k=h→tapeNat (f x) n=b := by
  simp [prefixDecoderTape,prefixDecoderKey,Nat.unpair_pair]

def prefixDecoderInput (c r : Tape) (j : ℕ) (i : ℕ) : ℕ :=
  1-tapeNat c (prefixDecoderKey j i.unpair.1 (i.unpair.2/2)
    (prefixReadState r (i.unpair.2/2)) (i.unpair.2%2))

theorem prefixDecoderInput_recursive (c r : Tape) (j : ℕ) {O : Set (ℕ→.ℕ)}
    (hc : TotalRecursiveIn O (tapeNat c)) (hr : TotalRecursiveIn O (tapeNat r)) :
    TotalRecursiveIn O (prefixDecoderInput c r j) := by
  have k : TotalRecursiveIn O (fun n : ℕ => n.unpair.2/2) :=
    totalRecursiveIn_comp (ActualTotalRecursiveIn.divideConst (base:=2) (by decide)) ActualTotalRecursiveIn.right
  have b : TotalRecursiveIn O (fun n : ℕ => n.unpair.2%2) :=
    totalRecursiveIn_comp (ActualTotalRecursiveIn.modConst (base:=2) (by decide)) ActualTotalRecursiveIn.right
  have h := totalRecursiveIn_comp (prefixReadState_recursive r hr) k
  have a := totalRecursiveIn_pair (ActualTotalRecursiveIn.const (O:=O) j) ActualTotalRecursiveIn.left
  have d := totalRecursiveIn_pair (totalRecursiveIn_pair k h) b
  have bit := totalRecursiveIn_comp hc (totalRecursiveIn_pair a d)
  exact ActualTotalRecursiveIn.diff (ActualTotalRecursiveIn.const 1) bit

theorem prefixDecoder_success_iff (f : Tape → Tape) (D : ℕ → Set Tape)
    (r : Tape) (j n m : ℕ) :
    prefixDecoderInput (prefixDecoderTape f D) r j (Nat.pair n m)=0 ↔
      ∀ x∈D j,prefixReadState x (m/2)=prefixReadState r (m/2)→tapeNat (f x) n=m%2 := by
  unfold prefixDecoderInput
  simp only [Nat.unpair_pair]
  rw [←prefixDecoderTape_key]
  cases h : prefixDecoderTape f D (prefixDecoderKey j n (m/2) (prefixReadState r (m/2)) (m%2)) <;>
    simp [tapeNat,h]

/-- One real works on every named piece, with only its natural-number
index hardwired into the individual Turing computation. -/
theorem prefix_read_single_oracle (f : Tape → Tape) (D : ℕ → Set Tape)
    (hd : ∀ j,HasPrefixReads f (D j)) :
    ∃ c : Tape,∀ r,(∃ j,r∈D j) → ActualTuringLe (f r) (join (c,r)) := by
  refine ⟨prefixDecoderTape f D,fun r hr=>?_⟩
  obtain ⟨j,hjr⟩ := hr
  let c := prefixDecoderTape f D
  let O := tapeOracle (join (c,r))
  let F := prefixDecoderInput c r j
  have hF : TotalRecursiveIn O F :=
    prefixDecoderInput_recursive _ _ _ (join_tape_left_reducible c r) (join_tape_right_reducible c r)
  have h := Nat.RecursiveIn.rfind hF
  let msearch (n : ℕ) := Nat.rfind fun m=>(Part.some (F (Nat.pair n m))).map (fun z=>z=0)
  have avail (n : ℕ) : ∃ m,F (Nat.pair n m)=0 := by
    obtain ⟨k,hk⟩ := hd j r hjr n
    let d := tapeNat (f r) n
    have db : d<2 := by dsimp [d,tapeNat]; cases f r n <;> decide
    let m := 2*k+d
    have mk : m/2=k := by dsimp [m]; omega
    have md : m%2=d := by dsimp [m]; omega
    refine ⟨m,(prefixDecoder_success_iff f D r j n m).mpr ?_⟩
    rw [mk,md]
    intro x hx e
    rw [prefixReadState_exact,prefixReadState_exact] at e
    have ee := congrArg List.reverse (bitHistoryIndex_injective e)
    simp only [List.reverse_reverse] at ee
    exact congrArg Bool.toNat (hk x hx ee)
  have hit (n : ℕ) : ∃ m,m∈msearch n := by
    obtain ⟨m,hm⟩ := avail n
    apply Part.dom_iff_mem.mp
    apply Nat.rfind_dom.mpr
    refine ⟨m,?_,fun {_} _=>?_⟩
    · rw [Part.map_some,Part.mem_some_iff,hm]
      decide
    · rw [Part.map_some]
      exact ⟨⟩
  have hout : Nat.RecursiveIn O (fun n=>(msearch n).bind fun m=>Part.some (m%2)) :=
    Nat.RecursiveIn.comp (ActualTotalRecursiveIn.modConst (O:=O) (base:=2) (by decide)) h
  apply partRecursiveIn_change hout
  intro n
  obtain ⟨m,hm⟩ := hit n
  have h₀ := Nat.rfind_spec hm
  rw [Part.map_some,Part.mem_some_iff] at h₀
  have test : F (Nat.pair n m)=0 := by simpa only [Bool.decide_coe,decide_eq_true_eq] using h₀.symm
  have exactBit := (prefixDecoder_success_iff f D r j n m).mp test r hjr rfl
  rw [Part.eq_some_iff.mpr hm,Part.bind_some,←exactBit]

#print axioms prefix_read_single_oracle
end
end InvariantsUniversality.Chapter8.DiagonalEvaluation



open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology
namespace InvariantsUniversality.Chapter8.DiagonalEvaluation
noncomputable section

open InvariantsUniversality.InvariantChoice.FiniteSlices (ActualTotalRecursiveIn)

abbrev DegreeRelation := Tape → QuotientCarrier ActualDegrees → Prop

def winnerStrategy (w : Tape) : Tape := fun n=>w (n+1)

def winnerRecord (A : DegreeRelation) (r w : Tape) : Prop :=
  ∀ t : Tape,A r (actualDegree (coneGamePlay (w 0) (winnerStrategy w) t)) ↔ w 0=true

def encodeWinner (side : Bool) (p : Tape) : Tape
  | 0 => side
  | n+1 => p n

theorem winner_record_total (A : DegreeRelation)
    (det : ∀ r,ActualConeGameDetermined {d | A r d}) : ∀ r,∃ w,winnerRecord A r w := by
  intro r
  rcases det r with ⟨p,hp⟩|⟨p,hp⟩
  · refine ⟨encodeWinner true p,fun t=>?_⟩
    change A r (actualDegree (coneGamePlay true p t)) ↔ true=true
    exact ⟨fun _=>rfl,fun _=>hp t⟩
  · refine ⟨encodeWinner false p,fun t=>?_⟩
    change A r (actualDegree (coneGamePlay false p t)) ↔ false=true
    exact ⟨fun h=>(hp t h).elim,fun e=>by cases e⟩

theorem winnerStrategy_reducible (w : Tape) : ActualTuringLe (winnerStrategy w) w :=
  totalRecursiveIn_comp (ActualTuringLe.refl w) ActualTotalRecursiveIn.succ

theorem winner_record_tail {A : DegreeRelation} {r w x : Tape}
    (hw : winnerRecord A r w) (h : ActualTuringLe (winnerStrategy w) x) :
    A r (actualDegree x) ↔ w 0=true := by
  have e := play_degree_recovers_opponent (w 0) (winnerStrategy w) x h
  exact e ▸ hw x

theorem winner_record_side {A : DegreeRelation} {r w : Tape} (hw : winnerRecord A r w) :
    ContainsActualCone {d | A r d} ↔ w 0=true := by
  constructor
  · rintro ⟨y,hy⟩
    exact (winner_record_tail hw (join_tape_right_reducible y (winnerStrategy w))).mp
      (hy _ (join_tape_left_reducible y (winnerStrategy w)))
  · intro h
    exact ⟨winnerStrategy w,fun _ hx=>(winner_record_tail hw hx).mpr h⟩

def degreeAboveTape (d : QuotientCarrier ActualDegrees) (c : Tape) : Prop :=
  ∃ x,actualDegree x=d ∧ ActualTuringLe c x

theorem degreeAboveTape_mk (x c : Tape) :
    degreeAboveTape (actualDegree x) c ↔ ActualTuringLe c x := by
  constructor
  · rintro ⟨y,e,h⟩
    exact h.trans ((actualDegree_eq_iff y x).mp e).1
  · intro h
    exact ⟨x,rfl,h⟩

/-- The quantifier is over actual quotient degrees, not just the
opponents used in the evaluation game. -/
def DiagonalGood (A : DegreeRelation) (c r : Tape) : Prop :=
  ∀ d,degreeAboveTape d (join (c,r)) → (A r d ↔ ContainsActualCone {e | A r e})

theorem diagonalGood_tape_iff (A : DegreeRelation) (c r : Tape) :
    DiagonalGood A c r ↔
      ∀ x,ActualTuringLe (join (c,r)) x →
        (A r (actualDegree x) ↔ ContainsActualCone {e | A r e}) := by
  constructor
  · intro h x hx
    exact h _ ((degreeAboveTape_mk x _).mpr hx)
  · rintro h d ⟨x,rfl,hx⟩
    exact h x hx

theorem diagonalGood_of_computable_record {A : DegreeRelation} {c r w : Tape}
    (hw : winnerRecord A r w) (h : ActualTuringLe w (join (c,r))) :
    DiagonalGood A c r := by
  apply (diagonalGood_tape_iff A c r).mpr
  intro x hx
  exact (winner_record_tail hw ((winnerStrategy_reducible w).trans (h.trans hx))).trans
    (winner_record_side hw).symm

theorem diagonal_evaluation_prescribed_law (A : DegreeRelation)
    (det : ∀ r,ActualConeGameDetermined {d | A r d}) (ad : RawTapeDeterminacy)
    (μ : Measure Tape) [IsProbabilityMeasure μ]
    (select : MeasureSelectionGames (ChartSelectionRelation (measureTapeChart μ) (winnerRecord A))) :
    ∃ c : Tape,∃ E : Set Tape, μ Eᶜ=0 ∧ ∀ r∈E,DiagonalGood A c r := by
  obtain ⟨f,mf,valid⟩ := selection_for_prescribed_law (measureTapeChart μ) ad
    (winnerRecord A) (winner_record_total A det) select
  obtain ⟨D,hd,full⟩ := measure_prefix_read_pieces μ f mf
  obtain ⟨c,code⟩ := prefix_read_single_oracle f D (fun j=>(hd j).2)
  refine ⟨c,{r | DiagonalGood A c r},ae_iff.mp ?_,fun _ h=>h⟩
  filter_upwards [valid,full] with r h g
  exact diagonalGood_of_computable_record h (code r g)

theorem diagonal_evaluation_category (A : DegreeRelation)
    (det : ∀ r,ActualConeGameDetermined {d | A r d})
    (select : CategorySelectionGameDetermined (winnerRecord A)) :
    ∃ c : Tape,∃ E : Set Tape, E∈residual Tape ∧ ∀ r∈E,DiagonalGood A c r := by
  obtain ⟨f,mf,valid⟩ := local_selection_category (winnerRecord A)
    (winner_record_total A det) select
  obtain ⟨D,full,hd⟩ := category_prefix_read_piece f mf
  obtain ⟨c,code⟩ := prefix_read_single_oracle f (fun _=>D) (fun _=>hd)
  refine ⟨c,{r | DiagonalGood A c r},?_,fun _ h=>h⟩
  change ∀ᶠ r in residual Tape, DiagonalGood A c r
  filter_upwards [valid,full] with r h g
  exact diagonalGood_of_computable_record h (code r ⟨0,g⟩)

/-- The printed determinacy assumptions are precisely the concrete
section cone games and the two selection games used in this proof. -/
theorem printed_diagonal_evaluation_8_2_2 (A : DegreeRelation)
    (cone : ∀ r,ActualConeGameDetermined {d | A r d}) (ad : RawTapeDeterminacy)
    (measure : ∀ (μ : Measure Tape) [IsProbabilityMeasure μ],
      MeasureSelectionGames (ChartSelectionRelation (measureTapeChart μ) (winnerRecord A)))
    (category : CategorySelectionGameDetermined (winnerRecord A)) :
    (∀ (μ : Measure Tape) [IsProbabilityMeasure μ],
      ∃ c : Tape,∃ E : Set Tape, μ Eᶜ=0 ∧ ∀ r∈E,DiagonalGood A c r) ∧
    (∃ c : Tape,∃ E : Set Tape, E∈residual Tape ∧ ∀ r∈E,DiagonalGood A c r) :=
  ⟨fun μ _=>diagonal_evaluation_prescribed_law A cone ad μ (measure μ),
    diagonal_evaluation_category A cone category⟩

#print axioms diagonalGood_tape_iff
#print axioms diagonal_evaluation_prescribed_law
#print axioms diagonal_evaluation_category
#print axioms printed_diagonal_evaluation_8_2_2
end
end InvariantsUniversality.Chapter8.DiagonalEvaluation

namespace InvariantsUniversality.Chapter8.DegreeObstructions

open InvariantsUniversality.Chapter8.OrdinaryAD

theorem actualConeGames_of_fullHistoryAD (ad : FullHistoryNaturalAD) : ActualConeGames :=
  fun A => binaryOracleGameDetermined_of_naturalAD (naturalAD_of_fullHistory ad)
    (fun r => actualDegree r ∈ A)

end InvariantsUniversality.Chapter8.DegreeObstructions

namespace InvariantsUniversality.InvariantChoice.ConeDichotomy

open Set Function Filter MeasureTheory
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.EventualIdealMembership (actual_turing_join)
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices

abbrev Degree := QuotientCarrier ActualDegrees
abbrev DegreeMap := Degree → Degree

private theorem actual_join_degree_congr {a b c d : Tape}
    (e₁ : actualDegree a = actualDegree b) (e₂ : actualDegree c = actualDegree d) :
    actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (a,c)) = actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (b,d)) := by
  obtain ⟨ab,ba⟩ := (actualDegree_eq_iff _ _).mp e₁
  obtain ⟨cd,dc⟩ := (actualDegree_eq_iff _ _).mp e₂
  exact (actualDegree_eq_iff _ _).mpr
    ⟨actual_turing_join (ab.trans (join_tape_left_reducible b d))
        (cd.trans (join_tape_right_reducible b d)),
      actual_turing_join (ba.trans (join_tape_left_reducible a c))
        (dc.trans (join_tape_right_reducible a c))⟩

private theorem actual_join_degree_assoc (a b c : Tape) :
    actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (InvariantsUniversality.Chapter8.MissingMass.join (a,b),c)) = actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (a,InvariantsUniversality.Chapter8.MissingMass.join (b,c))) :=
  (actualDegree_eq_iff _ _).mpr (physicalInterleaveTape_firstHalf_sameTuring a b c)

private theorem actual_join_fair_law : MeasurePreserving InvariantsUniversality.Chapter8.MissingMass.join (fairHaar.prod fairHaar) fairHaar := by
  refine ⟨join_continuous.measurable,?_⟩
  change fairPair.map InvariantsUniversality.Chapter8.MissingMass.join = fairHaar
  rw [← split_fair_independent, Measure.map_map join_continuous.measurable split_continuous.measurable,
    show InvariantsUniversality.Chapter8.MissingMass.join ∘ split = id from funext join_split, Measure.map_id]

def DominationBases (F : DegreeMap) : Set Degree :=
  {d | ∀ x y : Tape, actualDegree x = d → actualDegree y = F d → ActualTuringLe x y}

def StabilityBases (F : DegreeMap) : Set Degree :=
  {d | ∀ x : Tape, actualDegree x = d →
    ∀ᵐ r ∂fairHaar, F (actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (x,r))) = F d}

private theorem mem_DominationBases {F : DegreeMap} {a : Tape} :
    actualDegree a ∈ DominationBases F ↔
      ∀ y : Tape, actualDegree y = F (actualDegree a) → ActualTuringLe a y := by
  constructor
  · intro h y hy
    exact h a y rfl hy
  · intro h x y hx hy
    exact ((actualDegree_eq_iff _ _).mp hx).1.trans (h y hy)

private theorem mem_StabilityBases {F : DegreeMap} {a : Tape} :
    actualDegree a ∈ StabilityBases F ↔
      ∀ᵐ r ∂fairHaar, F (actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (a,r))) = F (actualDegree a) := by
  constructor
  · exact fun h => h a rfl
  · intro h x hx
    filter_upwards [h] with r ok
    exact (congrArg F (actual_join_degree_congr hx rfl)).trans ok

theorem stable_random_extension_of_constant (F : DegreeMap) (a : Tape) {d : Degree}
    (constant : ∀ᵐ r ∂fairHaar, F (actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (a,r))) = d) :
    ∀ᵐ r ∂fairHaar, actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (a,r)) ∈ StabilityBases F := by
  have joint : ∀ᵐ z ∂fairHaar.prod fairHaar, F (actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (a,InvariantsUniversality.Chapter8.MissingMass.join z))) = d :=
    actual_join_fair_law.quasiMeasurePreserving.ae constant
  have sections := Measure.ae_ae_of_ae_prod joint
  filter_upwards [sections,constant] with r hr hbase
  apply mem_StabilityBases.mpr
  filter_upwards [hr] with s hs
  exact (congrArg F (actual_join_degree_assoc a r s)).trans (hs.trans hbase.symm)

/-- The precise existing §8.3.1 singleton conclusion. -/
def ActualSingletonSliceAt (a : Tape) (F : DegreeMap) : Prop :=
  let constant := ∃ d,∀ᵐ w ∂fairHaar,F (actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (a,w)))=d
  let above := ∀ᵐ w ∂fairHaar,∀ y,actualDegree y=F (actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (a,w)))→
    ActualTuringLe (InvariantsUniversality.Chapter8.MissingMass.join (a,w)) y
  (constant ∨ above) ∧ ¬(constant ∧ above)

theorem stability_dichotomy_of_singleton_slices (verified : ∀ a F, ActualSingletonSliceAt a F)
    (games : ActualConeGames) (F : DegreeMap) :
    (ContainsActualCone (DominationBases F) ∨ ContainsActualCone (StabilityBases F)) ∧
      ¬ (ContainsActualCone (DominationBases F) ∧ ContainsActualCone (StabilityBases F)) := by
  constructor
  · rcases cone_game_yields_cone (games (DominationBases F)) with dom | fail
    · exact Or.inl dom
    · obtain ⟨b,hb⟩ := fail
      have all (a : Tape) (ha : ActualTuringLe b a) :
          ∀ᵐ r ∂fairHaar, actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (a,r)) ∈ StabilityBases F := by
        obtain ⟨casesOut,_⟩ := verified a F
        rcases casesOut with ⟨d,constant⟩ | above
        · exact stable_random_extension_of_constant F a (d:=d) constant
        · obtain ⟨r,he⟩ := above.exists
          have hdom : actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (a,r)) ∈
              DominationBases F := (mem_DominationBases (F:=F)
                (a:=InvariantsUniversality.Chapter8.MissingMass.join (a,r))).mpr he
          have hbad := hb (InvariantsUniversality.Chapter8.MissingMass.join (a,r))
            (ha.trans (join_tape_left_reducible a r))
          exact (hbad hdom).elim
      rcases cone_game_yields_cone (games (StabilityBases F)) with stab | bad
      · exact Or.inr stab
      · obtain ⟨c,hc⟩ := bad
        let a := InvariantsUniversality.Chapter8.MissingMass.join (b,c)
        obtain ⟨r,stable⟩ := (all a (join_tape_left_reducible b c)).exists
        exact (hc _ ((join_tape_right_reducible b c).trans (join_tape_left_reducible a r))
          stable).elim
  · rintro ⟨⟨b,hb⟩,⟨c,hc⟩⟩
    let a := InvariantsUniversality.Chapter8.MissingMass.join (b,c)
    have constant : ∀ᵐ r ∂fairHaar, F (actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (a,r))) =
        F (actualDegree a) := (mem_StabilityBases (F:=F) (a:=a)).mp
      (hc a (join_tape_right_reducible b c))
    have above : ∀ᵐ r ∂fairHaar, ∀ y : Tape, actualDegree y =
        F (actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (a,r))) → ActualTuringLe (InvariantsUniversality.Chapter8.MissingMass.join (a,r)) y :=
      Eventually.of_forall fun r =>
        mem_DominationBases.mp (hb _ ((join_tape_left_reducible b c).trans
          (join_tape_left_reducible a r)))
    exact (verified a F).2
      ⟨⟨F (actualDegree a),constant⟩,above⟩

theorem actual_cone_dichotomy_stability_core (ad : FullHistoryNaturalAD)
    (games : ActualConeGames) (F : DegreeMap) :
    (ContainsActualCone (DominationBases F) ∨ ContainsActualCone (StabilityBases F)) ∧
      ¬ (ContainsActualCone (DominationBases F) ∧ ContainsActualCone (StabilityBases F)) :=
  stability_dichotomy_of_singleton_slices
    (fun a F => printed_finite_slices_8_3_1_singleton_of_fullHistoryAD a F ad) games F

theorem dominating_preimage_cone_iff (games : ActualConeGames)
    (F : DegreeMap) (dom : ContainsActualCone (DominationBases F))
    (A : Set Degree) : ContainsActualCone (F ⁻¹' A) ↔ ContainsActualCone A := by
  have forward (B : Set Degree) (h : ContainsActualCone B) :
      ContainsActualCone (F ⁻¹' B) := by
    obtain ⟨u,hu⟩ := h
    obtain ⟨b,hb⟩ := dom
    refine ⟨InvariantsUniversality.Chapter8.MissingMass.join (b,u),fun r hr => ?_⟩
    obtain ⟨y,hy⟩ := actualDegree_surjective (F (actualDegree r))
    have le : ActualTuringLe r y := mem_DominationBases.mp
      (hb r ((join_tape_left_reducible b u).trans hr)) y hy
    change F (actualDegree r) ∈ B
    rw [← hy]
    exact hu y (((join_tape_right_reducible b u).trans hr).trans le)
  refine ⟨?_,forward A⟩
  intro h
  rcases cone_game_yields_cone (games A) with ok | neg
  · exact ok
  · obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := forward _ neg
    have ha' := ha (InvariantsUniversality.Chapter8.MissingMass.join (a,b)) (join_tape_left_reducible a b)
    have hb' := hb (InvariantsUniversality.Chapter8.MissingMass.join (a,b)) (join_tape_right_reducible a b)
    exact (hb' ha').elim

end InvariantsUniversality.InvariantChoice.ConeDichotomy

namespace InvariantsUniversality.InvariantChoice.ConeDichotomy

open Set Function Filter MeasureTheory
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.EventualIdealMembership (actual_turing_join)
open InvariantsUniversality.Chapter8.DiagonalEvaluation
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.UltrafilterRepresentation
open InvariantsUniversality.JPCube (fairHaar)

private def martinFilter : Filter Degree where
  sets := {S | ContainsActualCone S}
  univ_sets := ⟨fun _ => false,fun _ _ => Set.mem_univ _⟩
  sets_of_superset := fun h sub => h.mono sub
  inter_sets := by
    rintro A B ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨InvariantsUniversality.Chapter8.MissingMass.join (a,b),fun x hx => ⟨?_,?_⟩⟩
    · exact ha _ ((join_tape_left_reducible a b).trans hx)
    · exact hb _ ((join_tape_right_reducible a b).trans hx)

def martin (games : ActualConeGames) : Ultrafilter Degree :=
  Ultrafilter.ofComplNotMemIff martinFilter (fun A => by
    change (¬ ContainsActualCone Aᶜ) ↔ ContainsActualCone A
    refine ⟨fun hn => (cone_game_yields_cone (games A)).resolve_right hn, ?_⟩
    rintro ⟨a,ha⟩ ⟨b,hb⟩
    exact hb (InvariantsUniversality.Chapter8.MissingMass.join (a,b)) (join_tape_right_reducible a b)
      (ha (InvariantsUniversality.Chapter8.MissingMass.join (a,b)) (join_tape_left_reducible a b)))

theorem martin_mem (games : ActualConeGames) (A : Set Degree) :
    A ∈ martin games ↔ ContainsActualCone A := Iff.rfl

theorem dominating_map_martin (games : ActualConeGames) (F : DegreeMap)
    (dom : ContainsActualCone (DominationBases F)) :
    (martin games).map F = martin games := by
  apply Ultrafilter.coe_injective
  apply Filter.ext
  intro A
  exact dominating_preimage_cone_iff games F dom A

theorem fairCoinCommutation_map {Y Z : Type*} {u : Ultrafilter (QuotientCarrier Y)}
    (good : FairCoinCommutation u) (G : QuotientCarrier Y → QuotientCarrier Z) :
    FairCoinCommutation (u.map G) := by
  intro H
  let K : Set (Tape×QuotientCarrier Y) := {v | (v.1, G v.2) ∈ H}
  exact Ultrafilter.mem_map.mpr (good K)

/-- The precise previously checked diagonal output at fairHaar. -/
def ActualFairDiagonalScope : Prop :=
  ∀ A : DegreeRelation, ∃ c : Tape, ∃ E : Set Tape, fairHaar Eᶜ=0 ∧ ∀ r∈E, DiagonalGood A c r

theorem stable_image_fairCoinCommutation_of_diagonal (diagonal : ActualFairDiagonalScope) (games : ActualConeGames)
    (F : DegreeMap) (stab : ContainsActualCone (StabilityBases F)) :
    FairCoinCommutation ((martin games).map F) := by
  intro H
  let A : DegreeRelation := fun r d => (r,F d) ∈ H
  obtain ⟨c,E,hE,good⟩ := diagonal A
  obtain ⟨b,hb⟩ := stab
  apply Ultrafilter.mem_map.mpr
  apply (martin_mem games _).mpr
  refine ⟨InvariantsUniversality.Chapter8.MissingMass.join (b,c),fun x hx => ?_⟩
  have bx := (join_tape_left_reducible b c).trans hx
  have cx := (join_tape_right_reducible b c).trans hx
  have xs := mem_StabilityBases.mp (hb x bx)
  have e : ∀ᵐ r ∂fairHaar, r ∈ E := ae_iff.mpr hE
  let S : Set Tape := {r | vertical H r ∈ (martin games).map F}
  have close : horizontal H (F (actualDegree x)) =ᵐ[ fairHaar ] S := by
    filter_upwards [e,xs] with r er xr
    have ar := (diagonalGood_tape_iff A c r).mp (good r er)
      (InvariantsUniversality.Chapter8.MissingMass.join (x,r))
      (actual_turing_join (cx.trans (join_tape_left_reducible x r))
        (join_tape_right_reducible x r))
    have ar' : (r,F (actualDegree x)) ∈ H ↔ ContainsActualCone {d | (r,F d) ∈ H} := by
      simpa only [A,xr] using ar
    have row : r ∈ S ↔ ContainsActualCone {d | (r,F d) ∈ H} := by
      change vertical H r ∈ (martin games).map F ↔ _
      exact Ultrafilter.mem_map.trans (martin_mem games _)
    exact propext (ar'.trans row.symm)
  exact ae_eq_set.mp close

theorem stable_image_fairCoinCommutation (ad : NaturalAD) (games : ActualConeGames)
    (F : DegreeMap) (stab : ContainsActualCone (StabilityBases F)) :
    FairCoinCommutation ((martin games).map F) :=
  stable_image_fairCoinCommutation_of_diagonal (fun A =>
    diagonal_evaluation_prescribed_law A (fun r => games {d | A r d})
      (rawTapeDeterminacy_of_naturalAD ad) fairHaar (measureSelectionGames_of_naturalAD ad _))
    games F stab

theorem martin_not_fairCoinCommutation (games : ActualConeGames) :
    ¬ FairCoinCommutation (martin games) := by
  intro good
  let H : Set (Tape×Degree) := {v | degreeAboveTape v.2 v.1}
  have rows : ∀ r : Tape, vertical H r ∈ martin games := fun r =>
    (martin_mem games _).mpr ⟨r,fun x hx => (degreeAboveTape_mk x r).mpr hx⟩
  have all : {r | vertical H r ∈ martin games} = Set.univ := by
    ext r
    exact ⟨fun _ => trivial,fun _ => rows r⟩
  obtain ⟨d,hd⟩ := Filter.nonempty_of_mem (good H)
  obtain ⟨x,hx⟩ := actualDegree_surjective d
  let _ : NullSingletonClass fairHaar := fairHaar_atomless
  have hn : fairHaar (horizontal H d) = 0 := by
    have sub : horizontal H d ⊆ {r | ActualTuringLe r x} :=
      fun r hr => (degreeAboveTape_mk x r).mp (hx.symm ▸ hr)
    exact measure_mono_null sub ((lowerTapes_countable x).measure_zero _)
  have hzero := hd.2
  rw [all, measure_sdiff_null hn, measure_univ] at hzero
  exact one_ne_zero hzero

def StrictRudinKeisler (u v : Ultrafilter Degree) : Prop :=
  (∃ f : DegreeMap, v.map f = u) ∧ ¬ ∃ g : DegreeMap, u.map g = v

theorem stable_image_strictRudinKeisler (ad : NaturalAD) (games : ActualConeGames)
    (F : DegreeMap) (stab : ContainsActualCone (StabilityBases F)) :
    StrictRudinKeisler ((martin games).map F) (martin games) := by
  refine ⟨⟨F,rfl⟩,?_⟩
  rintro ⟨G,hG⟩
  have bad := fairCoinCommutation_map (stable_image_fairCoinCommutation ad games F stab) G
  exact martin_not_fairCoinCommutation games (hG ▸ bad)

theorem stable_image_has_borel_law (ad : FullHistoryNaturalAD) (games : ActualConeGames)
    (F : DegreeMap) (stab : ContainsActualCone (StabilityBases F)) :
    ∃ ρ : Measure Tape, IsProbabilityMeasure ρ ∧
      ∀ A : Set Degree, A ∈ (martin games).map F ↔ ρ (actualDegree ⁻¹' A) = 1 := by
  let W := (martin games).map F
  let mm := missingMassLocalGames_of_fullHistoryAD ad actualDegree
  let κ := ultrafilterProbability mm.tape W
  have c : FairCoinCommutation W :=
    stable_image_fairCoinCommutation (naturalAD_of_fullHistory ad) games F stab
  have rep : RawRepresented actualDegree κ :=
    ((printed_zero_one_missing_mass_8_4_5 actualDegree actualDegree_surjective
      actualDegree_fibres_countable W mm).1).mpr c
  obtain ⟨ρ,hfin,hρ⟩ := rep
  let _ : IsFiniteMeasure ρ := hfin
  have read (A : Set Degree) : ρ (actualDegree ⁻¹' A) = κ A :=
    (rawPush_apply _ (rawTrace_of_tape_game mm.tape actualDegree) ρ A).symm.trans
      (congrArg (fun m : Measure Degree => m A) hρ)
  have total : ρ Set.univ = 1 := by
    simpa only [preimage_univ, measure_univ] using read Set.univ
  refine ⟨ρ,⟨total⟩,fun A => ?_⟩
  rw [read A]
  change (A ∈ W) ↔ ultrafilterProbability mm.tape W A = 1
  rw [ultrafilterProbability_apply, ultrafilterIndicator]
  by_cases h : A ∈ W <;> simp [h]

/-- The original cone dichotomy, with the actual two exclusive alternatives
and actual probability law on representatives, under ordinary AD. -/
theorem printed_cone_dichotomy_8_1_1 (ad : FullHistoryNaturalAD) (F : DegreeMap) :
    let games := actualConeGames_of_fullHistoryAD ad
    let M := martin games
    (ContainsActualCone (DominationBases F) ∨ ContainsActualCone (StabilityBases F)) ∧
    ¬(ContainsActualCone (DominationBases F) ∧ ContainsActualCone (StabilityBases F)) ∧
    (ContainsActualCone (DominationBases F) → M.map F = M) ∧
    (ContainsActualCone (StabilityBases F) → StrictRudinKeisler (M.map F) M ∧
      ∃ ρ : Measure Tape, IsProbabilityMeasure ρ ∧
        ∀ A : Set Degree, A ∈ M.map F ↔ ρ (actualDegree ⁻¹' A) = 1) := by
  let g := actualConeGames_of_fullHistoryAD ad
  obtain ⟨one,exclusive⟩ := actual_cone_dichotomy_stability_core ad g F
  exact ⟨one,exclusive,dominating_map_martin g F,fun h =>
    ⟨stable_image_strictRudinKeisler (naturalAD_of_fullHistory ad) g F h,
      stable_image_has_borel_law ad g F h⟩⟩

end InvariantsUniversality.InvariantChoice.ConeDichotomy

#print axioms InvariantsUniversality.InvariantChoice.ConeDichotomy.actual_cone_dichotomy_stability_core
#print axioms InvariantsUniversality.InvariantChoice.ConeDichotomy.stable_image_fairCoinCommutation
#print axioms InvariantsUniversality.InvariantChoice.ConeDichotomy.stable_image_has_borel_law
#print axioms InvariantsUniversality.InvariantChoice.ConeDichotomy.printed_cone_dichotomy_8_1_1

namespace InvariantsUniversality.InvariantChoice.TranslatedObstruction

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.EventualIdealMembership (actual_turing_join)
open InvariantsUniversality.Chapter8.DiagonalEvaluation
open InvariantsUniversality.Chapter8.UltrafilterRepresentation
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.Chapter8.MissingMass (RawTapeDeterminacy rawTapeDet_nullMeasurable
  missingMassLocalGames_of_fullHistoryAD join_continuous)
open scoped ENNReal Topology Classical

abbrev Degree := InvariantsUniversality.InvariantChoice.ConeDichotomy.Degree
abbrev DegreeMap := InvariantsUniversality.InvariantChoice.ConeDichotomy.DegreeMap
private abbrev tapeJoin := InvariantsUniversality.Chapter8.MissingMass.join

def translatedDraw (a r : Tape) : Degree :=
  actualDegree (tapeJoin (a,r))

private theorem translatedDraw_flip (a g r : Tape)
    (finite : ∃ n, ∀ i≥n,g i=false) :
    translatedDraw a (rawXor g r) = translatedDraw a r := by
  let mask : Tape := tapeJoin ((fun _ => false),g)
  obtain ⟨k,hk⟩ := finite
  have hfinite : ∃ n,∀ i≥n,mask i=false := by
    refine ⟨2*k,fun i hi => ?_⟩
    have hki : k ≤ i / 2 := by omega
    change (if i%2=0 then false else g (i/2))=false
    simp [hk _ hki]
  have e : tapeJoin (a,rawXor g r) = rawXor mask (tapeJoin (a,r)) := by
    funext i
    change (if i%2=0 then a (i/2) else rawXor g r (i/2)) =
      (if (if i%2=0 then false else g (i/2)) then
        !(if i%2=0 then a (i/2) else r (i/2)) else
        (if i%2=0 then a (i/2) else r (i/2)))
    by_cases hi : i%2=0 <;> simp [hi,rawXor]
  unfold translatedDraw
  rw [e]
  exact actual_degree_finite_flip _ _ hfinite

private theorem translatedDraw_zero_one (ad : RawTapeDeterminacy) (a : Tape) (A : Set Degree) :
    fairHaar (translatedDraw a ⁻¹' A) = 0 ∨ fairHaar (translatedDraw a ⁻¹' A) = 1 := by
  apply finite_flip_zero_one _ (rawTapeDet_nullMeasurable ad _ _)
  intro g hg
  ext r
  change translatedDraw a (rawXor g r) ∈ A ↔ translatedDraw a r ∈ A
  rw [translatedDraw_flip _ _ _ hg]

private theorem translatedDraw_ae_mem (ad : RawTapeDeterminacy) (a : Tape) (A : Set Degree) :
    A ∈ Filter.map (translatedDraw a) (ae fairHaar) ↔ fairHaar (translatedDraw a ⁻¹' A) = 1 := by
  change translatedDraw a ⁻¹' A ∈ ae fairHaar ↔ _
  exact mem_ae_iff_prob_eq_one₀ (rawTapeDet_nullMeasurable ad _ _)

/-- The completed law of the actual degree of `a⊕r` for a fair real r. -/
noncomputable def translatedLebesgue (ad : RawTapeDeterminacy) (a : Tape) : Ultrafilter Degree :=
  Ultrafilter.ofComplNotMemIff (Filter.map (translatedDraw a) (ae fairHaar)) fun A => by
    rw [translatedDraw_ae_mem ad a Aᶜ,translatedDraw_ae_mem ad a A]
    change (¬fairHaar ((translatedDraw a ⁻¹' A)ᶜ) = 1) ↔ _
    rw [prob_compl_eq_one_iff₀ (rawTapeDet_nullMeasurable ad _ _)]
    exact ⟨fun h => (translatedDraw_zero_one ad a A).resolve_left h,
      fun h h₀ => zero_ne_one (h₀.symm.trans h)⟩

theorem translatedLebesgue_mem (ad : RawTapeDeterminacy) (a : Tape) (A : Set Degree) :
    A ∈ translatedLebesgue ad a ↔ fairHaar (translatedDraw a ⁻¹' A) = 1 :=
  translatedDraw_ae_mem ad a A

def Nonprincipal (W : Ultrafilter Degree) : Prop := ∀ d : Degree, {d} ∉ W

theorem translatedLebesgue_nonprincipal (ad : RawTapeDeterminacy) (a : Tape) :
    Nonprincipal (translatedLebesgue ad a) := by
  intro d mem
  obtain ⟨y,hy⟩ := actualDegree_surjective d
  have sub : translatedDraw a ⁻¹' {d} ⊆ {r | ActualTuringLe (tapeJoin (a,r)) y} := by
    intro r hr
    have eq : actualDegree (tapeJoin (a,r)) = d := hr
    exact ((actualDegree_eq_iff _ _).mp (eq.trans hy.symm)).1
  have hz := measure_mono_null sub (InvariantsUniversality.InvariantChoice.FiniteSlices.physicalTapeDominatesFixedDegree_slice_null a y)
  exact zero_ne_one (hz.symm.trans ((translatedLebesgue_mem ad a _).mp mem))

private theorem translatedInterleave_measurable (a : Tape) :
    Measurable (fun r : Tape => tapeJoin (a,r)) :=
  (join_continuous.comp (continuous_const.prodMk continuous_id)).measurable

theorem translatedLebesgue_commutes (ad : FullHistoryNaturalAD) (a : Tape) :
    FairCoinCommutation (translatedLebesgue (rawTapeDeterminacy_of_naturalAD
      (naturalAD_of_fullHistory ad)) a) := by
  let nar := naturalAD_of_fullHistory ad
  let raw := rawTapeDeterminacy_of_naturalAD nar
  let W := translatedLebesgue raw a
  let ρ := fairHaar.map (fun r : Tape => tapeJoin (a,r))
  let _ : IsProbabilityMeasure ρ := inferInstance
  apply (printed_representation_8_5_1 actualDegree actualDegree_surjective
    actualDegree_fibres_countable W (missingMassLocalGames_of_fullHistoryAD ad actualDegree)).mpr
  refine ⟨ρ,inferInstance,fun A => ?_⟩
  change ρ (actualDegree ⁻¹' A) = ultrafilterIndicator W A
  have tr : NullMeasurableSet (actualDegree ⁻¹' A) ρ := rawTapeDet_nullMeasurable raw ρ _
  rw [show ρ (actualDegree ⁻¹' A) = fairHaar (translatedDraw a ⁻¹' A) from
    Measure.map_apply₀ (translatedInterleave_measurable a).aemeasurable tr]
  rw [ultrafilterIndicator]
  by_cases h : A ∈ W
  · rw [ite_eq_left h]
    exact (translatedLebesgue_mem raw a A).mp h
  · rw [ite_eq_right h]
    exact (translatedDraw_zero_one raw a A).resolve_right fun e => h ((translatedLebesgue_mem raw a A).mpr e)

end InvariantsUniversality.InvariantChoice.TranslatedObstruction

namespace InvariantsUniversality.InvariantChoice.TranslatedObstruction

open InvariantsUniversality.Transport.Transfer (exists_unconditional_uniform_iso)
open Set Function Filter MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.DiagonalEvaluation
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.EventualIdealMembership (actual_turing_join)
open InvariantsUniversality.Chapter8.MissingMass (RawTapeDeterminacy rawTapeDet_nullMeasurable)
open scoped ENNReal

private theorem bimeasurable_coin_chart (μ : Measure Tape) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    ∃ f g : Tape → Tape, MeasurePreserving f fairHaar μ ∧ MeasurePreserving g μ fairHaar ∧
      (∀ᵐ r ∂fairHaar, g (f r) = r) ∧ (∀ᵐ y ∂μ, f (g y) = y) := by
  let _ : NullSingletonClass fairHaar := fairHaar_atomless
  obtain ⟨u,q,mu,mq,iqu,iuq⟩ := exists_unconditional_uniform_iso fairHaar
  obtain ⟨v,p,mv,mp,ipv,ivp⟩ := exists_unconditional_uniform_iso μ
  let f : Tape → Tape := p ∘ u
  let g : Tape → Tape := q ∘ v
  refine ⟨f,g,mp.comp mu,mq.comp mv, ?_, ?_⟩
  · have h := mu.quasiMeasurePreserving.ae ivp
    filter_upwards [h,iqu] with r hr ir
    exact (congrArg q hr).trans ir
  · have h := mv.quasiMeasurePreserving.ae iuq
    filter_upwards [h,ipv] with y hy iy
    exact (congrArg p hy).trans iy

private theorem measurable_tape_oracle_on_conull (μ : Measure Tape) [IsProbabilityMeasure μ]
    (f : Tape → Tape) (hf : Measurable f) :
    ∃ c : Tape, ∀ᵐ r ∂μ, ActualTuringLe (f r) (tapeJoin (c,r)) := by
  obtain ⟨D,hD,fd⟩ := measure_prefix_read_pieces μ f hf
  obtain ⟨c,reads⟩ := prefix_read_single_oracle f D (fun j => (hD j).2)
  exact ⟨c,fd.mono fun r hr => reads r hr⟩

private theorem join_eq_of_two_coded_reads (p c d r y : Tape)
    (hc : ActualTuringLe c p) (hd : ActualTuringLe d p)
    (hy : ActualTuringLe y (tapeJoin (c,r))) (hr : ActualTuringLe r (tapeJoin (d,y))) :
    translatedDraw p y = translatedDraw p r := by
  have yr : ActualTuringLe y (tapeJoin (p,r)) :=
    hy.trans (actual_turing_join (hc.trans (join_tape_left_reducible p r))
      (join_tape_right_reducible p r))
  have ry : ActualTuringLe r (tapeJoin (p,y)) :=
    hr.trans (actual_turing_join (hd.trans (join_tape_left_reducible p y))
      (join_tape_right_reducible p y))
  apply (actualDegree_eq_iff _ _).mpr
  exact ⟨actual_turing_join (join_tape_left_reducible p r) yr,
    actual_turing_join (join_tape_left_reducible p y) ry⟩

section

-- The internal oracle evaluator is irrelevant to the chart composition.
attribute [local irreducible] ActualTuringLe actualDegree

private theorem chart_read_reverse {μ : Measure Tape} {f g : Tape → Tape} (cg : Tape)
    (mf : MeasurePreserving f fairHaar μ)
    (rg : ∀ᵐ y ∂μ, ActualTuringLe (g y) (tapeJoin (cg,y)))
    (inv : ∀ᵐ r ∂fairHaar, g (f r) = r) :
    ∀ᵐ r ∂fairHaar, ActualTuringLe r (tapeJoin (cg,f r)) := by
  have gf : ∀ᵐ r ∂fairHaar, ActualTuringLe (g (f r)) (tapeJoin (cg,f r)) :=
    mf.quasiMeasurePreserving.ae
      (p := fun y : Tape => ActualTuringLe (g y) (tapeJoin (cg,y))) rg
  filter_upwards [gf, inv] with r h₁ h₂
  exact (congrArg (fun z => ActualTuringLe z (tapeJoin (cg,f r))) h₂).mp h₁

private theorem combine_chart_reads (f : Tape → Tape) (cf cg p : Tape)
    (hp : ActualTuringLe (tapeJoin (cf,cg)) p)
    (rf : ∀ᵐ r ∂fairHaar, ActualTuringLe (f r) (tapeJoin (cf,r)))
    (rr : ∀ᵐ r ∂fairHaar, ActualTuringLe r (tapeJoin (cg,f r))) :
    ∀ᵐ r ∂fairHaar, translatedDraw p (f r) = translatedDraw p r := by
  have cp : ActualTuringLe cf p := (join_tape_left_reducible cf cg).trans hp
  have dp : ActualTuringLe cg p := (join_tape_right_reducible cf cg).trans hp
  filter_upwards [rf, rr] with r h₁ h₂
  exact join_eq_of_two_coded_reads p cf cg r (f r) cp dp h₁ h₂

/-- One actual tape binds both Borel directions and all later base degrees.
The conclusion compares the actual degrees of the physical binary joins. -/
theorem coin_chart_degree_agreement (μ : Measure Tape) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    ∃ (f : Tape → Tape) (c : Tape), MeasurePreserving f fairHaar μ ∧
      ∀ p : Tape, ActualTuringLe c p →
        ∀ᵐ r ∂fairHaar, translatedDraw p (f r) = translatedDraw p r := by
  obtain ⟨f,g,mf,mg,inv,_⟩ := bimeasurable_coin_chart μ
  obtain ⟨cf,rf⟩ := measurable_tape_oracle_on_conull fairHaar f mf.measurable
  obtain ⟨cg,rg⟩ := measurable_tape_oracle_on_conull μ g mg.measurable
  have rr : ∀ᵐ r ∂fairHaar, ActualTuringLe r (tapeJoin (cg,f r)) :=
    chart_read_reverse (f := f) (g := g) cg mf rg inv
  refine ⟨f,tapeJoin (cf,cg),mf,?_⟩
  intro p hp
  exact combine_chart_reads f cf cg p hp rf rr

end

theorem translated_coin_chart_law (ad : RawTapeDeterminacy) (μ : Measure Tape)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ c : Tape, ∀ p : Tape, ActualTuringLe c p → ∀ A : Set Degree,
      μ (translatedDraw p ⁻¹' A) = fairHaar (translatedDraw p ⁻¹' A) := by
  obtain ⟨f,c,mf,eq⟩ := coin_chart_degree_agreement μ
  refine ⟨c,fun p hp A => ?_⟩
  have m : NullMeasurableSet (translatedDraw p ⁻¹' A) (fairHaar.map f) :=
    mf.map_eq.symm ▸ rawTapeDet_nullMeasurable ad μ _
  rw [←mf.map_eq,Measure.map_apply₀ mf.measurable.aemeasurable m]
  have h : (translatedDraw p ∘ f) =ᵐ[fairHaar] translatedDraw p := eq p hp
  exact measure_congr (Filter.EventuallyEq.preimage h A)

end InvariantsUniversality.InvariantChoice.TranslatedObstruction

namespace InvariantsUniversality.InvariantChoice.TranslatedObstruction

open Set Function Filter MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.EventualIdealMembership (actual_turing_join)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.Chapter8.MissingMass (RawTapeDeterminacy missingMassLocalGames_of_fullHistoryAD)
open InvariantsUniversality.InvariantChoice.ConeDichotomy
open scoped ENNReal Classical

def joinDegree (p : Tape) : DegreeMap :=
  Quotient.lift (translatedDraw p) (fun x y same => by
    apply (actualDegree_eq_iff _ _).mpr
    exact ⟨actual_turing_join (join_tape_left_reducible p y)
        (same.1.trans (join_tape_right_reducible p y)),
      actual_turing_join (join_tape_left_reducible p x)
        (same.2.trans (join_tape_right_reducible p x))⟩)

@[simp] theorem joinDegree_actualDegree (p r : Tape) :
    joinDegree p (actualDegree r) = translatedDraw p r := rfl

private theorem higher_base_absorbs {p q : Tape} (hpq : ActualTuringLe p q) (r : Tape) :
    joinDegree q (translatedDraw p r) = translatedDraw q r := by
  change actualDegree (tapeJoin (q,tapeJoin (p,r))) = actualDegree (tapeJoin (q,r))
  apply (actualDegree_eq_iff _ _).mpr
  exact ⟨actual_turing_join (join_tape_left_reducible q r)
      (actual_turing_join (hpq.trans (join_tape_left_reducible q r))
        (join_tape_right_reducible q r)),
    actual_turing_join (join_tape_left_reducible q (tapeJoin (p,r)))
      ((join_tape_right_reducible p r).trans (join_tape_right_reducible q (tapeJoin (p,r))))⟩

theorem translatedLebesgue_map_of_le (raw : RawTapeDeterminacy) {p q : Tape}
    (hpq : ActualTuringLe p q) :
    (translatedLebesgue raw p).map (joinDegree q) = translatedLebesgue raw q := by
  apply Ultrafilter.coe_injective
  apply Filter.ext
  intro A
  change (A ∈ (translatedLebesgue raw p).map (joinDegree q)) ↔ A ∈ translatedLebesgue raw q
  rw [Ultrafilter.mem_map,translatedLebesgue_mem,translatedLebesgue_mem]
  have er : translatedDraw p ⁻¹' (joinDegree q ⁻¹' A) = translatedDraw q ⁻¹' A := by
    ext r
    change joinDegree q (translatedDraw p r) ∈ A ↔ translatedDraw q r ∈ A
    rw [higher_base_absorbs hpq]
  rw [er]

private theorem representation_atomless (W : Ultrafilter Degree) (np : Nonprincipal W)
    (ρ : Measure Tape)
    (rep : ∀ A : Set Degree, ρ.completion (actualDegree ⁻¹' A) = ultrafilterIndicator W A) :
    NullSingletonClass ρ := by
  constructor
  intro x
  have hz : ρ (actualDegree ⁻¹' {actualDegree x}) = 0 := by
    have h := rep {actualDegree x}
    change ρ (actualDegree ⁻¹' {actualDegree x}) = _ at h
    simpa only [ultrafilterIndicator, ite_eq_right (np _)] using h
  exact measure_mono_null (fun y h => by
    have e : y = x := h
    subst y
    rfl) hz

theorem translated_obstruction_high_bases (ad : FullHistoryNaturalAD) (W : Ultrafilter Degree)
    (np : Nonprincipal W) (comm : FairCoinCommutation W) :
    ∃ c : Tape, ∀ p : Tape, ActualTuringLe c p →
      W.map (joinDegree p) = translatedLebesgue
        (rawTapeDeterminacy_of_naturalAD (naturalAD_of_fullHistory ad)) p := by
  let raw := rawTapeDeterminacy_of_naturalAD (naturalAD_of_fullHistory ad)
  obtain ⟨ρ,hρ,rep⟩ := (printed_representation_8_5_1 actualDegree actualDegree_surjective
    actualDegree_fibres_countable W (missingMassLocalGames_of_fullHistoryAD ad actualDegree)).mp comm
  let _ : IsProbabilityMeasure ρ := hρ
  let _ : NullSingletonClass ρ := representation_atomless W np ρ rep
  obtain ⟨c,hc⟩ := translated_coin_chart_law raw ρ
  refine ⟨c,fun p hp => ?_⟩
  apply Ultrafilter.coe_injective
  apply Filter.ext
  intro A
  change (A ∈ W.map (joinDegree p)) ↔ A ∈ translatedLebesgue raw p
  rw [Ultrafilter.mem_map,translatedLebesgue_mem]
  have val := rep (joinDegree p ⁻¹' A)
  change ρ (actualDegree ⁻¹' (joinDegree p ⁻¹' A)) = _ at val
  have em : actualDegree ⁻¹' (joinDegree p ⁻¹' A) = translatedDraw p ⁻¹' A := rfl
  rw [em,hc p hp A,ultrafilterIndicator] at val
  by_cases h : joinDegree p ⁻¹' A ∈ W
  · exact ⟨fun _ => val.trans (ite_eq_left h),fun _ => h⟩
  · exact ⟨fun hn => (h hn).elim,fun he => (one_ne_zero (he.symm.trans (val.trans (ite_eq_right h)))).elim⟩

def Reducible (U V : Ultrafilter Degree) : Prop :=
  ∃ f : DegreeMap, V.map f = U

def ConstantOnCone (F : DegreeMap) : Prop :=
  ∃ d : Degree, ContainsActualCone {x | F x = d}

theorem printed_translated_obstruction_8_5_3 (ad : FullHistoryNaturalAD) :
    let games := actualConeGames_of_fullHistoryAD ad
    let M := martin games
    let L := translatedLebesgue (rawTapeDeterminacy_of_naturalAD (naturalAD_of_fullHistory ad))
    (∀ W : Ultrafilter Degree, Nonprincipal W → FairCoinCommutation W →
      ∃ c : Tape, ∀ p : Tape, ActualTuringLe c p → W.map (joinDegree p) = L p) ∧
    ((∀ F : DegreeMap, ConstantOnCone F ∨ ContainsActualCone (DominationBases F)) ↔
      ∀ p : Tape, ¬ Reducible (L p) M) ∧
    ((∀ p : Tape, ¬ Reducible (L p) M) ↔
      ∀ a : Tape, ∃ p : Tape, ActualTuringLe a p ∧ ¬ Reducible (L p) M) := by
  let n := naturalAD_of_fullHistory ad
  let raw := rawTapeDeterminacy_of_naturalAD n
  let games := actualConeGames_of_fullHistoryAD ad
  let M := martin games
  let L := translatedLebesgue raw
  have strict_not_eq (p : Tape) : L p ≠ M := by
    intro e
    have hc : FairCoinCommutation (L p) := translatedLebesgue_commutes ad p
    have hm : FairCoinCommutation M :=
      (congrArg (fun W : Ultrafilter Degree => FairCoinCommutation W) e).mp hc
    exact martin_not_fairCoinCommutation games hm
  refine ⟨fun W np comm => translated_obstruction_high_bases ad W np comm, ?_, ?_⟩
  · constructor
    · intro all p H
      obtain ⟨F,hF⟩ := H
      rcases all F with ⟨d,hd⟩ | hdom
      · have hmem : {d} ∈ M.map F := Ultrafilter.mem_map.mpr
          ((martin_mem games _).mpr hd)
        exact translatedLebesgue_nonprincipal raw p d (hF ▸ hmem)
      · exact strict_not_eq p (hF.symm.trans (dominating_map_martin games F hdom))
    · intro no_L F
      rcases (actual_cone_dichotomy_stability_core ad games F).1 with dom | stable
      · exact Or.inr dom
      · left
        by_contra no_const
        have np : Nonprincipal (M.map F) := by
          intro d hd
          exact no_const ⟨d,(martin_mem games _).mp (Ultrafilter.mem_map.mp hd)⟩
        have comm : FairCoinCommutation (M.map F) :=
          stable_image_fairCoinCommutation n games F stable
        obtain ⟨p,hp⟩ := translated_obstruction_high_bases ad (M.map F) np comm
        exact no_L p ⟨joinDegree p ∘ F,
          (Ultrafilter.map_map M F (joinDegree p)).symm.trans (hp p (ActualTuringLe.refl p))⟩
  · constructor
    · exact fun h a => ⟨a,ActualTuringLe.refl a,h a⟩
    · intro h a bad
      obtain ⟨p,hap,hn⟩ := h a
      obtain ⟨f,hf⟩ := bad
      exact hn ⟨joinDegree p ∘ f, (Ultrafilter.map_map M f (joinDegree p)).symm.trans
        ((congrArg (Ultrafilter.map (joinDegree p)) hf).trans (translatedLebesgue_map_of_le raw hap))⟩

end InvariantsUniversality.InvariantChoice.TranslatedObstruction

#print axioms InvariantsUniversality.InvariantChoice.TranslatedObstruction.translatedLebesgue_nonprincipal
#print axioms InvariantsUniversality.InvariantChoice.TranslatedObstruction.translatedLebesgue_commutes
#print axioms InvariantsUniversality.InvariantChoice.TranslatedObstruction.coin_chart_degree_agreement
#print axioms InvariantsUniversality.InvariantChoice.TranslatedObstruction.translated_obstruction_high_bases
#print axioms InvariantsUniversality.InvariantChoice.TranslatedObstruction.printed_translated_obstruction_8_5_3
namespace InvariantsUniversality.InvariantChoice.AssociatedIdeal

open Set Function Filter MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open scoped Classical ENNReal

private def codeBase (p : Tape) : ℕ → ℕ := fun i => (p i).toNat

private theorem codeBase_measurable : Measurable codeBase :=
  measurable_pi_iff.mpr (fun i => (measurable_of_countable Bool.toNat).comp
    (measurable_pi_apply i))

private noncomputable def candidate (n : ℕ) (p : Tape) : Tape :=
  fun i => decide (expressionBank (fun _ => 0) n (codeBase p) i = 1)

private theorem candidate_measurable (n : ℕ) : Measurable (candidate n) :=
  measurable_pi_iff.mpr (fun i =>
    (measurable_of_countable (fun a : ℕ => decide (a = 1))).comp
      ((measurable_pi_apply i).comp ((expressionBank_borel _ n).comp codeBase_measurable)))

private theorem candidate_norm {x y : Tape} {c : Expr} (h : MatchesTape c x y) :
    candidate (exprIndex c) x = y := by
  have he := expressionBank_exact (fun _ => 0) (codeBase x) c (codeBase y) h
  funext i
  change decide (expressionBank (fun _ => 0) (exprIndex c) (codeBase x) i = 1) = y i
  rw [he]
  change decide ((y i).toNat = 1) = y i
  cases hbit : y i <;> simp

private def isActualRecord (n : ℕ) (p : Tape) : Prop :=
  MatchesTape (exprAt n) p (candidate n p) ∧ actualTapeDegreeSame p (candidate n p)

private theorem isActualRecord_borel (n : ℕ) : MeasurableSet {p | isActualRecord n p} :=
  (matchesTape_measurable id (candidate n) measurable_id (candidate_measurable n)
    (exprAt n)).inter ((measurable_id.prodMk (candidate_measurable n))
      actualTapeDegreeSame_borel)

/-- Index zero is exactly identity; every later index is an actual total
binary oracle program or returns its input. -/
noncomputable def listedClass (n : ℕ) (p : Tape) : Tape :=
  match n with
  | 0 => p
  | k+1 => if isActualRecord k p then candidate k p else p

theorem listedClass_measurable (n : ℕ) : Measurable (listedClass n) := by
  cases n with
  | zero => exact measurable_id
  | succ n =>
    exact Measurable.ite (isActualRecord_borel n) (candidate_measurable n) measurable_id

theorem listedClass_sound (n : ℕ) (p : Tape) :
    actualDegree (listedClass n p) = actualDegree p := by
  cases n with
  | zero => rfl
  | succ n =>
    by_cases h : isActualRecord n p
    · rw [listedClass, ite_eq_left h]
      exact (actualDegree_eq_iff _ _).mpr ⟨h.2.2, h.2.1⟩
    · rw [listedClass, ite_eq_right h]

theorem listedClass_complete (p y : Tape) (eq : actualDegree y = actualDegree p) :
    ∃ n, listedClass n p = y := by
  obtain ⟨yp,py⟩ := (actualDegree_eq_iff _ _).mp eq
  obtain ⟨c,hc⟩ := (compilesTape_iff_actual_recursiveIn y p).mpr yp
  have e : candidate (exprIndex c) p = y := candidate_norm hc
  have h : isActualRecord (exprIndex c) p := by
    change MatchesTape (exprAt (exprIndex c)) p (candidate (exprIndex c) p) ∧
      actualTapeDegreeSame p (candidate (exprIndex c) p)
    rw [e,exprAt_index]
    exact ⟨hc,py,yp⟩
  exact ⟨exprIndex c+1,by rw [listedClass, ite_eq_left h, e]⟩

theorem saturation_associated_ideal (A : Set Tape) :
    actualDegree ⁻¹' (actualDegree '' A) = ⋃ n : ℕ, listedClass n ⁻¹' A := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := hx
    obtain ⟨n,hn⟩ := listedClass_complete x y he
    exact mem_iUnion.mpr ⟨n,show listedClass n x∈A by rw [hn]; exact hy⟩
  · intro hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact ⟨listedClass n x, hn, listedClass_sound n x⟩

end InvariantsUniversality.InvariantChoice.AssociatedIdeal

-- Unchecked offline continuation for the associated-ideal lane.
namespace InvariantsUniversality.InvariantChoice.AssociatedIdealMixture

open Set Function Filter MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.MissingMass (RawTapeDeterminacy rawTapeDet_nullMeasurable)
open scoped Classical ENNReal

private noncomputable def positiveWeight (n : ℕ) : ℝ≥0∞ :=
  2 ^ (-1 - n : ℤ)

private theorem positiveWeight_ne_zero (n : ℕ) : positiveWeight n ≠ 0 := by
  change (2 : ℝ≥0∞) ^ (-1 - n : ℤ) ≠ 0
  exact (ENNReal.zpow_pos (a := 2) (by norm_num) (by norm_num) (-1 - n)).ne'

/-- The literal dyadic mixture of the countably many measurable class moves. -/
noncomputable def weightedImageLaw (T : ℕ → Tape → Tape) (μ : Measure Tape) : Measure Tape :=
  Measure.sum (fun n => positiveWeight n • μ.map (T n))

theorem weightedImageLaw_probability (T : ℕ → Tape → Tape)
    (hT : ∀ n, Measurable (T n)) (μ : Measure Tape) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (weightedImageLaw T μ) := by
  have allMass (n : ℕ) : (μ.map (T n)) Set.univ = 1 := by
    rw [Measure.map_apply (hT n) MeasurableSet.univ,preimage_univ,measure_univ]
  constructor
  rw [weightedImageLaw, Measure.sum_apply _ MeasurableSet.univ]
  simpa only [Measure.smul_apply,smul_eq_mul,allMass,mul_one,positiveWeight] using
    ENNReal.tsum_two_zpow_neg_add_one

theorem weightedImageLaw_null_exact (raw : RawTapeDeterminacy) (T : ℕ → Tape → Tape)
    (hT : ∀ n, Measurable (T n)) (μ : Measure Tape) [IsFiniteMeasure μ] (A : Set Tape) :
    weightedImageLaw T μ A = 0 ↔ μ (⋃ n : ℕ, T n ⁻¹' A) = 0 := by
  rw [weightedImageLaw, Measure.sum_apply_eq_zero, measure_iUnion_null_iff]
  constructor <;> intro h n
  · have hm := (h n : (positiveWeight n • μ.map (T n)) A = 0)
    let _ : IsFiniteMeasure (μ.map (T n)) := μ.isFiniteMeasure_map _
    have hnm := rawTapeDet_nullMeasurable raw (μ.map (T n)) A
    rwa [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply₀ (hT n).aemeasurable hnm,
      mul_eq_zero, or_iff_right (positiveWeight_ne_zero n)] at hm
  · let _ : IsFiniteMeasure (μ.map (T n)) := μ.isFiniteMeasure_map _
    have hnm := rawTapeDet_nullMeasurable raw (μ.map (T n)) A
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply₀ (hT n).aemeasurable hnm, h n, mul_zero]

end InvariantsUniversality.InvariantChoice.AssociatedIdealMixture

namespace InvariantsUniversality.InvariantChoice.AssociatedIdeal
open Set MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.MissingMass (RawTapeDeterminacy)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.InvariantChoice.AssociatedIdealMixture

noncomputable def saturatedLaw (μ : Measure Tape) : Measure Tape :=
  weightedImageLaw listedClass μ

theorem saturatedLaw_probability (μ : Measure Tape) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (saturatedLaw μ) :=
  weightedImageLaw_probability listedClass listedClass_measurable μ

theorem saturatedLaw_null_exact (raw : RawTapeDeterminacy) (μ : Measure Tape)
    [IsFiniteMeasure μ] (A : Set Tape) :
    saturatedLaw μ A = 0 ↔ μ (actualDegree ⁻¹' (actualDegree '' A)) = 0 := by
  simpa only [saturatedLaw,saturation_associated_ideal] using
    weightedImageLaw_null_exact raw listedClass listedClass_measurable μ A

end InvariantsUniversality.InvariantChoice.AssociatedIdeal

namespace InvariantsUniversality.InvariantChoice.AssociatedIdealQuotient

open Set Function Filter MeasureTheory
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Transport.ConditionalRead (uniformReal)
open InvariantsUniversality.Transport.Transfer (exists_unconditional_uniform_iso)
open InvariantsAndUniversality.MeasureExtensions (EventTrace)
open InvariantsAndUniversality.MeasureGeometry
open scoped Classical ENNReal symmDiff

abbrev BorelTapeEvent := {A : Set Cantor // MeasurableSet A}

def associatedRel (K : Set Cantor → Prop) (A B : BorelTapeEvent) : Prop :=
  K (A.1 ∆ B.1)

abbrev QuotientBorel (K : Set Cantor → Prop) (eqv : Equivalence (associatedRel K)) :=
  Quotient (⟨associatedRel K,eqv⟩ : Setoid BorelTapeEvent)

def quotientBorelMk (K : Set Cantor → Prop) (e : Equivalence (associatedRel K))
    (A : BorelTapeEvent) : QuotientBorel K e :=
  Quotient.mk _ A

private theorem associated_ofSet_eq_iff (K : Set Cantor → Prop) (ξ : Measure Cantor)
    (null : ∀ A, ξ A = 0 ↔ K A) (A B : BorelTapeEvent) :
    EventMeasureAlgebra.ofSet ξ A.2 = EventMeasureAlgebra.ofSet ξ B.2 ↔ associatedRel K A B := by
  rw [EventMeasureAlgebra.ofSet_eq_iff, ← measure_symmDiff_eq_zero_iff]
  exact null _

theorem associatedRel_equivalence (K : Set Cantor → Prop) (ξ : Measure Cantor)
    (null : ∀ A, ξ A = 0 ↔ K A) : Equivalence (associatedRel K) := by
  let enc := fun A : BorelTapeEvent => EventMeasureAlgebra.ofSet ξ A.2
  refine ⟨fun A => (associated_ofSet_eq_iff K ξ null A A).mp rfl,?_,?_⟩
  · intro A B h
    have he : enc A = enc B := (associated_ofSet_eq_iff K ξ null A B).mpr h
    exact (associated_ofSet_eq_iff K ξ null B A).mp he.symm
  · intro A B C hAB hBC
    have eAB : enc A = enc B := (associated_ofSet_eq_iff K ξ null A B).mpr hAB
    have eBC : enc B = enc C := (associated_ofSet_eq_iff K ξ null B C).mpr hBC
    exact (associated_ofSet_eq_iff K ξ null A C).mp (eAB.trans eBC)

private noncomputable def eventImage (K : Set Cantor → Prop) (ξ : Measure Cantor)
    (null : ∀ A, ξ A = 0 ↔ K A) (e : Equivalence (associatedRel K)) :
    QuotientBorel K e → EventMeasureAlgebra ξ :=
  Quotient.lift (fun A : BorelTapeEvent => EventMeasureAlgebra.ofSet ξ A.2)
    (fun A B h => (associated_ofSet_eq_iff K ξ null A B).mpr h)

private theorem eventImage_bijective (K : Set Cantor → Prop) (ξ : Measure Cantor)
    (null : ∀ A, ξ A = 0 ↔ K A) (e : Equivalence (associatedRel K)) :
    Bijective (eventImage K ξ null e) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro A B h
    exact Quotient.sound ((associated_ofSet_eq_iff K ξ null A B).mp h)
  · intro u
    obtain ⟨A,hA,h⟩ := u.property
    exact ⟨quotientBorelMk K e ⟨A,hA⟩, Subtype.ext h.symm⟩

private theorem eventImage_le_iff (K : Set Cantor → Prop) (ξ : Measure Cantor)
    (null : ∀ A, ξ A = 0 ↔ K A) (e : Equivalence (associatedRel K))
    (A B : BorelTapeEvent) :
    eventImage K ξ null e (quotientBorelMk K e A) ≤
      eventImage K ξ null e (quotientBorelMk K e B) ↔ K (A.1 \ B.1) := by
  change ξ.restrict A.1 ≤ ξ.restrict B.1 ↔ K (A.1 \ B.1)
  rw [restrict_le_iff_event_aeLE ξ A.2 B.2]
  change (∀ᵐ x ∂ξ, x ∈ A.1 → x ∈ B.1) ↔ K (A.1 \ B.1)
  rw [ae_iff]
  have he : {x | ¬ (x ∈ A.1 → x ∈ B.1)} = A.1 \ B.1 := by
    ext x
    change (¬ (x ∈ A.1 → x ∈ B.1)) ↔ (x ∈ A.1 ∧ x ∉ B.1)
    tauto
  rw [he]
  exact null _

private theorem physical_random_event_iso (ξ : Measure Cantor) [IsProbabilityMeasure ξ]
    [NullSingletonClass ξ] :
    Nonempty (EventMeasureAlgebra ξ ≃o EventMeasureAlgebra uniformReal) := by
  obtain ⟨f,g,mf,mg,h,_⟩ := exists_unconditional_uniform_iso ξ
  have ht : EventTrace f ξ := by
    intro A hA
    refine ⟨g ⁻¹' A,mg.measurable hA,?_⟩
    filter_upwards [h] with x hx
    change (x ∈ A) = (g (f x) ∈ A)
    rw [hx]
  have iso : EventMeasureAlgebra (ξ.map f) ≃o EventMeasureAlgebra ξ :=
    measureAlgebraIso_of_eventTrace mf.measurable ξ ht
  rw [mf.map_eq] at iso
  exact ⟨iso.symm⟩

/-- The canonical order on the actual Borel quotient is difference-null;
the recorded isomorphism identifies it with the complete probability algebra. -/
structure RandomQuotient (K : Set Cantor → Prop) (e : Equivalence (associatedRel K)) where
  order : PartialOrder (QuotientBorel K e)
  randomIso : @OrderIso (QuotientBorel K e) (EventMeasureAlgebra uniformReal)
    order.toLE inferInstance
  mk_le_mk : ∀ A B : BorelTapeEvent,
    @LE.le _ order.toLE (quotientBorelMk K e A) (quotientBorelMk K e B) ↔
      K (A.1 \ B.1)

theorem nullQuotient_random (K : Set Cantor → Prop) (ξ : Measure Cantor)
    [IsProbabilityMeasure ξ] [NullSingletonClass ξ]
    (null : ∀ A, ξ A = 0 ↔ K A) :
    ∃ e : Equivalence (associatedRel K), Nonempty (RandomQuotient K e) := by
  let e := associatedRel_equivalence K ξ null
  obtain ⟨r⟩ := physical_random_event_iso ξ
  let I := (Equiv.ofBijective _ (eventImage_bijective K ξ null e)).trans r.toEquiv
  let o : PartialOrder (QuotientBorel K e) := PartialOrder.lift I I.injective
  refine ⟨e,⟨⟨o,⟨I,Iff.rfl⟩,?_⟩⟩⟩
  intro A B
  change r (eventImage K ξ null e (quotientBorelMk K e A)) ≤
    r (eventImage K ξ null e (quotientBorelMk K e B)) ↔ _
  rw [r.le_iff_le]
  exact eventImage_le_iff K ξ null e A B

end InvariantsUniversality.InvariantChoice.AssociatedIdealQuotient

namespace InvariantsUniversality.InvariantChoice.AssociatedIdeal

open Set Function Filter MeasureTheory
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.UltrafilterRepresentation
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.Chapter8.MissingMass (missingMassLocalGames_of_fullHistoryAD)
open InvariantsUniversality.InvariantChoice.ConeDichotomy
open InvariantsUniversality.InvariantChoice.AssociatedIdealQuotient
open scoped Classical ENNReal

def associatedNull (W : Ultrafilter Degree) (A : Set Tape) : Prop :=
  actualDegree '' A ∉ W

theorem strict_predecessor_commutes (ad : FullHistoryNaturalAD) (W : Ultrafilter Degree)
    (strict : StrictRudinKeisler W (martin (actualConeGames_of_fullHistoryAD ad))) :
    FairCoinCommutation W := by
  let games := actualConeGames_of_fullHistoryAD ad
  obtain ⟨F,hF⟩ := strict.1
  rcases (actual_cone_dichotomy_stability_core ad games F).1 with hdom | hstab
  · have e : W = martin games := hF.symm.trans (dominating_map_martin games F hdom)
    exact (strict.2 ⟨id,(Ultrafilter.map_id W).trans e⟩).elim
  · have h := stable_image_fairCoinCommutation (naturalAD_of_fullHistory ad) games F hstab
    exact (congrArg (fun V : Ultrafilter Degree => FairCoinCommutation V) hF).mp h

/-- Chapter 8.5.4 with the actual Borel null ideal on all tape subsets,
and the canonically ordered quotient of Borel tape events. -/
theorem printed_associated_ideal_8_5_4 (ad : FullHistoryNaturalAD) (W : Ultrafilter Degree)
    (np : ∀ d : Degree, {d} ∉ W)
    (strict : StrictRudinKeisler W (martin (actualConeGames_of_fullHistoryAD ad))) :
    (∃ ξ : Measure Tape, IsProbabilityMeasure ξ ∧ NullSingletonClass ξ ∧
      ∀ A : Set Tape, ξ.completion A = 0 ↔ associatedNull W A) ∧
    ∃ e : Equivalence (associatedRel (associatedNull W)),
      Nonempty (RandomQuotient (associatedNull W) e) := by
  let raw := rawTapeDeterminacy_of_naturalAD (naturalAD_of_fullHistory ad)
  obtain ⟨ρ,hρ,rep⟩ := (printed_representation_8_5_1 actualDegree actualDegree_surjective
    actualDegree_fibres_countable W
    (missingMassLocalGames_of_fullHistoryAD ad actualDegree)).mp
      (strict_predecessor_commutes ad W strict)
  let _ : IsProbabilityMeasure ρ := hρ
  have repZero (D : Set Degree) : ρ (actualDegree ⁻¹' D) = 0 ↔ D ∉ W := by
    have e := rep D
    change ρ (actualDegree ⁻¹' D) = ultrafilterIndicator W D at e
    rw [e,ultrafilterIndicator]
    by_cases h : D ∈ W <;> simp [h]
  let ξ := saturatedLaw ρ
  let _ : IsProbabilityMeasure ξ := saturatedLaw_probability ρ
  have null (A : Set Tape) : ξ A = 0 ↔ associatedNull W A :=
    (saturatedLaw_null_exact raw ρ A).trans (repZero (actualDegree '' A))
  let _ : NullSingletonClass ξ := ⟨fun x => (null {x}).mpr (by
    simpa only [associatedNull,Set.image_singleton] using np (actualDegree x))⟩
  exact ⟨⟨ξ,inferInstance,inferInstance,fun A => null A⟩,
    nullQuotient_random (associatedNull W) ξ null⟩

#print axioms strict_predecessor_commutes
#print axioms printed_associated_ideal_8_5_4
end InvariantsUniversality.InvariantChoice.AssociatedIdeal
namespace InvariantsUniversality.Chapter8.OrdinaryAD

open Set Function Filter
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open scoped Classical

private abbrev CategoryMoveI := NonemptyWord
private abbrev CategoryMoveII := NonemptyWord × Bool

private def categoryWords (z : ℕ → CategoryMoveI × CategoryMoveII) : ℕ → Word
  | 0 => []
  | n+1 => categoryWords z n ++ (z n).1.val ++ (z n).2.1.val

private theorem categoryWords_length (z : ℕ → CategoryMoveI × CategoryMoveII) (n : ℕ) :
    n ≤ (categoryWords z n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := (z n).1.property
    rw [categoryWords, List.length_append, List.length_append]
    omega

private def categoryExtends (z : ℕ → CategoryMoveI × CategoryMoveII) (r : Tape) : Prop :=
  ∀ n, r ∈ rawCylinder (categoryWords z n)

private theorem categoryExtends_unique {z : ℕ → CategoryMoveI × CategoryMoveII}
    {r u : Tape} (hr : categoryExtends z r) (hu : categoryExtends z u) : r = u := by
  funext i
  have hi : i < (categoryWords z (i+1)).length :=
    (Nat.lt_succ_self i).trans_le (categoryWords_length z _)
  have a := hr (i+1)
  have b := hu (i+1)
  rw [rawCylinder_eq] at a b
  exact (mem_iInter.mp a ⟨i,hi⟩).trans (mem_iInter.mp b ⟨i,hi⟩).symm

private theorem category_moveHistory_reverse {X : Type} (x : ℕ → X) (n : ℕ) :
    (moveHistory x n).reverse = history x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [moveHistory,List.reverse_cons,ih,history_succ]

private def categoryFromI (s : StrategyI CategoryMoveI CategoryMoveII) : CatI :=
  fun H => s H.reverse.length fun i => H.reverse[i.val]?.getD (oneFalseBlock,false)

private def categoryFromII (s : StrategyII CategoryMoveI CategoryMoveII) : CatII :=
  fun H => s (H.reverse.length-1) fun i => H.reverse[i.val]?.getD oneFalseBlock

private theorem categoryFromI_at_history (s : StrategyI CategoryMoveI CategoryMoveII)
    (f : ℕ → CategoryMoveII) (n : ℕ) :
    categoryFromI s (moveHistory f n) = (playI s f n).1 := by
  let L := (moveHistory f n).reverse
  have read : L = history f n := category_moveHistory_reverse f n
  have len : L.length = n := (congrArg List.length read).trans (history_length f n)
  calc
    categoryFromI s (moveHistory f n) = s L.length (fun i =>
        L[i.val]?.getD (oneFalseBlock,false)) := rfl
    _ = s n (fun i => L[i.val]?.getD (oneFalseBlock,false)) :=
      congrArg (fun m => s m (fun i => L[i.val]?.getD (oneFalseBlock,false))) len
    _ = (playI s f n).1 := by
      apply congrArg (s n)
      funext i
      rw [read,history,List.getElem?_ofFn,dite_eq_left i.isLt]
      rfl

private theorem categoryFromII_at_history (s : StrategyII CategoryMoveI CategoryMoveII)
    (f : ℕ → CategoryMoveI) (n : ℕ) :
    categoryFromII s (moveHistory f (n+1)) = (playII s f n).2 := by
  let L := (moveHistory f (n+1)).reverse
  have read : L = history f (n+1) := category_moveHistory_reverse f (n+1)
  have len : L.length - 1 = n := by rw [read,history_length,Nat.add_sub_cancel]
  calc
    categoryFromII s (moveHistory f (n+1)) = s (L.length-1) (fun i =>
        L[i.val]?.getD oneFalseBlock) := rfl
    _ = s n (fun i => L[i.val]?.getD oneFalseBlock) :=
      congrArg (fun m => s m (fun i => L[i.val]?.getD oneFalseBlock)) len
    _ = (playII s f n).2 := by
      apply congrArg (s n)
      funext i
      rw [read,history,List.getElem?_ofFn,dite_eq_left i.isLt]
      rfl

private theorem categoryFromI_words (s : StrategyI CategoryMoveI CategoryMoveII)
    (f : ℕ → CategoryMoveII) (n : ℕ) :
    catIWord (categoryFromI s) (moveHistory f n) =
      categoryWords (playI s f) n ++ (playI s f n).1.val := by
  induction n with
  | zero =>
    change (categoryFromI s []).val = (playI s f 0).1.val
    exact congrArg Subtype.val (categoryFromI_at_history s f 0)
  | succ n ih =>
    calc
      catIWord (categoryFromI s) (moveHistory f (n+1)) =
          catIWord (categoryFromI s) (moveHistory f n) ++ (f n).1.val ++
            (categoryFromI s (moveHistory f (n+1))).val := rfl
      _ = categoryWords (playI s f) n ++ (playI s f n).1.val ++
          (f n).1.val ++ (playI s f (n+1)).1.val := by
        rw [ih,categoryFromI_at_history]
      _ = _ := rfl

private theorem categoryFromII_words (s : StrategyII CategoryMoveI CategoryMoveII)
    (f : ℕ → CategoryMoveI) (n : ℕ) :
    catIIWord (categoryFromII s) (moveHistory f n) = categoryWords (playII s f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      catIIWord (categoryFromII s) (moveHistory f (n+1)) =
          catIIWord (categoryFromII s) (moveHistory f n) ++ (f n).val ++
            (categoryFromII s (moveHistory f (n+1))).1.val := rfl
      _ = categoryWords (playII s f) n ++ (f n).val ++
          (playII s f n).2.1.val := by rw [ih,categoryFromII_at_history]
      _ = _ := rfl

/-- Ordinary AD determines the literal category selector game, with both
word moves and the genuine witness digit. -/
theorem categorySelectionGameDetermined_of_naturalAD (ad : NaturalAD)
    (R : Tape → Tape → Prop) : CategorySelectionGameDetermined R := by
  let _ : Encodable NonemptyWord := Encodable.ofCountable _
  let P : (ℕ → CategoryMoveI × CategoryMoveII) → Prop := fun z =>
     ∀ r, categoryExtends z r → ¬ R r (fun n => (z n).2.2)
  rcases determined_encodable ad oneFalseBlock (oneFalseBlock,false) P with
    ⟨s,h⟩ | ⟨s,h⟩
  · refine Or.inl ⟨categoryFromI s,fun f r hr => ?_⟩
    apply h f r
    intro n
    apply tail_prefix_forces_cylinder
      (show (categoryWords (playI s f) n).IsPrefix
        (categoryWords (playI s f) n ++ (playI s f n).1.val) from ⟨_,rfl⟩)
    rw [← categoryFromI_words s f n]
    exact hr n
  · refine Or.inr ⟨categoryFromII s,fun f r hr => ?_⟩
    have ext_r : categoryExtends (playII s f) r := by
      intro n
      rw [← categoryFromII_words s f n]
      exact hr n
    have good : R r (fun n => (playII s f n).2.2) := by
      by_contra nh
      apply h f
      intro u ext_u hu
      exact nh ((congrArg (fun t => R t (fun n => (playII s f n).2.2))
        (categoryExtends_unique ext_u ext_r)).mp hu)
    have et : (fun n => (categoryFromII s (moveHistory f (n+1))).2) =
        (fun n => (playII s f n).2.2) :=
      funext fun n => congrArg Prod.snd (categoryFromII_at_history s f n)
    exact (congrArg (R r) et).mpr good

theorem categorySelectionGameDetermined_of_fullHistoryAD (ad : FullHistoryNaturalAD)
    (R : Tape → Tape → Prop) : CategorySelectionGameDetermined R :=
  categorySelectionGameDetermined_of_naturalAD (naturalAD_of_fullHistory ad) R

end InvariantsUniversality.Chapter8.OrdinaryAD

namespace InvariantsUniversality.InvariantChoice.DisjointPredecessors

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open scoped Classical ENNReal Topology

private def basicTape (i : ℕ) : Set Tape := rawCylinder (enumerateNonemptyWord i).val

private theorem basicTape_open (i : ℕ) : IsOpen (basicTape i) := rawCylinder_open' _

private theorem basicTape_nonempty (i : ℕ) : (basicTape i).Nonempty :=
  rawCylinders_nonempty _

private theorem exists_basicTape_subset (U : Set Tape) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ i, basicTape i ⊆ U := by
  obtain ⟨x,hx⟩ := hn
  have he : x ∈ rawCylinder [] := by simp [rawCylinder]
  obtain ⟨w,hw⟩ := rawExtension_covers_open [] U ho x ⟨hx,he⟩
  obtain ⟨i,rfl⟩ := enumerateNonemptyWord_surj w
  exact ⟨i,by simpa only [List.nil_append,basicTape] using hw⟩

private theorem small_basicTape (ξ : Measure Tape) [IsFiniteMeasure ξ]
    [NullSingletonClass ξ] (x : Tape) (ε : ℝ≥0∞) (ep : 0 < ε) :
    ∃ i, x ∈ basicTape i ∧ ξ (basicTape i) < ε := by
  let K (n : ℕ) := rawCylinder (tapePrefix x (n+1))
  have anti : Antitone K := fun n m h =>
    tail_prefix_forces_cylinder (tapePrefix_isPrefix x (by omega))
  have point : (⋂ n, K n) = {x} := by
    ext y
    constructor
    · intro h
      apply Set.mem_singleton_iff.mpr
      funext i
      have hi : y ∈ K i := mem_iInter.mp h i
      change y ∈ rawCylinder (tapePrefix x (i+1)) at hi
      rw [rawCylinder_at'] at hi
      exact PiNat.mem_cylinder_iff.mp hi i (Nat.lt_succ_self i)
    · intro hy
      have e : y = x := hy
      subst y
      exact mem_iInter.mpr fun i => prefix_self_in_rawCylinder _ _
  have infEq : (⨅ n, ξ (K n)) = 0 := by
    rw [← anti.measure_iInter (fun n => (rawCylinder_open' _).measurableSet.nullMeasurableSet)
      ⟨0,measure_ne_top _ _⟩,point,measure_singleton]
  have e : (⨅ n, ξ (K n)) < ε := by rw [infEq]; exact ep
  obtain ⟨n,hn⟩ := iInf_lt_iff.mp e
  let w : NonemptyWord := ⟨tapePrefix x (n+1),by rw [prefix_length]; omega⟩
  obtain ⟨j,hj⟩ := enumerateNonemptyWord_surj w
  refine ⟨j,?_,?_⟩
  · unfold basicTape; rw [hj]; exact prefix_self_in_rawCylinder _ _
  · unfold basicTape; rw [hj]; exact hn

private theorem choose_nonmeagre_small_tape (ξ : Measure Tape) [IsFiniteMeasure ξ]
    [NullSingletonClass ξ] (h : Tape → Tape) (i : ℕ) (ε : ℝ≥0∞) (ep : 0 < ε) :
    ∃ n, ξ (basicTape n) < ε ∧ ¬ IsMeagre (basicTape i ∩ h ⁻¹' basicTape n) := by
  by_contra hn
  let E (n : ℕ) : Set Tape :=
    if ξ (basicTape n) < ε then basicTape i ∩ h ⁻¹' basicTape n else ∅
  have all (n : ℕ) : IsMeagre (E n) := by
    by_cases hsmall : ξ (basicTape n) < ε
    · change IsMeagre (if ξ (basicTape n) < ε then basicTape i ∩ h ⁻¹' basicTape n else ∅)
      rw [ite_eq_left hsmall]
      by_contra hlarge
      exact hn ⟨n,hsmall,hlarge⟩
    · change IsMeagre (if ξ (basicTape n) < ε then basicTape i ∩ h ⁻¹' basicTape n else ∅)
      rw [ite_eq_right hsmall]
      exact IsMeagre.empty
  have cover : basicTape i ⊆ ⋃ n, E n := by
    intro z hz
    obtain ⟨n,hz',hsz⟩ := small_basicTape ξ (h z) ε ep
    refine mem_iUnion.mpr ⟨n,?_⟩
    change z ∈ (if ξ (basicTape n) < ε then basicTape i ∩ h ⁻¹' basicTape n else ∅)
    rw [ite_eq_left hsz]
    exact ⟨hz,hz'⟩
  exact not_isMeagre_of_isOpen (basicTape_open i) (basicTape_nonempty i)
    ((isMeagre_iUnion all).mono cover)

private theorem residual_of_nonmeagre_each_basic {E : Set Tape} (hE : MeasurableSet E)
    (each : ∀ i, ¬ IsMeagre (basicTape i ∩ E)) :
    E ∈ residual Tape := by
  obtain ⟨U,hU,eq⟩ := hE.residualEq_isOpen
  have hd : Dense U := by
    refine dense_iff_inter_open.mpr fun O hO hOn => ?_
    by_contra none
    obtain ⟨i,hi⟩ := exists_basicTape_subset O hO hOn
    apply each i
    show (basicTape i ∩ E)ᶜ ∈ residual Tape
    filter_upwards [eq] with x hx
    intro hm
    exact none ⟨x,hi hm.1,Eq.mp hx hm.2⟩
  filter_upwards [residual_of_dense_open hU hd,eq] with x hx he
  exact Eq.mpr he hx

private noncomputable def rareCost (j i : ℕ) : ℝ≥0∞ :=
  ((j+1 : ℕ) : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)^(-1-i : ℤ)

private theorem rareCost_pos (j i : ℕ) : 0 < rareCost j i := by
  change 0 < ((j+1 : ℕ) : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)^(-1-i : ℤ)
  exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (by simp)).ne'
    (ENNReal.zpow_pos (a := 2) (by norm_num) (by norm_num) _).ne'

theorem residual_borel_map_has_null_image (ξ : Measure Tape) [IsFiniteMeasure ξ]
    [NullSingletonClass ξ] (h : Tape → Tape) (hh : Measurable h) :
    ∃ N : Set Tape, MeasurableSet N ∧ ξ N = 0 ∧
      ∀ᶠ z in residual Tape, h z ∈ N := by
  choose idx cost witness using fun j i =>
    choose_nonmeagre_small_tape ξ h i (rareCost j i) (rareCost_pos j i)
  let O (j : ℕ) := ⋃ i, basicTape (idx j i)
  have openO (j : ℕ) : IsOpen (O j) := isOpen_iUnion fun _ => basicTape_open _
  have mass (j : ℕ) : ξ (O j) ≤ ((j+1 : ℕ) : ℝ≥0∞)⁻¹ := by
    calc
      ξ (O j) ≤ ∑' i, ξ (basicTape (idx j i)) := measure_iUnion_le _
      _ ≤ ∑' i, rareCost j i := ENNReal.tsum_le_tsum (fun i => (cost j i).le)
      _ = _ := by simp only [rareCost, ENNReal.tsum_mul_left,
        ENNReal.tsum_two_zpow_neg_add_one,mul_one]
  have preRes (j : ℕ) : h ⁻¹' O j ∈ residual Tape := by
    apply residual_of_nonmeagre_each_basic (hh (openO j).measurableSet)
    intro i small
    apply witness j i
    apply small.mono
    intro z hz
    refine ⟨hz.1,?_⟩
    change h z ∈ ⋃ k, basicTape (idx j k)
    exact mem_iUnion.mpr ⟨i,hz.2⟩
  let N := ⋂ j : ℕ, O j
  refine ⟨N,MeasurableSet.iInter (fun j => (openO j).measurableSet),?_,?_⟩
  · by_contra hn
    obtain ⟨n,hn'⟩ := ENNReal.exists_inv_nat_lt hn
    have hle : ξ N ≤ ((n+1 : ℕ) : ℝ≥0∞)⁻¹ :=
      (measure_mono (iInter_subset O n)).trans (mass n)
    exact (not_lt_of_ge (hle.trans (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)))) hn'
  · change h ⁻¹' (⋂ j : ℕ, O j) ∈ residual Tape
    rw [preimage_iInter]
    exact countable_iInter_mem.mpr preRes

end InvariantsUniversality.InvariantChoice.DisjointPredecessors

namespace InvariantsUniversality.InvariantChoice.DisjointPredecessors

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor rawXor_homeomorph bitCylinder)
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.Chapter8.MissingMass (splitHomeomorph bitCylinder_center)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation (wordExtension flipWord_preimage)
open scoped Classical ENNReal Topology

theorem everyTapeSet_baire_of_naturalAD (ad : NaturalAD) (A : Set Tape) :
    BaireMeasurableSet A := by
  let R (r y : Tape) := y 0 = decide (r ∈ A)
  have total (r : Tape) : ∃ y, R r y := ⟨fun _ => decide (r ∈ A),rfl⟩
  obtain ⟨f,mf,ag⟩ := local_selection_category R total
    (categorySelectionGameDetermined_of_naturalAD ad R)
  let B : Set Tape := {r | f r 0 = true}
  have mB : MeasurableSet B :=
    ((measurable_pi_apply 0).comp mf) (measurableSet_singleton true)
  have e : B =ᵇ A := by
    filter_upwards [ag] with r hr
    change (f r 0 = true) = (r ∈ A)
    change f r 0 = decide (r ∈ A) at hr
    rw [hr]
    by_cases h : r ∈ A <;> simp [h]
  exact mB.baireMeasurableSet.congr e

theorem everyTapePairSet_baire_of_naturalAD (ad : NaturalAD) (S : Set (Tape × Tape)) :
    BaireMeasurableSet S := by
  have h := everyTapeSet_baire_of_naturalAD ad (splitHomeomorph ⁻¹' S)
  have hs := BaireMeasurableSet.preimage splitHomeomorph.symm.continuous
    splitHomeomorph.symm.isOpenMap h
  convert hs using 1
  ext z
  change z ∈ S ↔ splitHomeomorph (splitHomeomorph.symm z) ∈ S
  rw [Homeomorph.apply_symm_apply]

private theorem category_finiteFlip_zero_one (S : Set Tape) (hS : BaireMeasurableSet S)
    (inv : ∀ g : Tape, (∃ n : ℕ,∀ i ≥ n,g i = false) → rawXor g ⁻¹' S = S) :
    S ∈ residual Tape ∨ Sᶜ ∈ residual Tape := by
  obtain ⟨U,hU,eq⟩ := hS.residualEq_isOpen
  by_cases ne : U.Nonempty
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨n,_,hsub⟩ := InvariantsUniversality.JPCube.exists_prefix hU hx 0
    let a : Fin n → Bool := fun i=>x i
    have sC : bitCylinder a ⊆ U := by rw [bitCylinder_center]; exact hsub
    let g (b : Fin n → Bool) : Tape := rawXor (wordExtension b) (wordExtension a)
    have hg (b : Fin n → Bool) : ∀ k ≥ n, g b k = false := by
      intro k hk
      simp [g,rawXor,wordExtension,not_lt.mpr hk]
    have agree (b : Fin n → Bool) :
        ∀ᶠ r in residual Tape, (rawXor (g b) r ∈ S) = (rawXor (g b) r ∈ U) := by
      obtain ⟨H,hH⟩ := rawXor_homeomorph (g b)
      rw [←hH]
      exact (tendsto_residual_of_isOpenMap H.continuous H.isOpenMap) eq
    left
    filter_upwards [eventually_countable_forall.2 agree] with r hr
    let b : Fin n → Bool := fun i => r i
    have hm : r ∈ bitCylinder b := fun _ => rfl
    have ha : rawXor (g b) r ∈ bitCylinder a := by
      change r ∈ rawXor (rawXor (wordExtension b) (wordExtension a)) ⁻¹' bitCylinder a
      rwa [flipWord_preimage]
    have hS' : rawXor (g b) r ∈ S := Eq.mpr (hr b) (sC ha)
    have hm' : r ∈ rawXor (g b) ⁻¹' S := hS'
    rwa [inv (g b) ⟨n,hg b⟩] at hm'
  · right
    have Uempty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp ne
    subst U
    filter_upwards [eq] with r hr
    intro h
    exact Eq.mp hr h

private theorem category_conull_exclusive {S : Set Tape} (h : S ∈ residual Tape)
    (hc : Sᶜ ∈ residual Tape) : False := by
  exact not_isMeagre_of_mem_residual h hc

noncomputable def categoryImage {Y : Type*} (ad : NaturalAD) (draw : Tape → Y)
    (inv : ∀ g : Tape, (∃ n : ℕ,∀ i ≥ n,g i = false) → ∀ r, draw (rawXor g r) = draw r) :
    Ultrafilter Y :=
  Ultrafilter.ofComplNotMemIff (Filter.map draw (residual Tape)) (fun A => by
    change (¬ (draw ⁻¹' A)ᶜ ∈ residual Tape) ↔ draw ⁻¹' A ∈ residual Tape
    have hi : ∀ g : Tape, (∃ n : ℕ,∀ i ≥ n,g i = false) →
        rawXor g ⁻¹' (draw ⁻¹' A) = draw ⁻¹' A := by
      intro g hg
      ext r
      change draw (rawXor g r) ∈ A ↔ draw r ∈ A
      rw [inv g hg r]
    exact ⟨(category_finiteFlip_zero_one _ (everyTapeSet_baire_of_naturalAD ad _) hi).resolve_right,
      category_conull_exclusive⟩)

theorem categoryImage_mem {Y : Type*} (ad : NaturalAD) (draw : Tape → Y) (inv)
    (A : Set Y) : A ∈ categoryImage ad draw inv ↔ ∀ᶠ z in residual Tape, draw z ∈ A :=
  Iff.rfl

/-- Both actual orders of the two category ultrafilter quantifiers agree,
even after an arbitrary map of the coded quotient. -/
def SelfCommutes {Y : Type*} (U : Ultrafilter Y) : Prop :=
  ∀ E : Set (Y × Y), {x | {y | (x,y) ∈ E} ∈ U} ∈ U ↔
    {y | {x | (x,y) ∈ E} ∈ U} ∈ U

theorem categoryImage_selfCommutes {Y Z : Type*} (ad : NaturalAD) (draw : Tape → Y) (inv)
    (f : Y → Z) : SelfCommutes ((categoryImage ad draw inv).map f) := by
  intro E
  simp only [Ultrafilter.mem_map,categoryImage_mem]
  exact (everyTapePairSet_baire_of_naturalAD ad
    {z : Tape × Tape | (f (draw z.1),f (draw z.2)) ∈ E}).eventually_eventually_swap

end InvariantsUniversality.InvariantChoice.DisjointPredecessors

namespace InvariantsUniversality.InvariantChoice.DisjointPredecessors

open Set Function Filter MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.EventualIdealMembership (actual_turing_join)
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.InvariantChoice.ConeDichotomy
open scoped Classical ENNReal

private def strictDegreePair (d e : Degree) : Prop :=
  ∃ x y : Tape, actualDegree x = d ∧ actualDegree y = e ∧
    ActualTuringLe x y ∧ ¬ ActualTuringLe y x

private theorem strictDegreePair_mk (x y : Tape) :
    strictDegreePair (actualDegree x) (actualDegree y) ↔
      ActualTuringLe x y ∧ ¬ ActualTuringLe y x := by
  constructor
  · rintro ⟨u,v,hu,hv,h,nh⟩
    obtain ⟨_,xu⟩ := (actualDegree_eq_iff u x).mp hu
    obtain ⟨vy,_⟩ := (actualDegree_eq_iff v y).mp hv
    exact ⟨xu.trans (h.trans vy),fun yx => nh (vy.trans (yx.trans xu))⟩
  · intro h
    exact ⟨x,y,rfl,rfl,h⟩

private theorem exists_not_reducible_to (x : Tape) : ∃ r : Tape, ¬ ActualTuringLe r x := by
  let _ : NullSingletonClass fairHaar := fairHaar_atomless
  have z : fairHaar {r | ActualTuringLe r x} = 0 := (lowerTapes_countable x).measure_zero _
  have h : ∀ᵐ r ∂fairHaar, ¬ ActualTuringLe r x :=
    ae_iff.mpr (by simpa only [not_not] using z)
  exact Filter.nonempty_of_mem h

theorem martin_not_selfCommutes (games : ActualConeGames) : ¬ SelfCommutes (martin games) := by
  let E : Set (Degree × Degree) := {w | strictDegreePair w.1 w.2}
  have row (d : Degree) : {e | (d,e) ∈ E} ∈ martin games := by
    obtain ⟨x,rfl⟩ := actualDegree_surjective d
    obtain ⟨r,hr⟩ := exists_not_reducible_to x
    let p := InvariantsUniversality.Chapter8.MissingMass.join (x,r)
    apply (martin_mem games _).mpr
    refine ⟨p,fun z hz => ?_⟩
    apply (strictDegreePair_mk x z).mpr
    exact ⟨(join_tape_left_reducible x r).trans hz,
      fun zx => hr ((join_tape_right_reducible x r).trans (hz.trans zx))⟩
  have col (d : Degree) : {e | (e,d) ∈ E} ∉ martin games := by
    obtain ⟨y,rfl⟩ := actualDegree_surjective d
    apply Ultrafilter.compl_mem_iff_notMem.mp
    apply (martin_mem games _).mpr
    refine ⟨y,fun z hz bad => ?_⟩
    exact ((strictDegreePair_mk z y).mp bad).2 hz
  intro comm
  have e := comm E
  have all : {d | {e | (d,e) ∈ E} ∈ martin games} = univ := by
    ext d; exact ⟨fun _=> trivial,fun _=>row d⟩
  rw [all] at e
  obtain ⟨d,hd⟩ := Filter.nonempty_of_mem (e.mp Filter.univ_mem)
  exact col d hd

end InvariantsUniversality.InvariantChoice.DisjointPredecessors

namespace InvariantsUniversality.InvariantChoice.TranslatedObstruction

open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests

theorem translatedDraw_finiteFlip_invariant (a g r : Tape)
    (finite : ∃ n, ∀ i ≥ n, g i = false) :
    translatedDraw a (rawXor g r) = translatedDraw a r :=
  translatedDraw_flip a g r finite

end InvariantsUniversality.InvariantChoice.TranslatedObstruction

namespace InvariantsUniversality.InvariantChoice.DisjointPredecessors

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.Chapter8.MissingMass (missingMassLocalGames_of_fullHistoryAD
  rawTapeDet_nullMeasurable)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation
open InvariantsUniversality.InvariantChoice.ConeDichotomy
open InvariantsUniversality.InvariantChoice.TranslatedObstruction
  (translatedDraw translatedDraw_finiteFlip_invariant Reducible Nonprincipal)
open InvariantsUniversality.InvariantChoice.AssociatedIdeal
  (saturatedLaw saturatedLaw_probability saturatedLaw_null_exact)
open scoped Classical ENNReal Topology

noncomputable def baireDegreeLaw (ad : NaturalAD) (a : Tape) : Ultrafilter Degree :=
  categoryImage ad (translatedDraw a) (fun g hg r=>translatedDraw_finiteFlip_invariant a g r hg)

def BorelInducedDegreeLaw (W : Ultrafilter Degree) : Prop :=
  ∃ ρ : Measure Tape, IsProbabilityMeasure ρ ∧
    ∀ A : Set Degree, ρ.completion (actualDegree ⁻¹' A) = ultrafilterIndicator W A

private theorem commutes_iff_induced (ad : FullHistoryNaturalAD) (W : Ultrafilter Degree) :
    FairCoinCommutation W ↔ BorelInducedDegreeLaw W :=
  printed_representation_8_5_1 actualDegree actualDegree_surjective
    actualDegree_fibres_countable W (missingMassLocalGames_of_fullHistoryAD ad actualDegree)

theorem BorelInducedDegreeLaw.map {W : Ultrafilter Degree} (hW : BorelInducedDegreeLaw W)
    (ad : FullHistoryNaturalAD) (F : DegreeMap) : BorelInducedDegreeLaw (W.map F) :=
  (commutes_iff_induced ad (W.map F)).mp
    (fairCoinCommutation_map ((commutes_iff_induced ad W).mpr hW) F)

theorem baireDegree_induced_image_principal (ad : FullHistoryNaturalAD) (a : Tape)
    (F : DegreeMap) (hrep : BorelInducedDegreeLaw ((baireDegreeLaw (naturalAD_of_fullHistory ad) a).map F)) :
    ¬ Nonprincipal ((baireDegreeLaw (naturalAD_of_fullHistory ad) a).map F) := by
  intro np
  let D := baireDegreeLaw (naturalAD_of_fullHistory ad) a
  let W := D.map F
  obtain ⟨ρ,hρ,rep⟩ := hrep
  let _ : IsProbabilityMeasure ρ := hρ
  have repZero (A : Set Degree) : ρ (actualDegree ⁻¹' A) = 0 ↔ A ∉ W := by
    have e := rep A
    change ρ (actualDegree ⁻¹' A) = ultrafilterIndicator W A at e
    rw [e,ultrafilterIndicator]
    by_cases h : A ∈ W <;> simp [h]
  let ξ := saturatedLaw ρ
  let _ : IsProbabilityMeasure ξ := saturatedLaw_probability ρ
  have null (A : Set Tape) : ξ A = 0 ↔ actualDegree '' A ∉ W :=
    (saturatedLaw_null_exact (rawTapeDeterminacy_of_naturalAD (naturalAD_of_fullHistory ad)) ρ A).trans
      (repZero (actualDegree '' A))
  let _ : NullSingletonClass ξ := ⟨fun x => (null {x}).mpr (by
    simpa only [Set.image_singleton] using np (actualDegree x))⟩
  let R (z y : Tape) : Prop := actualDegree y = F (translatedDraw a z)
  have total (z : Tape) : ∃ y, R z y := actualDegree_surjective _
  obtain ⟨h,hm,hr⟩ := local_selection_category R total
    (categorySelectionGameDetermined_of_fullHistoryAD ad R)
  obtain ⟨N,_hN,nul,gen⟩ := residual_borel_map_has_null_image ξ h hm
  have mem : actualDegree '' N ∈ W := by
    change actualDegree '' N ∈ D.map F
    rw [Ultrafilter.mem_map]
    change F ⁻¹' (actualDegree '' N) ∈
      categoryImage (naturalAD_of_fullHistory ad) (translatedDraw a) _
    rw [categoryImage_mem]
    filter_upwards [hr,gen] with z hz hn
    exact ⟨h z,hn,hz⟩
  exact (null N).mp nul mem

private theorem common_image_martin_induced (ad : FullHistoryNaturalAD) (a : Tape)
    (F G : DegreeMap) (same : (baireDegreeLaw (naturalAD_of_fullHistory ad) a).map F =
      (martin (actualConeGames_of_fullHistoryAD ad)).map G) :
    BorelInducedDegreeLaw ((baireDegreeLaw (naturalAD_of_fullHistory ad) a).map F) := by
  let games := actualConeGames_of_fullHistoryAD ad
  rcases (actual_cone_dichotomy_stability_core ad games G).1 with dom | stable
  · have e := same.trans (dominating_map_martin games G dom)
    have hf : SelfCommutes ((baireDegreeLaw (naturalAD_of_fullHistory ad) a).map F) :=
      categoryImage_selfCommutes _ _ _ F
    exact (martin_not_selfCommutes games
      ((congrArg (fun U : Ultrafilter Degree=>SelfCommutes U) e).mp hf)).elim
  · rw [same]
    exact (commutes_iff_induced ad _).mp
      (stable_image_fairCoinCommutation (naturalAD_of_fullHistory ad) games G stable)

def NoCommonNonprincipal (U V : Ultrafilter Degree) : Prop :=
  ¬ ∃ W : Ultrafilter Degree, Nonprincipal W ∧ Reducible W U ∧ Reducible W V

/-- Exact corollary of the two distinct category/probability readouts on
the actual Turing-degree quotient. -/
theorem printed_disjoint_predecessors_8_5_5 (ad : FullHistoryNaturalAD) (a : Tape) :
    let B := baireDegreeLaw (naturalAD_of_fullHistory ad) a
    NoCommonNonprincipal B (martin (actualConeGames_of_fullHistoryAD ad)) ∧
      ∀ V : Ultrafilter Degree, BorelInducedDegreeLaw V → NoCommonNonprincipal B V := by
  constructor
  · rintro ⟨W,np,⟨F,hF⟩,⟨G,hG⟩⟩
    have rep := common_image_martin_induced ad a F G (hF.trans hG.symm)
    have hnp : Nonprincipal ((baireDegreeLaw (naturalAD_of_fullHistory ad) a).map F) :=
      (congrArg (fun U : Ultrafilter Degree => Nonprincipal U) hF).mpr np
    exact baireDegree_induced_image_principal ad a F rep hnp
  · intro V hV
    rintro ⟨W,np,⟨F,hF⟩,⟨G,hG⟩⟩
    have hrep : BorelInducedDegreeLaw ((baireDegreeLaw (naturalAD_of_fullHistory ad) a).map F) :=
      (congrArg (fun U : Ultrafilter Degree => BorelInducedDegreeLaw U)
        (hF.trans hG.symm)).mpr (hV.map ad G)
    have hnp : Nonprincipal ((baireDegreeLaw (naturalAD_of_fullHistory ad) a).map F) :=
      (congrArg (fun U : Ultrafilter Degree => Nonprincipal U) hF).mpr np
    exact baireDegree_induced_image_principal ad a F hrep hnp

#print axioms printed_disjoint_predecessors_8_5_5
end InvariantsUniversality.InvariantChoice.DisjointPredecessors
