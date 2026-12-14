module

public import Execution
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.MvPolynomial.Eval
public import Lemmata.FockCircuits.PartialCancellation
public import Lemmata.FockCircuits.SignedKernel
public import Lemmata.FockCircuits.Duality
public import Lemmata.FockCircuits.PartitionAnalysis
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt
public import OAI.LinearAlgebra.SpectralBooks.Theorem
public import OAI.LinearAlgebra.SpectralBooks.GeodesicExtension
public import OAI.LinearAlgebra.SpectralBooks.GroundFieldComparison
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Rat
public import OAI.LinearAlgebra.MatrixExponent.FieldExtension
public import OAI.LinearAlgebra.MatrixExponent.UpperBound
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
set_option backward.privateInPublic true



/- Part: Straight -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- A straight-line program. A step adds a sum or product of two already
available entries. Output entries may reuse any earlier gate at no charge. -/
inductive Runs {R : Type} [CommRing R] : Set R → ℕ → Set R → Prop where
  | done {G : Set R} {n : ℕ} {S : Set R} : S ⊆ G → Runs G n S
  | step {G : Set R} {n : ℕ} {S : Set R} {x y z : R} :
      x ∈ G → y ∈ G → (z=x+y ∨ z=x*y) → Runs (insert z G) n S → Runs G (n+1) S

variable {R : Type} [CommRing R] {G G' O T : Set R} {m n : ℕ} {x y : R}
def Ready (G : Set R) : Prop := (0 : R) ∈ G ∧ (1 : R) ∈ G ∧ (-1 : R) ∈ G
theorem Ready.mono (h : Ready G) (hG : G ⊆ G') : Ready G' := ⟨hG h.1,hG h.2.1,hG h.2.2⟩

namespace Runs

theorem mono (h : Runs G n O) (a : G ⊆ G') (b : n ≤ m) (c : T ⊆ O) : Runs G' m T := by
  induction h generalizing G' m with
  | done h => exact done (c.trans (h.trans a))
  | @step G n O x y z hx hy hz h ih =>
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact step (a hx) (a hy) hz (ih (Set.insert_subset_insert a) (by omega) c)

theorem inc (h : Runs G n O) (b : n ≤ m) : Runs G m O := h.mono (by rfl) b (by rfl)
theorem into (h : Runs G n O) (c : T ⊆ O) : Runs G n T := h.mono (by rfl) le_rfl c
theorem start (h : Runs G n O) (a : G ⊆ G') : Runs G' n O := h.mono a le_rfl (by rfl)

theorem seq (h : Runs G n O)
    (k : ∀ H, G ⊆ H → O ⊆ H → Runs H m T) : Runs G (n+m) T := by
  induction h with
  | done a => exact (k _ (by rfl) a).inc (by omega)
  | @step G n O x y z hx hy hz h ih =>
    rw [Nat.succ_add]
    exact step hx hy hz (ih (fun H g o => k H ((Set.subset_insert _ _).trans g) o))

theorem both (h : Runs G n O) (k : Runs G m T) : Runs G (n+m) (O ∪ T) :=
  h.seq fun H g o => (k.start g).seq (m:=0) (fun K hk t => done <|
      Set.union_subset (o.trans hk) t)

theorem val (hx : x ∈ G) : Runs G n {x} := done (Set.singleton_subset_iff.mpr hx)
theorem plus (hx : x ∈ G) (hy : y ∈ G) : Runs G 1 {x+y} :=
  step hx hy (Or.inl rfl) (val (Set.mem_insert _ _))
theorem times (hx : x ∈ G) (hy : y ∈ G) : Runs G 1 {x*y} :=
  step hx hy (Or.inr rfl) (val (Set.mem_insert _ _))

theorem plus' (h : Runs G n {x}) (k : Runs G m {y}) : Runs G (n+m+1) {x+y} :=
  (h.both k).seq fun H _ a => plus (a (Or.inl rfl)) (a (Or.inr rfl))
theorem times' (h : Runs G n {x}) (k : Runs G m {y}) : Runs G (n+m+1) {x*y} :=
  (h.both k).seq fun H _ a => times (a (Or.inl rfl)) (a (Or.inr rfl))

theorem family {I : Type} [Fintype I] (S : I → Set R) (h : ∀ i, Runs G n (S i)) :
    Runs G (Fintype.card I*n) (⋃ i, S i) := by
  have hs (s : Finset I) : Runs G (s.card*n) (⋃ i ∈ s, S i) := by
    induction s using Finset.induction_on with
    | empty => exact done (by simp)
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi,add_mul,one_mul,add_comm]
      exact ((h i).both ih).into (by simp)
  simpa using hs Finset.univ

theorem family' {I : Type} [Fintype I] (f : I → R) (h : ∀ i, Runs G n {f i}) :
    Runs G (Fintype.card I*n) (Set.range f) :=
  (family (fun i => {f i}) h).into (by rintro _ ⟨i,rfl⟩; exact Set.mem_iUnion.mpr ⟨i,rfl⟩)

theorem sumOn {I : Type} (s : Finset I) (f : I → R) (z : (0:R) ∈ G)
    (h : ∀ i ∈ s, Runs G n {f i}) :
    Runs G (s.card*(n+1)) {∑ i ∈ s, f i} := by
  induction s using Finset.induction_on with
  | empty => simpa using val (n:=0) z
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,add_mul,one_mul,Finset.sum_insert hi]
    exact ((h i (by simp)).plus' (ih fun j hj => h _ (by simp [hj]))).inc (by omega)

theorem sumAll {I : Type} [Fintype I] (f : I → R) (z : (0:R) ∈ G)
    (h : ∀ i, Runs G n {f i}) :
    Runs G (Fintype.card I*(n+1)) {∑ i, f i} :=
  sumOn univ f z fun i _ => h i

theorem prodAll {I : Type} [Fintype I] (f : I → R) (z : (1:R) ∈ G)
    (h : ∀ i, f i ∈ G) : Runs G (Fintype.card I) {∏ i, f i} := by
  have hs (s : Finset I) : Runs G s.card {∏ i ∈ s, f i} := by
    induction s using Finset.induction_on with
    | empty => simpa using val (n:=0) z
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi,Finset.prod_insert hi]
      simpa using ((val (n:=0) (h i)).times' ih)
  exact hs univ

end Runs
end HC
end

/- Part: Circuit -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

namespace Circuit
variable {V R S : Type} [CommRing R] [CommRing S]

theorem natural (a : R →+* S) (p : Circuit V) (x : V → R) :
    a (p.eval x) = p.eval (a ∘ x) := by
  induction p with
  | ret i => rfl
  | add i j p ih =>
    rw [eval,eval,ih]
    apply congrArg
    funext k
    cases k <;> simp [env]
  | mul i j p ih =>
    rw [eval,eval,ih]
    apply congrArg
    funext k
    cases k <;> simp [env]

theorem realize {G O : Set R} {n : ℕ} (h : Runs G n O) (x : V → R)
    (hx : G ⊆ Set.range x) (z : R) (hz : z∈O) :
    ∃ p : Circuit V, p.gates ≤ n ∧ p.eval x=z := by
  induction h generalizing V with
  | done h =>
    obtain ⟨i,hi⟩ := hx (h hz)
    exact ⟨.ret i,Nat.zero_le _,hi⟩
  | @step G n O a b c ha hb hc _ ih =>
    obtain ⟨i,hi⟩ := hx ha
    obtain ⟨j,hj⟩ := hx hb
    have h' : insert c G ⊆ Set.range (env c x) := by
      rintro u (rfl|hu)
      · exact ⟨none,rfl⟩
      · obtain ⟨k,hk⟩ := hx hu
        exact ⟨some k,hk⟩
    obtain ⟨p,hp,ep⟩ := ih (env c x) h' hz
    rcases hc with rfl|rfl
    · exact ⟨.add i j p,Nat.succ_le_succ hp,by rw [eval,hi,hj,ep]⟩
    · exact ⟨.mul i j p,Nat.succ_le_succ hp,by rw [eval,hi,hj,ep]⟩
end Circuit
end HC
end

/- Part: Shift -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Lemmata.FockCircuits.FiniteIdentity LaurentPolynomial

variable {R : Type} [CommRing R]

def coeffAt (p : LaurentPolynomial R) (s : ℤ) : R :=
  ((LaurentPolynomial.T (-2*s)) * p).coeff 0

@[simp] lemma coeffAt_zero (p : LaurentPolynomial R) : coeffAt p 0 = p.coeff 0 := by
  simp [coeffAt]

lemma coeffAt_diff (p : LaurentPolynomial R) (s : ℤ) :
    coeffAt ((T 2 - 1) * p) s = coeffAt p (s-1) - coeffAt p s := by
  simp only [coeffAt, ← mul_assoc, mul_sub, ← T_add, mul_one, sub_mul,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  rw [show -2*s+2 = -2*s- -2 by ring]

lemma upper_vanish {p : LaurentPolynomial R} {b : ℤ}
    (hp : UpperBound R p b) (s : ℤ) (hs : b < 2*s) : coeffAt p s = 0 := by
  have h : UpperBound R (T (-2*s)) (-2*s) := by
    simpa using upperBound_monomial R 1 (-2*s) (-2*s) le_rfl
  exact constantTerm_eq_zero_of_upperBound R (upperBound_mul R h hp) (by omega)

lemma lower_vanish {p : LaurentPolynomial R} {b : ℤ}
    (hp : LowerBound R p b) (s : ℤ) (hs : 2*s < b) : coeffAt p s = 0 := by
  have h : LowerBound R (T (-2*s)) (-2*s) := by
    simpa using lowerBound_monomial R 1 (-2*s) (-2*s) le_rfl
  exact constantTerm_eq_zero_of_lowerBound R (lowerBound_mul R h hp) (by omega)

lemma telescope (F G : LaurentPolynomial R) (W : ℕ) (u : R)
    (hf : UpperBound R F (2*W))
    (hg : LowerBound R G (-2*W))
    (hc : ∀ j : Channel W, coeffAt ((T 2 - 1) * F) (offset j) =
        u * coeffAt ((T 2 - 1) * G) (offset j)) :
    ∑ j : Channel W, coeffAt ((T 2 - 1) * F) (offset j) =
      F.coeff 0 - u * G.coeff 0 := by
  let f (j : ℕ) := coeffAt ((T 2 - 1) * F) ((j:ℤ)-W)
  let g (j : ℕ) := coeffAt ((T 2 - 1) * G) ((j:ℤ)-W)
  have h1 : ∑ j ∈ Finset.range (W+1), f j = u * (0 - G.coeff 0) := by
    have ht := Finset.sum_range_sub' (fun j => coeffAt G ((j:ℤ)-W-1)) (W+1)
    rw [lower_vanish hg _ (by omega), show ((↑(W+1) : ℤ) - W - 1) = 0 by omega,
      coeffAt_zero] at ht
    rw [← ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < W+1 := Finset.mem_range.mp hj
    have e : f j = u * g j := hc ⟨j, by omega⟩
    rw [e]
    dsimp [g]
    rw [coeffAt_diff, show (((j:ℤ)+1)-W-1) = j-(W:ℤ) by omega]
  have h2 : ∑ j ∈ Finset.range (W+1), f (W+1+j) = F.coeff 0 - 0 := by
    have ht := Finset.sum_range_sub' (fun j => coeffAt F (j:ℤ)) (W+1)
    rw [Nat.cast_zero, coeffAt_zero, upper_vanish hf _ (by omega)] at ht
    rw [← ht]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [f]
    rw [coeffAt_diff, show ((W:ℤ) + 1 + j - W) = j+1 by omega,
      show ((j:ℤ)+1-1) = j by omega]
  change ∑ j : Channel W, f j.val = _
  rw [Fin.sum_univ_eq_sum_range f, Finset.sum_range_add, h1, h2]
  ring
end HC4
end

/- Part: Central -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity LaurentPolynomial

variable (R : Type) [CommRing R]

lemma coeffAt_scalar (s : ℤ) (x y z : LaurentPolynomial R) (c : R) :
    coeffAt (x * (C c * y) * z) s = c * coeffAt (x*y*z) s := by
  unfold coeffAt
  rw [show T (-2*s) * (x * (C c * y) * z) = C c * (T (-2*s) * (x*y*z)) by ring,
    constantTerm_C_mul]

lemma forward_cleared (L W d : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (A.map Sum.inl) (B.map Sum.inr))
    (hdegree : 2*d = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (hW : sourceEnergy B = W)
    (I J : Finset ℕ) (hIJ : doubledEnergy I = doubledEnergy J)
    (he : doubledEnergy I = W) (hcut : 8*W+8 ≤ L)
    (s : ℤ) (hs : -(W:ℤ) ≤ s) (hs' : s ≤ (W:ℤ)+1) :
    coeffAt (actualTerm R L d t I J) s = coeffAt (commonTerm R L d t I J) s := by
  have hleft := forward_left_conservation ht
  have hright := forward_right_conservation ht
  have hpole := two_poleSum (orientedPairs t)
  have hp : poleSum (orientedPairs t) ≤ d := by omega
  have hP : ∀ p ∈ orientedPairs t, p.2 ≤ W := by
    intro p h
    have h' := pairedRightWeight_mem h
    omega
  have hv := (forward_partial_coefficient_bounds R L ht I J hIJ).1
  have ht' : UpperBound R (T (-2*s)) (-2*s) := by
    simpa using upperBound_monomial R 1 (-2*s) (-2*s) le_rfl
  have hq := upperBound_mul R ht' (multiplier_upperBound R (d-poleSum (orientedPairs t)))
  rw [actualTerm, forward_matching_coefficient R L ht,
    coeffAt_scalar, commonTerm, if_pos hp, forward_common_coefficient R ht, coeffAt_scalar]
  congr 1
  rw [weighted_product_factor R (orientedPairs t) (T 2 - 1)
    (fun p => p.1 + p.2 + 1) (fun p => forwardTail R 0 L p.1 p.2) d hp]
  unfold coeffAt
  simp only [← mul_assoc]
  exact forward_products_constantTerm R L W (orientedPairs t) (by omega) hP
    _ _ _ _ hq hv (by omega)

lemma reverse_cleared (L W d : ℕ) {A B : List ℕ} {t : Matching.Term SourceIndex}
    (ht : t ∈ Matching.terms (B.map Sum.inr) (A.map Sum.inl))
    (hdegree : 2*d = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (hW : sourceEnergy B = W)
    (I J : Finset ℕ) (hIJ : doubledEnergy I = doubledEnergy J)
    (he : doubledEnergy I = W) (hcut : 8*W+8 ≤ L)
    (s : ℤ) (hs : -(W:ℤ) ≤ s) (hs' : s ≤ (W:ℤ)+1) :
    coeffAt (actualTerm R L d t I J) s = coeffAt (commonTerm R L d t I J) s := by
  have hleft := reverse_left_conservation ht
  have hright := reverse_right_conservation ht
  have hpole := two_poleSum (orientedPairs t)
  have hp : poleSum (orientedPairs t) ≤ d := by omega
  have hP : ∀ p ∈ orientedPairs t, p.1 ≤ W := by
    intro p h
    have h' := pairedLeftWeight_mem h
    omega
  have hv := (reverse_partial_coefficient_bounds R L ht I J hIJ).2
  have ht' : LowerBound R (T (-2*s)) (-2*s) := by
    simpa using lowerBound_monomial R 1 (-2*s) (-2*s) le_rfl
  have hq := lowerBound_mul R ht' (multiplier_lowerBound R (d-poleSum (orientedPairs t)))
  rw [actualTerm, reverse_matching_coefficient R L ht,
    coeffAt_scalar, commonTerm, if_pos hp, reverse_common_coefficient R ht, coeffAt_scalar]
  congr 1
  rw [weighted_product_factor R (orientedPairs t) (T 2 - 1)
    (fun p => p.1 + p.2 + 1) (fun p => reverseTail R 0 L p.1 p.2) d hp]
  unfold coeffAt
  simp only [← mul_assoc]
  exact reverse_products_constantTerm R L W (orientedPairs t) (by omega) hP
    _ _ _ _ hq hv (by omega)

def selector (s : ℤ) : LaurentPolynomial R →+ R where
  toFun p := coeffAt p s
  map_zero' := by simp [coeffAt]
  map_add' p q := by simp [coeffAt, mul_add]

lemma central_commutation (L W d : ℕ) (A B : List ℕ)
    (hdegree : 2*d = sourceEnergy A + sourceEnergy B)
    (hw : sourceEnergy A ≤ sourceEnergy B) (hW : sourceEnergy B = W)
    (I J : Finset ℕ) (hIJ : doubledEnergy I = doubledEnergy J)
    (he : doubledEnergy I = W) (hcut : 8*W+8 ≤ L)
    (s : ℤ) (hs : -(W:ℤ) ≤ s) (hs' : s ≤ (W:ℤ)+1) :
    coeffAt (productPolynomial R L d (A.map Sum.inl) (B.map Sum.inr) I J) s =
      ((-1 : ℤˣ) ^ (A.length * B.length)) •
        coeffAt (productPolynomial R L d (B.map Sum.inr) (A.map Sum.inl) I J) s := by
  have hf : selector R s (productPolynomial R L d (A.map Sum.inl) (B.map Sum.inr) I J) =
      selector R s (((Matching.terms (A.map Sum.inl) (B.map Sum.inr)).map
        fun t => commonTerm R L d t I J).sum) := by
    rw [productPolynomial_eq_sum, map_list_sum, map_list_sum, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    exact forward_cleared R L W d ht hdegree hw hW I J hIJ he hcut s hs hs'
  have hr : selector R s (productPolynomial R L d (B.map Sum.inr) (A.map Sum.inl) I J) =
      selector R s (((Matching.terms (B.map Sum.inr) (A.map Sum.inl)).map
        fun t => commonTerm R L d t I J).sum) := by
    rw [productPolynomial_eq_sum, map_list_sum, map_list_sum, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    exact reverse_cleared R L W d ht hdegree hw hW I J hIJ he hcut s hs hs'
  rw [common_sum_exchange, Units.smul_def, map_zsmul, ← hr] at hf
  exact hf

def parityUnit {L : ℕ} (A B : Index L) : R :=
  ((((-1 : ℤˣ) ^ (A.val.sort.length * B.val.sort.length) : ℤˣ) : ℤ) : R)

lemma central_matrix (L W d : ℕ) (A B I J : Index L)
    (hdegree : 2*d = doubledEnergy A.val + doubledEnergy B.val)
    (hw : doubledEnergy A.val ≤ W) (hW : doubledEnergy B.val = W)
    (hi : doubledEnergy I.val = W) (hj : doubledEnergy J.val = W)
    (hcut : 8*W+8 ≤ L) (j : Channel W) :
    coeffAt ((T 2 - 1)^d * (scaledMatrix R L A * constantMatrix R L B) I J) (offset j) =
      parityUnit R A B * coeffAt ((T 2 - 1)^d *
        (constantMatrix R L B * scaledMatrix R L A) I J) (offset j) := by
  have hj' := j.isLt
  have h := central_commutation R L W d A.val.sort B.val.sort
    (by simpa only [sourceEnergy_sort] using hdegree) (by rw [sourceEnergy_sort, sourceEnergy_sort]; omega)
    (by rw [sourceEnergy_sort, hW]) I.val J.val (hi.trans hj.symm) hi hcut
    (offset j) (by unfold offset; omega) (by unfold offset; omega)
  rw [forward_productPolynomial_matrix, reverse_productPolynomial_matrix] at h
  have hx : ∀ p : LaurentPolynomial R, coeffAt ((dualSign J.val : LaurentPolynomial R)*p) (offset j) =
      (dualSign J.val : R) * coeffAt p (offset j) := by
    intro p
    unfold coeffAt
    rw [mul_left_comm, show (dualSign J.val : LaurentPolynomial R) = C (dualSign J.val : R) by simp,
      constantTerm_C_mul]
  rw [hx, hx, Units.smul_def, zsmul_eq_mul] at h
  have e := congrArg (fun z : R => (dualSign J.val : R) * z) h
  have hs : (dualSign J.val : R) * (dualSign J.val : R) = 1 := by
    simpa only [Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ => (z : R)) (dualSign_mul_self J.val)
  rw [← mul_assoc, hs, one_mul, mul_left_comm, ← mul_assoc (dualSign J.val : R), hs, one_mul] at e
  exact e

end HC4
end

/- Part: Factor -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity LaurentPolynomial

variable (R : Type) [CommRing R] {L W : ℕ}
def rowMat (A I J : Index L) : R := matrix R L (Pi.single A 1) I J

def weight {L : ℕ} (I : Index L) : ℕ := doubledEnergy I.val

def fwd (A B I J : Index L) (d : ℕ) : LaurentPolynomial R :=
  (T 2 - 1)^d * (scaledMatrix R L A * constantMatrix R L B) I J

def rev (A B I J : Index L) (d : ℕ) : LaurentPolynomial R :=
  (T 2 - 1)^d * (constantMatrix R L B * scaledMatrix R L A) I J

def kernel (A I J : Index L) (d : ℕ) : LaurentPolynomial R :=
  (T 2 - 1)^d * scaledMatrix R L A I J

lemma kernelUpper (A I J : Index L) (d : ℕ) :
    UpperBound R (kernel R A I J d)
      ((2:ℤ)*d+(weight I-weight J-weight A)) := by
  unfold kernel weight
  rw [scaledMatrix_eq_monomial]
  exact upperBound_mul R (multiplier_upperBound R _) (upperBound_monomial R _ _ _ le_rfl)

lemma kernelLower (A I J : Index L) (d : ℕ) :
    LowerBound R (kernel R A I J d)
      ((weight I:ℤ)-weight J-weight A) := by
  unfold kernel weight
  rw [scaledMatrix_eq_monomial]
  simpa only [zero_add] using
    lowerBound_mul R (multiplier_lowerBound R d)
      (lowerBound_monomial R (matrix R L (Pi.single A 1) I J)
        ((doubledEnergy I.val:ℤ) - doubledEnergy J.val - doubledEnergy A.val) _ le_rfl)

lemma coeffAt_c (p : LaurentPolynomial R) (c : R) (s : ℤ) :
    coeffAt (C c * p) s = c * coeffAt p s := by
  unfold coeffAt
  rw [mul_left_comm, constantTerm_C_mul]

lemma fwd_eq (A B I J : Index L) (d : ℕ) (s : ℤ) :
    coeffAt (fwd R A B I J d) s =
      ∑ K, coeffAt (kernel R A I K d) s * rowMat R B K J := by
  change selector R s _ = _
  rw [fwd, Matrix.mul_apply, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [constantMatrix, mul_comm (scaledMatrix R L A I K), mul_left_comm]
  exact (coeffAt_c R _ _ _).trans (mul_comm _ _)

lemma rev_eq (A B I J : Index L) (d : ℕ) (s : ℤ) :
    coeffAt (rev R A B I J d) s =
      ∑ K, rowMat R B I K * coeffAt (kernel R A K J d) s := by
  change selector R s _ = _
  rw [rev, Matrix.mul_apply, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [constantMatrix, mul_left_comm]
  exact coeffAt_c R _ _ _

lemma cUpper (c : R) : UpperBound R (C c) 0 := by
  simpa only [T_zero,mul_one] using upperBound_monomial R c 0 0 le_rfl

lemma cLower (c : R) : LowerBound R (C c) 0 := by
  simpa only [T_zero,mul_one] using lowerBound_monomial R c 0 0 le_rfl

lemma fwdBound (A B I J : Index L) (d : ℕ) (hd : 2*d ≤ weight A + W) (hi : weight I = W) :
    UpperBound R (fwd R A B I J d) (2*W) := by
  rw [fwd, Matrix.mul_apply, Finset.mul_sum]
  refine upperBound_sum R _ _ _ fun K _ => ?_
  rw [← mul_assoc]
  exact upperBound_mono R (upperBound_mul R (kernelUpper R A I K d)
    (cUpper R (rowMat R B K J))) (by omega)

lemma revBound (A B I J : Index L) (d : ℕ) (ha : weight A ≤ W) (hj : weight J = W) :
    LowerBound R (rev R A B I J d) (-2*W) := by
  rw [rev, Matrix.mul_apply, Finset.mul_sum]
  refine lowerBound_sum R _ _ _ fun K _ => ?_
  rw [mul_left_comm]
  exact lowerBound_mono R (lowerBound_mul R (cLower R (rowMat R B I K))
    (kernelLower R A K J d)) (by omega)

def power (A : Index L) (W : ℕ) := (weight A + W)/2

def piece (A B I J : Index L) (j : Channel W) : R :=
  coeffAt (fwd R A B I J (power A W)) (offset j)

lemma piece_flip (A B I J : Index L) (j : Channel W)
    (ha : weight A ≤ W) (hpar : weight A % 2 = W % 2)
    (hb : weight B = W) (hi : weight I = W) (hj : weight J = W)
    (hcut : 8*W+8 ≤ L) :
    piece R A B I J j = parityUnit R A B *
      coeffAt (rev R A B I J (power A W)) (offset j) := by
  refine central_matrix R L W _ A B I J ?_ ha hb hi hj hcut j
  change 2 * power A W = weight A + weight B
  unfold power; omega

lemma piece_sum (A B I J : Index L) (hW : 0 < W)
    (ha : weight A ≤ W) (hpar : weight A % 2 = W % 2)
    (hb : weight B = W) (hi : weight I = W) (hj : weight J = W)
    (hcut : 8*W+8 ≤ L) :
    ∑ j : Channel W, piece R A B I J j =
      (if I = J then (1 : R) else 0) * rowMat R A ⟨∅, by simp⟩ B := by
  obtain ⟨d,hd⟩ : ∃ d, power A W = d+1 := ⟨power A W - 1, by unfold power; omega⟩
  have he : 2*d+2 = weight A + W := by unfold power at hd; omega
  have hf : (T 2 - 1) * fwd R A B I J d = fwd R A B I J (power A W) := by
    rw [hd, fwd, fwd, pow_succ', mul_assoc]
  have hr : (T 2 - 1) * rev R A B I J d = rev R A B I J (power A W) := by
    rw [hd, rev, rev, pow_succ', mul_assoc]
  have ht := telescope (fwd R A B I J d) (rev R A B I J d) W (parityUnit R A B)
    (fwdBound R A B I J d (by omega) hi) (revBound R A B I J d ha hj) (fun j => by
      rw [hf,hr]; exact piece_flip R A B I J j ha hpar hb hi hj hcut)
  rw [hf] at ht
  refine ht.trans ?_
  have hw := weighted_matrix_residue R L A B I J d
    (by rw [sourceEnergy_sort,sourceEnergy_sort]; change 2*d+2 = weight A + weight B; omega)
    (by rw [sourceEnergy_sort,sourceEnergy_sort]; change weight A ≤ weight B; omega)
    (hi.trans hj.symm) (by rw [sourceEnergy_sort]; change weight I + weight B ≤ 2*L; omega)
  rw [Units.smul_def, zsmul_eq_mul] at hw
  exact hw

abbrev Shell (L : ℕ) (e : ℤ) := {K : Index L // (weight K : ℤ) ≤ e}

def radius (j : Channel W) (f : Bool) : ℤ :=
  if f then 2 * (W:ℤ) - 2 * offset j else 2 * (W:ℤ) + 2 * offset j

def splitA (X : Index L) (j : Channel W) (I K : Index L) : R :=
  ∑ A, dualState R L X.val A * coeffAt (kernel R A I K (power A W)) (offset j)

def splitB (B : Index L) (K J : Index L) : R :=
  (dualSign B.val : R) * rowMat R B K J

def swapA (X : Index L) (j : Channel W) (J K : Index L) : R :=
  ∑ A, dualState R L X.val A * coeffAt (kernel R A K J (power A W)) (offset j)

def swapB (B : Index L) (I K : Index L) : R :=
  parityUnit R B B * splitB R B I K

def part (X B I J : Index L) (j : Channel W) : R :=
  ∑ A, dualState R L X.val A * piece R A B I J j * (dualSign B.val : R)

lemma sign_fixed (A B : Index L) (h : weight A % 2 = weight B % 2) :
    parityUnit R A B = parityUnit R B B := by
  have he (K : Index L) : weight K % 2 = K.val.sort.length % 2 := by
    rw [← sourceEnergy_mod_two, sourceEnergy_sort]; rfl
  rw [he, he] at h
  simp only [parityUnit, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [neg_one_pow_eq_pow_mod_two, Nat.mul_mod, h, ← Nat.mul_mod, ← neg_one_pow_eq_pow_mod_two]

lemma part_sum (X B I J : Index L) (hW : 0 < W) (hx : weight X = W)
    (hb : weight B = W) (hi : weight I = W) (hj : weight J = W)
    (hcut : 8*W+8 ≤ L) :
    ∑ j : Channel W, part R X B I J j =
      (if I = J then (1 : R) else 0) *
      ((dualSign B.val : R) * matrix R L (dualState R L X.val) ⟨∅, by simp⟩ B) := by
  unfold part
  rw [Finset.sum_comm, matrix_eq_sum_single]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hz : dualState R L X.val A = 0
  · simp [hz]
  obtain ⟨ha,hpar⟩ := dualState_supported R X A hz
  change weight A ≤ weight X at ha
  change weight A % 2 = weight X % 2 at hpar
  rw [hx] at ha hpar
  rw [← Finset.sum_mul, ← Finset.mul_sum, piece_sum R A B I J hW ha hpar hb hi hj hcut]
  unfold rowMat
  ring

lemma part_fwd (X B I J : Index L) (j : Channel W) (hi : weight I = W) :
    part R X B I J j =
      ∑ K : Shell L (radius j true), splitA R X j I K.val * splitB R B K.val J := by
  unfold part piece splitA splitB
  simp only [fwd_eq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  let f (K : Index L) := ∑ A, dualState R L X.val A *
    (coeffAt (kernel R A I K (power A W)) (offset j) * rowMat R B K J) * (dualSign B.val : R)
  let p (K : Index L) := (weight K : ℤ) ≤ radius j true
  have h := Fintype.sum_subtype_add_sum_subtype p f
  have hzero : ∑ K : {K // ¬p K}, f K.val = 0 := by
    refine Finset.sum_eq_zero fun K _ => ?_
    refine Finset.sum_eq_zero fun A _ => ?_
    have hk := K.property
    simp only [p, radius, if_true] at hk
    have hz := upper_vanish (kernelUpper R A I K.val (power A W)) (offset j)
      (by unfold power; omega)
    simp [hz]
  rw [hzero, add_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun K _ => ?_
  refine Finset.sum_congr rfl fun A _ => ?_
  ring

lemma part_rev (X B I J : Index L) (j : Channel W) (hx : weight X = W)
    (hb : weight B = W) (hi : weight I = W) (hj : weight J = W)
    (hcut : 8*W+8 ≤ L) :
    part R X B I J j =
      ∑ K : Shell L (radius j false), swapA R X j J K.val * swapB R B I K.val := by
  let f (K : Index L) := swapA R X j J K * swapB R B I K
  let p (K : Index L) := (weight K : ℤ) ≤ radius j false
  have h := Fintype.sum_subtype_add_sum_subtype p f
  have hzero : ∑ K : {K // ¬p K}, f K.val = 0 := by
    refine Finset.sum_eq_zero fun K _ => ?_
    have hk := K.property
    simp only [p, radius, Bool.false_eq_true, if_false] at hk
    suffices e : swapA R X j J K.val = 0 by simp [f,e]
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases hz : dualState R L X.val A = 0
    · simp [hz]
    have ha : weight A ≤ weight X := (dualState_supported R X A hz).1
    have hv := lower_vanish (kernelLower R A K.val J (power A W)) (offset j) (by omega)
    simp [hv]
  rw [hzero, add_zero] at h
  change part R X B I J j = ∑ K : {K // p K}, f K.val
  rw [h]
  unfold f part swapA swapB splitB
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Index L))) (t := Finset.univ)
    (f := fun K A => dualState R L X.val A * coeffAt (kernel R A K J (power A W)) (offset j) *
      (parityUnit R B B * ((dualSign B.val : R) * rowMat R B I K)))]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hz : dualState R L X.val A = 0
  · simp [hz]
  obtain ⟨ha,hpar⟩ := dualState_supported R X A hz
  change weight A ≤ weight X at ha
  change weight A % 2 = weight X % 2 at hpar
  rw [hx] at ha hpar
  rw [piece_flip R A B I J j ha hpar hb hi hj hcut, sign_fixed R A B (by rw [hb,hpar]), rev_eq]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun K _ => ?_
  ring

end HC4
end

/- Part: Cross -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity

variable (R : Type) [CommRing R] {W H L q d : ℕ}

lemma budget_ub (j : Channel W) (b : Bool) (hw : W ≤ 2*H) :
    budget H j b ≤ 4*H+2 := by
  cases b <;> simp only [budget, offset, Bool.false_eq_true, if_false, if_true] <;> omega

lemma budget_shell (j : Channel W) (b : Bool) (hw : W ≤ 2*H) :
    Fintype.card (Shell L (radius j b)) ≤ stateCount (budget H j b) := by
  let f : Shell L (radius j b) → ↥(fullCutoff (budget H j b)) := fun i => by
    refine ⟨i.val.val,mem_fullCutoff.mpr ?_⟩
    change weight i.val ≤ _
    have h := i.property
    cases b <;> simp only [radius,budget,Bool.false_eq_true, if_false, if_true] at * <;> omega
  have hi : Function.Injective f := fun x y e =>
    Subtype.ext (Subtype.ext (congrArg (fun i : ↥(fullCutoff (budget H j b)) => i.val) e))
  simpa [stateCount] using Fintype.card_le_of_injective f hi

lemma budget_sum (js : Fin d → Channel W) (hw : W ≤ 2*H) :
    ∑ i, budget H (js i) (direct js) ≤ d*(2*H+1) := by
  have hb (i : Fin d) : 0 ≤ (2:ℤ)*H+1 + if direct js then -offset (js i) else offset (js i) := by
    unfold offset
    split <;> omega
  suffices he : (∑ i, (budget H (js i) (direct js) : ℤ)) ≤ (d:ℤ)*(2*H+1) by
    exact_mod_cast he
  simp only [budget,Int.toNat_of_nonneg (hb _),Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_add]
  apply add_le_of_nonpos_right
  by_cases hp : (0:ℤ) ≤ ∑ i, offset (js i)
  · simp [direct,hp]
  · simpa [direct,hp] using le_of_not_ge hp

structure Cross (q H W : ℕ) where
  small : W ≤ 2*H
  D : Channel W → Fin q → Fin q → Fin q → Fin q → R
  A : ∀ (j : Channel W) (b : Bool), Fin q → Fin q → Fin (stateCount (budget H j b)) → R
  B : ∀ (j : Channel W) (b : Bool), Fin q → Fin q → Fin (stateCount (budget H j b)) → R
  identity : ∀ a b c d, ∑ j, D j a b c d = (if a=c then 1 else 0) * (if b=d then 1 else 0)
  factor : ∀ j e a b c d, D j a b c d =
    ∑ k, A j e a (if e then b else d) k * B j e c (if e then d else b) k

lemma pad_factor {α β : Type} [Fintype α] [Fintype β] (e : α ↪ β) (a b : α → R) :
    ∑ i, a i * b i = ∑ j, Function.extend e a 0 j * Function.extend e b 0 j := by
  apply Fintype.sum_of_injective e e.injective
  · intro j hj
    rw [Function.extend_apply' a _ _ hj]
    exact zero_mul _
  · intro i
    rw [e.injective.extend_apply, e.injective.extend_apply]

theorem crossing_exists (hH : 0 < H) (hcap : 2*H*q ≤ stateCount H - 1) :
    ∃ W, Nonempty (Cross R q H W) := by
  let L := 16*H+8
  obtain ⟨W,X,hw,hb,hx,hwx,hd⟩ := exists_dual_family R H L q hH (by unfold L; omega) hcap
  have he : ∀ (j : Channel W) (e : Bool),
      Nonempty (Shell L (radius j e) ↪ Fin (stateCount (budget H j e))) := by
    intro j e
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact budget_shell j e hb
  let emb := fun j e => Classical.choice (he j e)
  let F (j : Channel W) (e : Bool) (a b : Fin q) (k : Shell L (radius j e)) :=
    if e then splitA R (X a) j (X b) k.val else swapA R (X a) j (X b) k.val
  let G (j : Channel W) (e : Bool) (c d : Fin q) (k : Shell L (radius j e)) :=
    if e then splitB R (X c) k.val (X d) else swapB R (X c) (X d) k.val
  have hcut : 8*W+8 ≤ L := by unfold L; omega
  refine ⟨W,⟨⟨hb,(fun j a b c d => part R (X a) (X c) (X b) (X d) j),
    fun j e a b => Function.extend (emb j e) (F j e a b) 0,
    fun j e c d => Function.extend (emb j e) (G j e c d) 0, ?_, ?_⟩⟩⟩
  · intro a b c d
    rw [part_sum R _ _ _ _ hw (hwx _) (hwx _) (hwx _) (hwx _) hcut, hd, mul_comm]
    simp only [hx.eq_iff]
  · intro j e a b c d
    rw [← pad_factor]
    cases e
    · exact part_rev R _ _ _ _ j (hwx _) (hwx _) (hwx _) (hwx _) hcut
    · exact part_fwd R _ _ _ _ j (hwx _)

abbrev Keys (H : ℕ) (js : Fin d → Channel W) := ∀ i, Fin (stateCount (budget H (js i) (direct js)))

variable {R} (f : Cross R q H W)

def Cross.left (js : Fin d → Channel W) (a b : Words q d) (k : Keys H js) :=
  ∏ i, f.A (js i) (direct js) (a i) (b i) (k i)

def Cross.right (js : Fin d → Channel W) (c d' : Words q d) (k : Keys H js) :=
  ∏ i, f.B (js i) (direct js) (c i) (d' i) (k i)

theorem Cross.tensorize (a b c v : Words q d) :
    (if a=c then (1:R) else 0) * (if b=v then 1 else 0) =
      ∑ js : Fin d → Channel W, ∑ k : Keys H js,
          f.left js a (if direct js then b else v) k *
          f.right js c (if direct js then v else b) k := by
  have he : (∏ i, ∑ j, f.D j (a i) (b i) (c i) (v i)) =
    (if a=c then (1:R) else 0) * (if b=v then 1 else 0) := by
    simp only [f.identity, Finset.prod_mul_distrib, Finset.prod_ite_zero,
      Finset.mem_univ, forall_const, Finset.prod_const_one, ← funext_iff]
  rw [← he, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun js _ => ?_
  unfold Cross.left Cross.right
  simp_rw [f.factor _ (direct js), ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  simp only [ite_apply]

end HC4
end

/- Part: Balance -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
variable {W H b m q d : ℕ}

variable {M : Type} [Fintype M] [DecidableEq M]

private lemma adjust_sum (u : M) (f g : M → ℕ) (h : ∀ i, i ≠ u → f i = g i) :
    (∑ i, f i) + g u = (∑ i, g i) + f u := by
  have he : ∀ i, f i + (if i = u then g u else 0) =
      g i + (if i = u then f u else 0) := by
    intro i
    by_cases hi : i=u
    · simp [hi,add_comm]
    · simp [hi,h i hi]
  have hh := congrArg (fun l : M → ℕ => ∑ i, l i) (funext he)
  simpa [Finset.sum_add_distrib] using hh

private lemma adjust_pair (u v : M) (hu : u ≠ v) (f g : M → ℕ)
    (h : ∀ i, i ≠ u → i ≠ v → f i = g i) :
    (∑ i, f i) + g u + g v = (∑ i, g i) + f u + f v := by
  have he : ∀ i, f i + (if i = u then g u else 0) + (if i = v then g v else 0) =
      g i + (if i = u then f u else 0) + (if i = v then f v else 0) := by
    intro i
    by_cases hi : i=u
    · simp [hi,hu,add_comm]
    by_cases hj : i=v
    · simp [hj,Ne.symm hu,add_comm]
    · simp [hi,hj,h i hi hj]
  have hh := congrArg (fun l : M → ℕ => ∑ i, l i) (funext he)
  simpa [Finset.sum_add_distrib] using hh

def load (w : Fin d → ℕ) (p : M × Fin b ≃ Fin d) (u : M) :=
  ∑ j, w (p (u,j))

lemma balance {U N : ℕ} (p₀ : M × Fin b ≃ Fin d) (w : Fin d → ℕ)
    (hw : ∀ i, w i ≤ U) (hs : ∑ i, w i ≤ Fintype.card M * N) :
    ∃ p : M × Fin b ≃ Fin d, ∀ u, load w p u ≤ N + U := by
  let : Fintype (M × Fin b ≃ Fin d) := Fintype.ofFinite _
  let cost := fun p : M × Fin b ≃ Fin d => ∑ i, (load w p i)^2
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ cost ⟨p₀,mem_univ _⟩
  refine ⟨p, fun u => ?_⟩
  by_contra! hu
  obtain ⟨v,hv⟩ : ∃ v, load w p v ≤ N := by
    by_contra! h
    have htot := Finset.sum_lt_sum_of_nonempty
        (s:=(Finset.univ : Finset M)) ⟨u,mem_univ _⟩ (fun i _ => h i)
    simp only [load, Finset.sum_const,Finset.card_univ,smul_eq_mul] at htot
    rw [← Fintype.sum_prod_type (fun ij => w (p ij)),p.sum_comp] at htot
    exact not_lt.mpr hs htot
  have huv : u ≠ v := by intro e; subst v; omega
  obtain ⟨j,hj⟩ : ∃ j, w (p (v,j)) < w (p (u,j)) := by
    by_contra! h
    exact not_le.mpr (show load w p v < load w p u by omega)
      (Finset.sum_le_sum (fun i _ => h i))
  let p' := (Equiv.swap (u,j) (v,j)).trans p
  have hu' : load w p' u + w (p (u,j)) = load w p u + w (p (v,j)) := by
    have he := adjust_sum j (fun i => w (p' (u,i))) (fun i => w (p (u,i)))
      (fun i hi => by simp [p',Equiv.swap_apply_of_ne_of_ne,hi])
    simpa [load,p',Equiv.swap_apply_left] using he
  have hv' : load w p' v + w (p (v,j)) = load w p v + w (p (u,j)) := by
    have he := adjust_sum j (fun i => w (p' (v,i))) (fun i => w (p (v,i)))
      (fun i hi => by simp [p',Equiv.swap_apply_of_ne_of_ne,hi])
    simpa [load,p',Equiv.swap_apply_right] using he
  have he := adjust_pair u v huv (fun i => (load w p' i)^2) (fun i => (load w p i)^2)
    (fun i hi hj' => by
      have he : ∀ k, p' (i,k) = p (i,k) := fun k => by
        simp [p',Equiv.swap_apply_of_ne_of_ne,hi,hj']
      simp only [load,he])
  change cost p' + (load w p u)^2 + (load w p v)^2 =
    cost p + (load w p' u)^2 + (load w p' v)^2 at he
  let t := w (p (u,j)) - w (p (v,j))
  have hub := hw (p (u,j))
  have t0 : 0 < t := by unfold t; omega
  have ut : load w p u = load w p' u + t := by unfold t; omega
  have vt : load w p' v = load w p v + t := by unfold t; omega
  have ul : load w p v < load w p' u := by unfold t at *; omega
  rw [ut,vt] at he
  nlinarith only [he,hp p' (mem_univ _), Nat.mul_lt_mul_of_pos_right ul t0]

def good (H : ℕ) (s : Block b W) (e : Bool) : Prop :=
  ∑ i, budget H (s i) e ≤ b*(2*H+2)

lemma balanced (p₀ : M × Fin b ≃ Fin d) (js : Fin d → Channel W)
    (hw : W ≤ 2*H) (hb : 4*H+2 ≤ b) :
    ∃ p : M × Fin b ≃ Fin d, ∀ u, good H (fun j => js (p (u,j))) (direct js) := by
  have hc : d = Fintype.card M*b := by
    simpa using (Fintype.card_congr p₀).symm
  obtain ⟨p,hp⟩ := balance (N:=b*(2*H+1)) p₀ (fun i => budget H (js i) (direct js))
    (fun i => budget_ub _ _ hw)
    ((budget_sum js hw).trans (by rw [hc,Nat.mul_assoc]))
  exact ⟨p, fun i => (hp i).trans (by nlinarith)⟩

end HC4
end

/- Part: Sizes -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity Filter Topology Real
variable {W H b m q d N : ℕ}

lemma stateCount_pos (H : ℕ) : 0 < stateCount H := by
  apply Finset.card_pos.mpr
  exact ⟨∅,by simp [mem_fullCutoff,doubledEnergy]⟩

def D₀ : ℝ := 2 * √fermionIntegral
lemma D₀_pos : 0 < D₀ := mul_pos (by norm_num) (sqrt_pos.mpr fermionIntegral_pos)

theorem count_ub :
    ∃ D : ℝ, ∀ t : ℕ, log (stateCount t) ≤ D + 1.0000001 * D₀ * √(t:ℝ) := by
  have hpos := D₀_pos
  obtain ⟨n,hn⟩ := eventually_atTop.mp <| fullCutoff_log_tendsto.eventually
    (gt_mem_nhds (show D₀ < 1.0000001 * D₀ by linarith))
  refine ⟨log (stateCount (n+1)), fun t => ?_⟩
  by_cases ht : t ≤ n+1
  · refine (Real.log_le_log ?_ ?_).trans (le_add_of_nonneg_right (by positivity))
    · exact_mod_cast stateCount_pos t
    · exact_mod_cast stateCount_mono ht
  · have h : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
    have h' := (div_lt_iff₀ (sqrt_pos.mpr h)).mp (hn t (by omega))
    exact h'.le.trans <| le_add_of_nonneg_left (log_nonneg (by exact_mod_cast stateCount_pos (n+1)))

lemma side_gt (hN : 2 ≤ N) : 1 < side N := by unfold side; nlinarith
lemma seed_gt (hN : 2 ≤ N) : 1 < seed N := by
  unfold seed
  have : 4 ≤ N^2 := by nlinarith
  omega

structure Params (H N : ℕ) : Prop where
  hH : 0 < H
  hN : 2 ≤ N
  cap : 2*H*side N ≤ stateCount H - 1
  cheap : log (4*(4*(H:ℝ)+2)) ≤ 0.000001 * log (side N)
  reach : 0.999999*log (side N) ≤ log (seed N)
  count : ∀ (b : ℕ) (f : Fin b → ℕ), ∑ i, f i ≤ b*(2*H+2) →
    (∑ i, log (stateCount (f i))) ≤ 1.41422*(b:ℝ)*log (side N)

lemma sum_sqrt_bound (hH : 10000000 ≤ H) (f : Fin b → ℕ)
    (hs : ∑ i, f i ≤ b*(2*H+2)) :
    (∑ i, √(f i : ℝ)) ≤ (b:ℝ)*1.414214*√(H:ℝ) := by
  have hx := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => √(f i:ℝ)) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sq_sqrt (Nat.cast_nonneg _)] at hx
  have hb : ∑ i, (f i:ℝ) ≤ (b:ℝ)*(2*(H:ℝ)+2) := by exact_mod_cast hs
  have h₁ : (2*(H:ℝ)+2) ≤ 1.414214^2*(H:ℝ) := by
    have hh : 10000000 ≤ (H:ℝ) := by exact_mod_cast hH
    linarith
  have h₂ := hb.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
  refine hx.trans ((mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg b)).trans ?_)
  exact le_of_eq (by ring)

lemma moderate {D : ℝ} (hD : ∀ t : ℕ, log (stateCount t) ≤ D + 1.0000001 * D₀ * √(t:ℝ))
    (hH : 10000000 ≤ H) (hsmall : D ≤ 0.0000001*D₀*√(H:ℝ))
    (hLo : 0.9999994*D₀*√(H:ℝ) ≤ log (side N))
    (b : ℕ) (f : Fin b → ℕ) (hs : ∑ i, f i ≤ b*(2*H+2)) :
    (∑ i, log (stateCount (f i))) ≤ 1.41422*(b:ℝ)*log (side N) := by
  have hc := D₀_pos
  refine (Finset.sum_le_sum (s:=univ) (fun i _ => hD (f i))).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg b))
    (mul_le_mul_of_nonneg_left (sum_sqrt_bound hH f hs) (by positivity))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hLo (show 0 ≤ 1.41422*(b:ℝ) by positivity))
  linarith only [show 0 ≤ (b:ℝ)*D₀*√(H:ℝ) by positivity]

lemma choose_side (x : ℝ) (hx : 0 < x) :
    ∃ N : ℕ, 2 ≤ N ∧ 2*x ≤ log (side N) ∧ log (side N) ≤ 2*x+log 36 ∧
      log (side N) ≤ log 36 + log (seed N) := by
  let N := ⌈exp x⌉₊
  have h₁ : exp x ≤ (N:ℝ) := Nat.le_ceil _
  have he : 1 < exp x := Real.one_lt_exp_iff.mpr hx
  have hN : 2 ≤ N := by exact_mod_cast (show (1:ℝ) < N from he.trans_le h₁)
  have h₂ : (N:ℝ) ≤ 2*exp x := by
    have ht : (N:ℝ) < exp x + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    linarith
  have hs : 0 < (side N : ℝ) := by exact_mod_cast (show 0 < side N by have := side_gt hN; omega)
  refine ⟨N,hN,?_,?_,?_⟩
  · rw [← log_exp (2*x),two_mul, Real.exp_add]
    apply Real.log_le_log (by positivity)
    unfold side; push_cast
    nlinarith
  · rw [← log_exp (2*x), ← Real.log_mul (by positivity) (by norm_num), two_mul, Real.exp_add]
    apply Real.log_le_log hs
    unfold side; push_cast
    nlinarith [sq_le_sq₀ (show 0 ≤ (N:ℝ) by positivity) (show 0 ≤ 2*exp x by positivity) |>.mpr h₂]
  · have hseed : 0 < (seed N:ℝ) := by exact_mod_cast (show 0 < seed N by have := seed_gt hN; omega)
    rw [← Real.log_mul (by norm_num) hseed.ne']
    apply Real.log_le_log hs
    have hh : N^2 ≤ 4 * seed N := by
      unfold seed
      have : 4 ≤ N^2 := by nlinarith
      omega
    exact_mod_cast (show side N ≤ 36 * seed N by unfold side; nlinarith)

lemma choose_cutoff (D : ℝ) :
    ∃ H : ℕ, 10000000 ≤ H ∧ D ≤ 0.0000001*D₀*√(H:ℝ) ∧
      log (72*(H:ℝ)) ≤ 0.0000001*D₀*√(H:ℝ) ∧ 0.9999997*D₀*√(H:ℝ) < log (stateCount H) := by
  have hp := D₀_pos
  have h₀ : Tendsto (fun h : ℕ => √(h:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun h : ℕ => 0.00000005*D₀*√(h:ℝ)) atTop atTop :=
    h₀.const_mul_atTop (by positivity)
  have h₂ : Tendsto (fun h : ℕ => log (h:ℝ)/√(h:ℝ)) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      ((isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  suffices ∀ᶠ H : ℕ in atTop, 10000000 ≤ H ∧ D ≤ 0.0000001*D₀*√(H:ℝ) ∧
      log (72*(H:ℝ)) ≤ 0.0000001*D₀*√(H:ℝ) ∧ 0.9999997*D₀*√(H:ℝ) < log (stateCount H) from this.exists
  filter_upwards [eventually_ge_atTop 10000000,h₁.eventually (eventually_ge_atTop D),
    h₁.eventually (eventually_ge_atTop (log 72)),h₂.eventually (gt_mem_nhds
      (by positivity : 0 < 0.00000005*D₀)),fullCutoff_log_tendsto.eventually
      (lt_mem_nhds (show 0.9999997*D₀ < D₀ by linarith))] with H hH hl hl' hr hc
  have hh : 0 < (H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hs := sqrt_pos.mpr hh
  have hu : log H < 0.00000005*D₀*√(H:ℝ) := (div_lt_iff₀ hs).mp hr
  refine ⟨hH,?_,?_,(lt_div_iff₀ hs).mp hc⟩
  · linarith only [hl,show 0 < D₀*√(H:ℝ) by positivity]
  · rw [Real.log_mul (by norm_num) hh.ne']
    linarith only [hu,hl']

theorem params_exist : ∃ H N : ℕ, Params H N := by
  obtain ⟨D,hD⟩ := count_ub
  obtain ⟨H,hH,hsmall,hl,hg⟩ := choose_cutoff D
  have hp := D₀_pos
  have H₁ : 0 < H := by omega
  have Hr : 1 ≤ (H:ℝ) := by exact_mod_cast H₁
  have Hpos : 0 < (H:ℝ) := by positivity
  have ht : 0 < D₀*√(H:ℝ) := by positivity
  obtain ⟨N,hN,hlo,hhi,hreach⟩ := choose_side (0.4999997 * D₀ * √(H:ℝ)) (by positivity)
  have hlo' : 0.9999994 * D₀ * √(H:ℝ) ≤ log (side N) := by linarith only [hlo]
  have small : log (72*(H:ℝ)) ≤ 0.000001 * log (side N) := by linarith only [hlo',ht,hl]
  refine ⟨H,N,H₁,hN,?_,?_,?_,moderate hD hH hsmall hlo'⟩
  · have han : log (2*(H:ℝ)) + log 36 = log (72*(H:ℝ)) := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      ring_nf
    have hn : 0 < (side N:ℝ) := by exact_mod_cast (show 0 < side N by have := side_gt hN; omega)
    have hc : log (2*(H:ℝ)*side N) < log (stateCount H) := by
      rw [Real.log_mul (by positivity) hn.ne']
      linarith only [han,hl,hg,hhi,ht]
    have hz : 2*H*side N < stateCount H := by
      exact_mod_cast (Real.log_lt_log_iff (by positivity) (by exact_mod_cast stateCount_pos H)).mp hc
    omega
  · exact (Real.log_le_log (by positivity) (by linarith : 4*(4*(H:ℝ)+2) ≤ 72*(H:ℝ))).trans small
  · have hh := (Real.log_le_log (by norm_num : (0:ℝ) < 36) (by linarith : 36 ≤ 72*(H:ℝ))).trans small
    linarith only [hh,hreach]

end HC4
end

/- Part: Fused -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity Real
variable {H W N b q r : ℕ} {K : Type} [CommRing K]
abbrev BK (H : ℕ) (s : Block b W) (e : Bool) :=
    ∀ i, Fin (stateCount (budget H (s i) e))

lemma block_card (pa : Params H N) (s : Block b W) (e : Bool) (hg : good H s e) :
    0 < Fintype.card (BK H s e) ∧
    log (Fintype.card (BK H s e)) ≤ 1.41422*(b:ℝ)*log (side N) := by
  have hn : ∀ t : ℕ, (stateCount t:ℝ) ≠ 0 := fun t => by exact_mod_cast (stateCount_pos t).ne'
  simp only [BK,Fintype.card_pi,Fintype.card_fin,Nat.cast_prod]
  refine ⟨Finset.prod_pos (fun i _ => stateCount_pos _),?_⟩
  rw [Real.log_prod (fun i _ => hn _)]
  exact pa.count _ _ hg

def base (q W b : ℕ) := 4 * (channels W)^b * q^b

abbrev WiredSource (K : Type) (q W b r : ℕ) :=
    Tag b W → Words q b → Words q b → Fin r → K

def Splits (f : Cross K q H W) (T : WiredSource K q W b r) : Prop :=
  ∀ (s : Block b W) (e : Bool), good H s e → ∀ a u c v : Words q b,
    (∏ i, f.D (s i) (a i) (u i) (c i) (v i)) =
      ∑ k, T (s,e,true) a (if e then u else v) k *
          T (s,e,false) c (if e then v else u) k

lemma fuse (pa : Params H N) (b : ℕ) (f : Cross K (side N) H W) :
    ∃ r : ℕ, 0 < r ∧ log (r:ℝ) ≤ 1.41422*(b:ℝ)*log (side N) ∧
      ∃ T : WiredSource K (side N) W b r, Splits f T := by
  let P := 1.41422*(b:ℝ)*log (side N)
  have hp : 0 < log (side N) := log_pos (by exact_mod_cast side_gt pa.hN)
  have hpp : 0 ≤ P := by unfold P; positivity
  let r := ⌊exp P⌋₊
  have hr : 1 ≤ r := Nat.le_floor (by simpa using (one_le_exp_iff.mpr hpp))
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0<r from hr)
  refine ⟨r,hr, (Real.log_le_log hr' (Nat.floor_le (exp_pos _).le)).trans (log_exp P).le, ?_⟩
  have exists_emb : ∀ (s : Block b W) (e : Bool), good H s e →
      Nonempty (BK H s e ↪ Fin r) := by
    intro s e hg
    obtain ⟨h1,h2⟩ := block_card pa s e hg
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    apply Nat.le_floor
    exact (Real.log_le_log_iff (by exact_mod_cast h1) (exp_pos P)).mp (h2.trans (log_exp P).symm.le)
  let pick := fun s e hg => Classical.choice (exists_emb s e hg)
  let T : WiredSource K (side N) W b r := fun t a u =>
    if hg : good H t.1 t.2.1 then
      Function.extend (pick t.1 t.2.1 hg)
        (fun k => ∏ i, (if t.2.2 then f.A else f.B) (t.1 i) t.2.1 (a i) (u i) (k i)) 0
    else 0
  refine ⟨T,?_⟩
  intro s e hg a u c v
  simp only [T,dif_pos hg,if_true,Bool.false_eq_true, if_false]
  rw [← pad_factor]
  simp_rw [f.factor _ e, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  simp only [ite_apply]

lemma chan_card (W : ℕ) : Fintype.card (Channel W) = channels W := Fintype.card_fin _

lemma q_le_base (q W b : ℕ) : q^b ≤ base q W b := by
  unfold base channels
  exact Nat.le_mul_of_pos_left _ (by positivity)

lemma base_gt (hq : 1 < q) (hb : 0 < b) (W : ℕ) : 1 < base q W b :=
  lt_of_lt_of_le (one_lt_pow₀ hq hb.ne') (q_le_base _ _ _)

lemma card_words (q b : ℕ) : Fintype.card (Words q b) = q^b := by
  simp [Words,Fintype.card_fun]

lemma card_tag (W q b : ℕ) :
    Fintype.card (Tag b W × Words q b) = base q W b := by
  simp only [Tag,Block,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,
    chan_card,Fintype.card_fin,card_words,base,channels]
  ring

lemma base_log (pa : Params H N) (hb : 0 < b) (W : ℕ) (hw : W ≤ 2*H) :
    log ((channels W : ℕ) : ℝ) ≤ 0.000001 * log (side N) ∧
    log (base (side N) W b) ≤ 1.000001*(b:ℝ)*log (side N) := by
  have hc : 0 < channels W := by unfold channels; omega
  have hq : 0 < side N := by have := side_gt pa.hN; omega
  have h₄ : 4*(channels W:ℝ) ≤ 4*(4*(H:ℝ)+2) := by
    exact_mod_cast (show 4*channels W ≤ 4*(4*H+2) by unfold channels; omega)
  have hm := (Real.log_le_log (by positivity) h₄).trans pa.cheap
  rw [log_mul (by norm_num) (by positivity)] at hm
  have hl : 0 ≤ log (4:ℝ) := log_nonneg (by norm_num)
  refine ⟨by linarith,?_⟩
  unfold base
  push_cast
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow, log_pow]
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg b),mul_le_mul_of_nonneg_right hb' hl]

lemma r_bound (hq : 1 < q) (hr : 0 < r)
    (hr' : log (r:ℝ) ≤ 1.41422*(b:ℝ)*log (q:ℝ)) (W : ℕ) :
    logb 2 (r:ℝ) ≤ 1.41422 * logb 2 (base q W b) ∧
    r^10000 ≤ base q W b ^ 17307 := by
  have hq' : 0 < q := by omega
  have hbp := (show 0 < q^b by positivity).trans_le (q_le_base q W b)
  have hl : log (r:ℝ) ≤ 1.41422 * log (base q W b) := by
    have h := Real.log_le_log (by positivity : 0 < ((q:ℝ)^b))
      (show (q:ℝ)^b ≤ (base q W b:ℝ) by exact_mod_cast q_le_base q W b)
    rw [log_pow] at h
    linarith
  constructor
  · unfold Real.logb
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hl (log_nonneg (by norm_num))
  · have hb : 0 ≤ log (base q W b) := log_nonneg (by exact_mod_cast hbp)
    suffices (r:ℝ)^10000 ≤ (base q W b:ℝ) ^ 17307 from by exact_mod_cast this
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_pow]
    push_cast
    linarith

end HC4
end

/- Part: Price -/
/-!
A rational certificate for the three-site spectral optimization.  The points
are A,B,C, with distances x=AB, y=AC, z=BC. The first test for the format
price puts the extra vertex at C. The second puts it at 817/2000 of the
segment from midpoint AB to C. The numbers below are exact rationals.
-/

noncomputable section
namespace HC4
set_option maxHeartbeats 600000

def envelope (x t : ℝ) : ℝ :=
  x + 1 + t + 0.341 * x^2 + 0.47101 * ((1+t)^2/2) + 0.74761

lemma envelope_bound (x t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (he : x = 1 - t^2) : envelope x t ≤ 3.7305 := by
  subst x
  have hb : t^2 ≤ 1 := by nlinarith
  have hr : 0.341 * (t^2 + 2 * 0.622 * t + 3 * 0.622^2)
      - 1 - 2 * 0.341 + 0.47101/2 ≤ (-0.25 : ℝ) := by linarith
  have hh := mul_le_mul_of_nonneg_right hr (sq_nonneg (t - 0.622))
  unfold envelope
  nlinarith only [hh, sq_nonneg (t - 0.6216)]

lemma off_axis (t u v x : ℝ) (ht : 1/3 ≤ t) (hu : u ≤ t) (hx : x ≤ 1)
    (hp : t^2 * v^2 ≤ x*(t^2-u^2)) (hu' : -t ≤ u) :
    v^2 ≤ 6*(t-u) := by
  have ht' : 0 < t := by linarith
  have htu : 0 ≤ t^2-u^2 := by nlinarith
  have hv : t^2 * v^2 ≤ t^2-u^2 :=
    hp.trans (mul_le_of_le_one_left htu hx)
  have hv' : t * v^2 ≤ 2*(t-u) := by
    apply le_of_mul_le_mul_left _ ht'
    nlinarith [sq_nonneg (t-u)]
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg v)]

lemma median_bound (x y z a b c h : ℝ)
    (hs : (a+b)^2 ≤ x^2 + 4*0.4085*((y^2+z^2)/2 - x^2/4) - 4*0.4085*(1-0.4085)*h^2)
    (hc : c ≤ (1-0.4085)*h)
    (hh : h^2 ≤ (y^2+z^2)/2 - x^2/4) :
    a + b + 1.41422*c ≤ 0.341*x^2 + 0.47101*(y^2 + z^2) + 0.74761 := by
  have h1 : a+b ≤ 0.5765 * (x^2 + 4*0.4085*((y^2+z^2)/2 - x^2/4) - 4*0.4085*(1-0.4085)*h^2) + 1/(4*0.5765) := by
    nlinarith only [hs, sq_nonneg (2*0.5765*(a+b) - 1)]
  have h2 : 1.41422*c ≤ 0.5572*h^2 + (1.41422*(1-0.4085))^2/(4*0.5572) := by
    nlinarith only [hc, sq_nonneg (2*0.5572*h - 1.41422*(1-0.4085))]
  linarith only [h1, h2, hh, sq_nonneg x, sq_nonneg y, sq_nonneg z]

theorem three_site_bound (x y z V : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hy1 : y ≤ 1) (hz1 : z ≤ 1)
    (hp : (1-x)*(y-z)^2 ≤ x*((1-x)-(y+z-1)^2))
    (hC : V ≤ y+z)
    (hM : ∃ a b c h : ℝ, (a+b)^2 ≤ x^2 + 4*0.4085*((y^2+z^2)/2 - x^2/4) - 4*0.4085*(1-0.4085)*h^2 ∧
      c ≤ (1-0.4085)*h ∧ h^2 ≤ (y^2+z^2)/2 - x^2/4 ∧ V ≤ a+b+1.41422*c) :
    x+y+z+V ≤ 3.7305 := by
  let t := Real.sqrt (1-x)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = 1-x := Real.sq_sqrt (by linarith)
  have ht1 : t ≤ 1 := by nlinarith
  have hu2 : (y+z-1)^2 ≤ t^2 := by
    rcases hx0.eq_or_lt with h|h
    · have h1 : -1 ≤ y+z-1 := by linarith
      have h2 : y+z-1 ≤ 1 := by linarith
      nlinarith only [h, ht2, mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
    · rw [ht2]
      apply sub_nonneg.mp
      exact nonneg_of_mul_nonneg_right
        ((mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)).trans hp) h
  have hu : y+z-1 ≤ t := by nlinarith
  have hu' : -t ≤ y+z-1 := by nlinarith
  by_cases ht3 : 1/3 ≤ t
  · obtain ⟨a,b,c,h,hs,hc,hh,hV⟩ := hM
    have hv := off_axis t (y+z-1) (y-z) x ht3 hu hx (by rw [ht2]; exact hp) hu'
    have hm := median_bound x y z a b c h hs hc hh
    have he := envelope_bound x t ht ht1 (by linarith)
    unfold envelope at he
    by_cases hu0 : y+z ≤ 1
    · linarith
    have hs' : (y+z)^2 + 2*(1+t-(y+z)) ≤ (1+t)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ t+y+z-1 by linarith) (show 0 ≤ 1+t-(y+z) by linarith)]
    nlinarith only [hv, hs', hu, hm, hV, he]
  · nlinarith

end HC4
end

/- Part: Geo -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open SiteTensor

open Filter Topology
def Cop (x y z : ℝ) : Prop := ∀ A B C : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ C →
    4*(A*B*x+A*C*y+B*C*z) ≤ (A+B+C)^2

def NCop (x y z : ℝ) : Prop := ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C →
    4*((A:ℝ)*B*x+A*C*y+B*C*z) ≤ ((A:ℝ)+B+C)^2

def approx (a : ℝ) (n : ℕ) := ((⌊a*n⌋₊+1 : ℕ):ℝ) / n

lemma approx_lim {a : ℝ} (ha : 0 ≤ a) : Tendsto (approx a) atTop (𝓝 a) := by
  have hv : Tendsto (fun n : ℕ => a + 1/(n:ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).add tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    simp only [approx, Nat.cast_add, Nat.cast_one]
    exact (le_div_iff₀ hp).mpr (Nat.lt_floor_add_one _).le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    simp only [approx, Nat.cast_add, Nat.cast_one]
    rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    exact add_le_add_left (Nat.floor_le (mul_nonneg ha hp.le)) _

lemma NCop.toCop {x y z : ℝ} (h : NCop x y z) : Cop x y z := by
  intro a b c ha hb hc
  have A := approx_lim ha
  have B := approx_lim hb
  have C := approx_lim hc
  apply le_of_tendsto_of_tendsto
    (((((A.mul B).mul_const x).add ((A.mul C).mul_const y)).add ((B.mul C).mul_const z)).const_mul 4)
    (((A.add B).add C).pow 2)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht := h (⌊a*n⌋₊+1) (⌊b*n⌋₊+1) (⌊c*n⌋₊+1) (by omega) (by omega) (by omega)
  simp only [approx]
  field_simp
  simp only [mul_comm] at ht ⊢
  linarith only [ht]

lemma Cop.ellipse {x y z : ℝ} (hp : Cop x y z)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : y ≤ x+z) (hxz : z ≤ x+y) (hu : 1 ≤ y+z) :
    (1-x)*(y-z)^2 ≤ x*((1-x)-(y+z-1)^2) := by
  have hx1 : x ≤ 1 := by linarith [hp 1 1 0 (by norm_num) (by norm_num) (by norm_num)]
  have hy1 : y ≤ 1 := by linarith [hp 1 0 1 (by norm_num) (by norm_num) (by norm_num)]
  have hz1 : z ≤ 1 := by linarith [hp 0 1 1 (by norm_num) (by norm_num) (by norm_num)]
  by_cases hs : y+z ≤ 2-x
  · have hf : (y-z)^2 ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hxz)]
    have hg : (y+z-1)^2 ≤ (1-x)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith only [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hx1),mul_le_mul_of_nonneg_left hg hx]
  have hu' : 0 < y+z-1 := by linarith
  obtain rfl|ha := hx.eq_or_lt
  · linarith
  obtain ha'|rfl := hx1.lt_or_eq
  · let u := y+z-1
    let v := y-z
    have hv : 0 ≤ x*u + (1-x)*v := by
      unfold u v
      nlinarith [mul_nonneg (show 0 ≤ y+z-1-(1-x) by linarith) hx,
        mul_nonneg (show 0 ≤ y-z+x by linarith) (sub_nonneg.mpr hx1)]
    have hv' : 0 ≤ x*u - (1-x)*v := by
      unfold u v
      nlinarith [mul_nonneg (show 0 ≤ y+z-1-(1-x) by linarith) hx,
        mul_nonneg (show 0 ≤ z-y+x by linarith) (sub_nonneg.mpr hx1)]
    have hg := hp _ _ (2*x*(1-x)) hv hv' (mul_nonneg (by positivity) (sub_nonneg.mpr hx1))
    unfold u v at hg
    apply le_of_mul_le_mul_left _ (show 0 < 4*x*(1-x) by exact mul_pos (by positivity) (by linarith))
    linarith only [hg]
  · have h := hp 1 1 (2*(y+z-1)) (by norm_num) (by norm_num) (by positivity)
    nlinarith

theorem cat_bound {X : Type} [MetricSpace X] (hcat : CATZero X) (A B C : X)
    (hp : NCop (dist A B) (dist A C) (dist B C))
    {V : ℝ} (hV : ∀ t : X, V ≤ dist A t + dist B t + 1.41422*dist C t) :
    dist A B + dist A C + dist B C + V ≤ 3.7305 := by
  have h := hp.toCop
  have hx1 : dist A B ≤ 1 := by linarith [h 1 1 0 (by norm_num) (by norm_num) (by norm_num)]
  have hy1 : dist A C ≤ 1 := by linarith [h 1 0 1 (by norm_num) (by norm_num) (by norm_num)]
  have hz1 : dist B C ≤ 1 := by linarith [h 0 1 1 (by norm_num) (by norm_num) (by norm_num)]
  have hc := hV C
  simp only [dist_self,mul_zero,add_zero] at hc
  by_cases hu : 1 ≤ dist A C + dist B C
  · apply three_site_bound _ _ _ _ dist_nonneg hx1 dist_nonneg dist_nonneg hy1 hz1
      (h.ellipse dist_nonneg dist_nonneg dist_nonneg (dist_triangle A B C)
        (by rw [dist_comm A B]; exact dist_triangle B A C) hu) hc
    obtain ⟨g,hg,cg⟩ := hcat A B
    let M := g (1/2)
    let r := (dist A C ^ 2 + dist B C ^ 2)/2 - dist A B ^ 2/4
    have hr : dist C M ^ 2 ≤ r := by
      have u := cg C (1/2) (by norm_num)
      rw [dist_comm C A, dist_comm C B] at u
      unfold r M
      linarith
    have ha : dist A M = dist A B / 2 := by
      unfold M
      rw [hg.dist_from_source (by norm_num)]
      ring
    have hb : dist B M = dist A B /2 := by
      have t := hg.2.2 1 (by norm_num) (1/2) (by norm_num)
      rw [hg.2.1] at t
      unfold M
      norm_num at t
      linarith
    obtain ⟨f,hf,cf⟩ := hcat M C
    let t := f 0.4085
    have ia := cf A 0.4085 (by norm_num)
    have ib := cf B 0.4085 (by norm_num)
    rw [ha, dist_comm M C] at ia
    rw [hb, dist_comm M C] at ib
    refine ⟨_,_,_,dist C M,?_,?_,hr,hV t⟩
    · unfold t
      nlinarith only [ia, ib, hr, sq_nonneg (dist A (f 0.4085) - dist B (f 0.4085))]
    · have ht := hf.2.2 1 (by norm_num) 0.4085 (by norm_num)
      rw [hf.2.1,dist_comm M C,abs_of_nonneg (by norm_num)] at ht
      exact ht.le
  · linarith

end HC4
end

/- Part: Wire -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open SiteTensor
open scoped NNReal
abbrev Sites := Fin 3
abbrev Omega (K : Type) [Field K] := normalizedSpectrum ((· ≤ ·) : TensorClass.{0} Sites K → _ → Prop)
variable {K : Type} [Field K] (φ : Omega K)

open OAI.LinearAlgebra.MatrixExponent.Rectangle
def tuple {B : Sites → Sort _} (a : B 0) (b : B 1) (c : B 2) : ∀ i, B i :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun i => Fin.elim0 i)))

def HasDecomp (X : Raw.{0} Sites K) (r : ℕ) := ∃ M : ∀ i, X.Leg i → Fin r → K,
    ∀ x : ∀ i, X.Leg i, X.coeff x = ∑ j, ∏ i, M i (x i) j

lemma diag_sum {I : Type} [Fintype I] [Nonempty I] (r : ℕ) (f : (I → Fin r) → K) :
    ∑ x, (Raw.diagonal I K (Fin r)).coeff x * f x = ∑ j, f (fun _ => j) := by
  simp only [Raw.diagonal, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (fun _ : I => j)]
  · rw [if_pos rfl]
  · intro y _ hy
    exact if_neg hy
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

lemma hasDecomp_iff (X : Raw.{0} Sites K) (r : ℕ) :
    HasDecomp X r ↔ ofRaw X ≤ (r : TensorClass.{0} Sites K) := by
  have h := ofRaw_diagonal_eq_natCast Sites K (Fin r)
  rw [Fintype.card_fin] at h
  rw [← h, ofRaw_le_iff]
  unfold Raw.Restricts Crossing.IsRestriction HasDecomp
  apply exists_congr
  intro M
  apply forall_congr'
  intro x
  apply iff_of_eq
  exact congrArg (fun z => X.coeff x = z) (diag_sum (I := Sites) r (fun a => ∏ i, M i (x i) (a i))).symm

def wire (K : Type) [Field K] (i : ℕ) (a b : Sites) : Raw.{0} Sites K :=
  (Raw.diagonal (Fin 2) K (Fin i)).group ![a,b]

def wires (K : Type) [Field K] (i j k : ℕ) : Raw.{0} Sites K :=
  (wire K i 0 1).mul ((wire K j 0 2).mul (wire K k 1 2))

variable {i j k : ℕ}
def mask (K : Type) [Field K] (x y : Fin i) : K := if x=y then 1 else 0

lemma wire_coeff (a b : Sites) (x : ∀ s, (wire K i a b).Leg s) :
    (wire K i a b).coeff x =
    mask K (i:=i) (x a ⟨0,rfl⟩) (x b ⟨1,rfl⟩) := by
  let y : Fin 2 → Fin i := fun s => x (![a,b] s) ⟨s,rfl⟩
  change (Raw.diagonal (Fin 2) K (Fin i)).coeff y = if y 0 = y 1 then 1 else 0
  simp only [Raw.diagonal]
  have h (e : Fin i) : (y = fun _ => e) ↔ (y 1 = e ∧ y 0 = y 1) := by
    constructor
    · rintro h
      rw [h]
      simp
    · rintro ⟨rfl,he⟩
      funext j
      fin_cases j
      · exact he
      · rfl
  simp only [h]
  by_cases he : y 0 = y 1 <;> simp [he]

def ab (x : (wires K i j k).Leg 0) : Pos i j := (x.1 ⟨0,rfl⟩,x.2.1 ⟨0,rfl⟩)
def ac (x : (wires K i j k).Leg 1) : Pos i k := (x.1 ⟨1,rfl⟩,x.2.2 ⟨0,rfl⟩)
def bc (x : (wires K i j k).Leg 2) : Pos k j := (x.2.2 ⟨1,rfl⟩,x.2.1 ⟨1,rfl⟩)

lemma mul_if_three {I J K' : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K']
    (a a' : I) (b b' : J) (c c' : K') :
    (if a = a' then (1:K) else 0)*((if b=b' then 1 else 0)*(if c=c' then 1 else 0)) =
      if a'=a ∧ c=c' ∧ b'=b then 1 else 0 := by
  by_cases h : a=a' <;> by_cases i : b=b' <;> by_cases j : c=c' <;> simp_all [eq_comm]

lemma wires_coeff (x : ∀ s, (wires K i j k).Leg s) :
    (wires K i j k).coeff x =
    if (ac (x 1)).1 = (ab (x 0)).1 ∧ (ac (x 1)).2 = (bc (x 2)).1 ∧
      (bc (x 2)).2 = (ab (x 0)).2 then 1 else 0 := by
  unfold wires Raw.mul
  simp only [wire_coeff]
  unfold ab ac bc
  exact mul_if_three (K:=K) (I:=Fin i) (J:=Fin j) (K':=Fin k) ((x 0).1 ⟨0,rfl⟩ : Fin i) ((x 1).1 ⟨1,rfl⟩ : Fin i)
    ((x 0).2.1 ⟨0,rfl⟩ : Fin j) ((x 2).2.1 ⟨1,rfl⟩ : Fin j)
    ((x 1).2.2 ⟨0,rfl⟩ : Fin k) ((x 2).2.2 ⟨1,rfl⟩ : Fin k)

lemma wires_decomp {r : ℕ} (h : RankLE K i j k r) : HasDecomp (wires K i j k) r := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨tuple (B := fun s => (wires K i j k).Leg s → Fin r → K)
    (fun x u => c u (ab x)) (fun x u => a u (ac x)) (fun x u => b u (bc x)), ?_⟩
  intro x
  rw [wires_coeff, ← h]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fin.prod_univ_three]
  change _ = c u (ab (x 0)) * a u (ac (x 1)) * b u (bc (x 2))
  ring

lemma wire_nonzero (hi : 0 < i) (a b : Sites) : (wire K i a b).coeff ≠ 0 := by
  let x : ∀ s, (wire K i a b).Leg s := fun _ _ => (⟨0,hi⟩ : Fin i)
  intro h
  have hz := congrFun h x
  rw [wire_coeff] at hz
  exact one_ne_zero ((show (1:K) = mask K (⟨0,hi⟩ : Fin i) ⟨0,hi⟩ by simp [mask]).trans hz)

lemma tensor_nonzero {X Y : Raw.{0} Sites K} (hX : X.coeff ≠ 0) (hY : Y.coeff ≠ 0) :
    (X.mul Y).coeff ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hX
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hY
  intro h
  exact mul_ne_zero hx hy (congrFun h (fun i => (x i,y i)))

lemma wires_nonzero (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    (wires K i j k).coeff ≠ 0 :=
  tensor_nonzero (wire_nonzero hi _ _) (tensor_nonzero (wire_nonzero hj _ _) (wire_nonzero hk _ _))

abbrev line (a b : Sites) := rawWireDistance φ 1 a b

lemma wire_price (hi : 0 < i) (a b : Sites) :
    rawLogPrice φ 1 (wire K i a b) = line φ a b * Real.logb 2 i := by
  let : NeZero i := ⟨hi.ne'⟩
  simpa only [Fintype.card_fin] using! rawLogPrice_group_diagonal φ ![a,b] 1 (α:=Fin i)

lemma wires_price (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    rawLogPrice φ 1 (wires K i j k) =
      line φ 0 1 * Real.logb 2 i + line φ 0 2 * Real.logb 2 j + line φ 1 2 * Real.logb 2 k := by
  unfold wires
  rw [rawLogPrice_mul φ _ _ _ (wire_nonzero hi _ _) (tensor_nonzero (wire_nonzero hj _ _) (wire_nonzero hk _ _)),
    rawLogPrice_mul φ _ _ _ (wire_nonzero hj _ _) (wire_nonzero hk _ _),
    wire_price φ hi,wire_price φ hj,wire_price φ hk, add_assoc]

lemma price_below {X : Raw.{0} Sites K} {r : ℕ} {t : ℝ} (hnz : X.coeff ≠ 0)
    (hd : HasDecomp X r) (ht : (r:ℝ) < t) : rawLogPrice φ 1 X < Real.logb 2 t := by
  have h := φ.property.2.2.2.2 _ _ ((hasDecomp_iff X r).mp hd)
  change φ.val (ofRaw X) ≤ (normalizedSpectrum.toRingHom φ) (r : TensorClass.{0} Sites K) at h
  rw [map_natCast] at h
  have ha := one_le_raw_spectralValue φ X hnz
  unfold rawLogPrice
  rw [one_mul]
  apply Real.logb_lt_logb (by norm_num)
  · exact_mod_cast lt_of_lt_of_le zero_lt_one ha
  · exact lt_of_le_of_lt (by exact_mod_cast h) ht

lemma wire_exponent {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    line φ 0 1*a + line φ 0 2*b + line φ 1 2*c ≤ exponent K a b c := by
  by_contra! h
  obtain ⟨n,r,hn,hd,ht⟩ := (exponent_lt_iff_rank ha hb hc).mp h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp (a : ℝ) : 0 < OAI.LinearAlgebra.MatrixExponent.Rectangle.side n a := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn' _)
  have hh := price_below φ (wires_nonzero (hp a) (hp b) (hp c)) (wires_decomp hd) ht
  rw [wires_price φ (hp a) (hp b) (hp c), Real.logb_rpow_eq_mul_logb_of_pos hn'] at hh
  have hi (x y : Sites) (z : ℝ) :
      line φ x y * (z * Real.logb 2 n) ≤ line φ x y * Real.logb 2 (OAI.LinearAlgebra.MatrixExponent.Rectangle.side n z) := by
    apply mul_le_mul_of_nonneg_left _ (rawLogPrice_nonneg φ zero_le_one _)
    rw [← Real.logb_rpow_eq_mul_logb_of_pos hn']
    exact Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos hn' _) (Nat.le_ceil _)
  linarith only [hh,hi 0 1 a,hi 0 2 b,hi 1 2 c]

end HC4
end

/- Part: TPrice -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open SiteTensor
open scoped NNReal
variable {K : Type} [Field K] (φ : Omega K)

lemma t_price (X : Raw.{0} Sites K) (s : ℝ) (hs : 0 < s)
    (h₀ : Real.logb 2 (card (X.Leg 0)) ≤ s)
    (h₁ : Real.logb 2 (card (X.Leg 1)) ≤ s)
    (h₂ : Real.logb 2 (card (X.Leg 2)) ≤ 1.41422*s)
    (hp : NCop (line φ 0 1) (line φ 0 2) (line φ 1 2)) :
    (line φ 0 1 + line φ 0 2 + line φ 1 2)*s + rawLogPrice φ 1 X ≤ 3.7305*s := by
  obtain ⟨Y,met,P,p,_,hg,hd,hprice⟩ :=
    SpectralPlacementPrices.realize_finite_point_geodesic φ 1 zero_le_one
  have he : P.price X p = rawLogPrice φ 1 X := by
    have hc : ofRaw (X.group id) = ofRaw X := Quotient.sound (Raw.group_id_equivalent X)
    have H := hprice X id
    unfold rawLogPrice at H ⊢
    rw [hc] at H
    exact H
  have hh : ∀ t : Y, rawLogPrice φ 1 X / s ≤ dist (p 0) t + dist (p 1) t + 1.41422*dist (p 2) t := by
    intro t
    have h := P.transport X p (fun _ => t)
    rw [P.collapsed, Real.dist_eq,sub_zero, he,Fin.sum_univ_three] at h
    rw [div_le_iff₀ hs]
    refine le_trans (le_trans (le_abs_self _) h) ?_
    linarith only [mul_le_mul_of_nonneg_left h₀ (dist_nonneg (x:=p 0) (y:=t)),
      mul_le_mul_of_nonneg_left h₁ (dist_nonneg (x:=p 1) (y:=t)),
      mul_le_mul_of_nonneg_left h₂ (dist_nonneg (x:=p 2) (y:=t))]
  have ht := cat_bound (P.catZero hg) (p 0) (p 1) (p 2) (by
    rw [hd,hd,hd]
    exact hp) hh
  rw [hd,hd,hd] at ht
  have hmul := mul_le_mul_of_nonneg_right ht hs.le
  rw [add_mul,div_mul_cancel₀ _ hs.ne'] at hmul
  exact hmul

lemma local_price (X : Raw.{0} Sites K) (q : ℕ) (hq : 1 < q)
    (h₀ : card (X.Leg 0) ≤ q) (h₁ : card (X.Leg 1) ≤ q)
    (h₂ : Real.logb 2 (card (X.Leg 2)) ≤ 1.41422*Real.logb 2 q)
    (hp : NCop (line φ 0 1) (line φ 0 2) (line φ 1 2)) :
    rawLogPrice φ 1 (X.mul (wires K q q q)) ≤ 3.7305 * Real.logb 2 q := by
  have hs : 0 < Real.logb 2 q := Real.logb_pos (by norm_num) (by exact_mod_cast hq)
  by_cases hX : X.coeff = 0
  · rw [rawLogPrice_zero _ _ _ (by ext x; simp [Raw.mul,hX])]
    positivity
  have h : ∀ i : Sites, card (X.Leg i) ≤ q → Real.logb 2 (card (X.Leg i)) ≤ Real.logb 2 q := by
    intro i hi
    obtain ⟨u,hu⟩ := Function.ne_iff.mp hX
    have hpos := Fintype.card_pos_iff.mpr (show Nonempty (X.Leg i) from ⟨u i⟩)
    exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) (by exact_mod_cast hi)
  have hq' : 0 < q := by omega
  rw [rawLogPrice_mul φ _ _ _ hX (wires_nonzero hq' hq' hq'),wires_price φ hq' hq' hq',
    ← add_mul, ← add_mul,add_comm]
  exact t_price φ X _ hs (h 0 h₀) (h 1 h₁) h₂ hp

lemma wire_copositive : NCop (line φ 0 1) (line φ 0 2) (line φ 1 2) := by
  intro A B C ha hb hc
  have h₁ : 0 ≤ (A:ℝ)*B := by positivity
  have h₂ : 0 ≤ (A:ℝ)*C := by positivity
  have h₃ : 0 ≤ (B:ℝ)*C := by positivity
  have H := (wire_exponent φ h₁ h₂ h₃).trans
    (OAI.LinearAlgebra.MatrixExponent.Rectangle.discrete_bound K A B C ha hb hc)
  linarith only [H]

lemma cast_nat_le {r s : ℕ} (h : r ≤ s) :
    (r : TensorClass.{0} Sites K) ≤ s := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact le_add_of_nonneg_right (zero_le_tensor _)

lemma cast_nat_pos {s : ℕ} (h : 0 < s) :
    (s : TensorClass.{0} Sites K) ≠ 0 := by
  have ht : (1 : TensorClass.{0} Sites K) ≤ s := by simpa using cast_nat_le (K:=K) h
  intro he
  rw [he] at ht
  exact one_ne_zero (le_antisymm ht (zero_le_tensor _))

set_option maxRecDepth 6500 in
lemma spectral_gap (X : Raw.{0} Sites K) (q : ℕ) (hq : 1 < q)
    (hprice : rawLogPrice φ 1 X ≤ 3.7305 * Real.logb 2 q) :
    φ.val (ofRaw X ^ 10000) < φ.val ((q : TensorClass.{0} Sites K)^37306) := by
  let f := normalizedSpectrum.toRingHom φ
  change f _ < f _
  rw [map_pow, map_pow, map_natCast]
  apply NNReal.coe_lt_coe.mp
  simp only [NNReal.coe_pow, NNReal.coe_natCast]
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  rcases (show 0 ≤ (f (ofRaw X) : ℝ) from NNReal.coe_nonneg _).eq_or_lt with he|he
  · rw [← he,zero_pow (by decide : 10000 ≠ 0)]
    exact pow_pos (by linarith) _
  apply (Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2) (pow_pos he _) (pow_pos (by linarith) _)).mp
  rw [Real.logb_pow,Real.logb_pow]
  have hs := Real.logb_pos (by norm_num : (1:ℝ)<2) hq'
  change 1 * Real.logb 2 (f (ofRaw X) : ℝ) ≤ _ at hprice
  norm_num
  linarith only [hprice,hs]

set_option maxRecDepth 6500 in
theorem power_saving (X : Raw.{0} Sites K) (q : ℕ) (hq : 1 < q)
    (hprice : ∀ φ : Omega K, rawLogPrice φ 1 X ≤ 3.7305 * Real.logb 2 q) :
    ∃ c : ℕ, 0 < c ∧ HasDecomp (X.powerTensor (10000*c)) (q^(37307*c)) := by
  by_cases hz : ofRaw X = 0
  · refine ⟨1,one_pos,(hasDecomp_iff _ _).mpr ?_⟩
    have hp : ofRaw (X.powerTensor (10000*1)) = ofRaw X ^ (10000*1) := ofRaw_groupedPower _ _
    rw [hp,hz,zero_pow (by decide : 10000*1 ≠ 0)]
    exact zero_le_tensor _
  have hs : (q : TensorClass.{0} Sites K) ≠ 0 := cast_nat_pos (by omega)
  obtain ⟨C,hC,hpow⟩ := strictSpectralComparison Sites K _ _ (pow_ne_zero 10000 hz)
    (pow_ne_zero 37306 hs) (fun p => spectral_gap p X q hq (hprice p))
  refine ⟨C,hC,(hasDecomp_iff _ _).mpr ?_⟩
  have hp : ofRaw (X.powerTensor (10000*C)) = ofRaw X ^ (10000*C) := ofRaw_groupedPower _ _
  rw [hp,pow_mul]
  refine (hpow C hC).trans ?_
  rw [nsmul_eq_mul, ← pow_mul, ← Nat.cast_pow, ← Nat.cast_mul]
  apply cast_nat_le
  have hb : C ≤ q^C := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq _)
  rw [show 37307*C=C+37306*C by omega,pow_add]
  exact Nat.mul_le_mul_right _ hb

theorem raw_tensor_saving (X : Raw.{0} Sites K) (q : ℕ) (hq : 1 < q)
    (h₀ : card (X.Leg 0) ≤ q) (h₁ : card (X.Leg 1) ≤ q)
    (h₂ : Real.logb 2 (card (X.Leg 2)) ≤ 1.41422*Real.logb 2 q) :
    ∃ c : ℕ, 0 < c ∧ HasDecomp ((X.mul (wires K q q q)).powerTensor (10000*c)) (q^(37307*c)) :=
  power_saving _ _ hq (fun φ => local_price φ _ _ hq h₀ h₁ h₂ (wire_copositive φ))

end HC4
end

/- Part: Triple -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open SiteTensor
open scoped NNReal
variable {K : Type} [Field K] (φ : Omega K)

variable {A B C I : Type}
def TriRank (T : A → B → C → K) (r : ℕ) : Prop :=
  ∃ f : A → Fin r → K, ∃ g : B → Fin r → K, ∃ h : C → Fin r → K,
    ∀ a b c, T a b c = ∑ i, f a i * g b i * h c i

def tpower (T : A → B → C → K) (d : ℕ)
    (a : Fin d → A) (b : Fin d → B) (c : Fin d → C) : K :=
  ∏ i, T (a i) (b i) (c i)

def wired (I : Type) (T : A → B → C → K)
    (a : A × I × I) (b : B × I × I) (c : C × I × I) : K :=
  T a.1 b.1 c.1 * if b.2.1 = a.2.1 ∧ b.2.2 = c.2.1 ∧ c.2.2 = a.2.2 then 1 else 0

variable [Fintype A] [Fintype B] [Fintype C]
def mkraw (T : A → B → C → K) : Raw.{0} Sites K where
  Leg := ![A,B,C]
  finiteLeg := tuple (B:=fun i => Fintype (![A,B,C] i))
    (inferInstanceAs (Fintype A)) (inferInstanceAs (Fintype B)) (inferInstanceAs (Fintype C))
  coeff := fun x => T (x 0) (x 1) (x 2)

def rawwired (T : A → B → C → K) (q : ℕ) : Raw.{0} Sites K :=
  (mkraw T).mul (wires K q q q)

variable {q d r : ℕ} (e : I ↪ Fin q) (T : A → B → C → K)

def e₀ (x : A × I × I) : (rawwired T q).Leg 0 :=
  (x.1, (fun _ => e x.2.1), (fun _ => e x.2.2), (fun _ => e x.2.1))
def e₁ (x : B × I × I) : (rawwired T q).Leg 1 :=
  (x.1, (fun _ => e x.2.1), (fun _ => e x.2.1), (fun _ => e x.2.2))
def e₂ (x : C × I × I) : (rawwired T q).Leg 2 :=
  (x.1, (fun _ => e x.2.1), (fun _ => e x.2.2), (fun _ => e x.2.1))

lemma wired_coeff (x : A × I × I) (y : B × I × I) (z : C × I × I) :
    (rawwired T q).coeff (tuple (B:=(rawwired T q).Leg) (e₀ e T x) (e₁ e T y) (e₂ e T z)) =
      wired I T x y z := by
  let u := tuple (B:=(rawwired T q).Leg) (e₀ e T x) (e₁ e T y) (e₂ e T z)
  change T x.1 y.1 z.1 * (wires K q q q).coeff (fun s => (u s).2) = _
  rw [wires_coeff]
  change T x.1 y.1 z.1 * (if e y.2.1 = e x.2.1 ∧ e y.2.2 = e z.2.1 ∧ e z.2.2 = e x.2.2 then 1 else 0) = _
  simp only [wired, e.injective.eq_iff]

include e in
lemma wired_decomp (h : HasDecomp ((rawwired T q).powerTensor d) r) :
    TriRank (tpower (wired I T) d) r := by
  obtain ⟨M,hM⟩ := h
  refine ⟨fun x => M 0 (fun t => e₀ e T (x t)),
    fun y => M 1 (fun t => e₁ e T (y t)),
    fun z => M 2 (fun t => e₂ e T (z t)), ?_⟩
  intro x y z
  let u := tuple (B:=((rawwired T q).powerTensor d).Leg)
    (fun t => e₀ e T (x t)) (fun t => e₁ e T (y t)) (fun t => e₂ e T (z t))
  refine Eq.trans ?_ ((hM u).trans ?_)
  · change (∏ i, wired I T (x i) (y i) (z i)) =
      ∏ t, (rawwired T q).coeff (fun i => u i t)
    refine Finset.prod_congr rfl fun i _ => ?_
    have hu : (fun s => u s i) = tuple (B:=(rawwired T q).Leg)
        (e₀ e T (x i)) (e₁ e T (y i)) (e₂ e T (z i)) := by
      funext s
      fin_cases s <;> rfl
    rw [hu,wired_coeff]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_three]
    rfl

theorem wired_saving (I : Type) [Fintype I] (T : A → B → C → K)
    (q : ℕ) (hq : 1 < q) (hi : card I ≤ q)
    (h₀ : card A ≤ q) (h₁ : card B ≤ q)
    (h₂ : Real.logb 2 (card C) ≤ 1.41422*Real.logb 2 q) :
    ∃ c : ℕ, 0 < c ∧ TriRank (tpower (wired I T) (10000*c)) (q^(37307*c)) := by
  obtain ⟨c,hc,h⟩ := raw_tensor_saving (mkraw T) q hq h₀ h₁ h₂
  obtain ⟨f⟩ : Nonempty (I ↪ Fin q) := Function.Embedding.nonempty_of_card_le (by simpa using hi)
  exact ⟨c,hc,wired_decomp f T h⟩

end HC4
end

/- Part: Stack -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity Real
variable {H W N b q r U rank d ℓ : ℕ} {K : Type} [Field K]

def layer (T : WiredSource K q W b r) (s : Fin U → Tag b W) :
    Source q b U → Source q b U → Dest q b U r → K :=
  fun x y z => ∏ i, wired (Words q b) (T (s i)) (x i) (y i) (z i)

structure Fast (T : WiredSource K q W b r) (U rank : ℕ) : Prop where
  rin : Fintype.card (Source q b U) ≤ rank
  rout : Fintype.card (Dest q b U r) ≤ rank
  decomp : ∀ s : Fin U → Tag b W, TriRank (layer T s) rank

lemma layer_specialize (T : WiredSource K q W b r)
    (h : TriRank (tpower (wired (Words q b)
      (fun x : Tag b W × Words q b => T x.1 x.2)) U) rank)
    (s : Fin U → Tag b W) : TriRank (layer T s) rank := by
  obtain ⟨F,G,L,he⟩ := h
  let m (x : Source q b U) : TripleWord q b U (Tag b W × Words q b) :=
    fun i => ((s i,(x i).1),(x i).2)
  exact ⟨fun x => F (m x),G,L,fun x y z => he (m x) y z⟩

lemma local_dims {Q c t : ℕ} (ht : t ≤ Q) (hr : r^10000 ≤ Q^17307) :
    (t*(t*t))^(10000*c) ≤ Q^(37307*c) ∧ (r*(t*t))^(10000*c) ≤ Q^(37307*c) := by
  have hi : (t*t)^10000 ≤ Q^20000 := by
    rw [← sq, ← pow_mul]
    exact Nat.pow_le_pow_left ht _
  have he (x : ℕ) (hx : x^10000 ≤ Q^17307) :
      (x*(t*t))^(10000*c) ≤ Q^(37307*c) := by
    rw [pow_mul, pow_mul, mul_pow]
    apply Nat.pow_le_pow_left
    exact (Nat.mul_le_mul hx hi).trans (le_of_eq (by rw [← pow_add]))
  refine ⟨he t ((Nat.pow_le_pow_left ht _).trans ?_),he r hr⟩
  by_cases h : Q=0
  · simp only [h,zero_pow (by decide : 10000 ≠ 0)]; exact Nat.zero_le _
  exact Nat.pow_le_pow_right (by omega) (by decide)

lemma fast_exists (T : WiredSource K q W b r) (hq : 1 < q) (hb : 0 < b) (hr : 0 < r)
    (hlog : log (r:ℝ) ≤ 1.41422*(b:ℝ)*log (q:ℝ)) :
    ∃ c : ℕ, 0 < c ∧ Fast T (10000*c) ((base q W b)^(37307*c)) := by
  obtain ⟨hc,hr'⟩ := r_bound hq hr hlog W
  have hl := (card_words q b).le.trans (q_le_base q W b)
  obtain ⟨c,hc',h⟩ := wired_saving (Words q b) (fun x : Tag b W × Words q b => T x.1 x.2)
      (base q W b) (base_gt hq hb W) hl (card_tag W q b).le hl (by simpa using hc)
  obtain ⟨hi,ho⟩ := local_dims (c:=c) (q_le_base q W b) hr'
  refine ⟨c,hc',?_,?_,layer_specialize T h⟩
  · simpa only [Source,TripleWord,Fintype.card_fun,Fintype.card_prod,
      Fintype.card_fin,card_words] using hi
  · simpa only [Dest,TripleWord,Fintype.card_fun,Fintype.card_prod,
      Fintype.card_fin,card_words] using ho

lemma fast_saving (pa : Params H N) (hw : W ≤ 2*H) (hb : 0 < b) (c : ℕ) :
    log (((base (side N) W b)^(37307*c) : ℕ):ℝ) + (10000*c:ℝ)*b*log (channels W)
      ≤ 3.7308 * (10000*c:ℝ) * b * log (seed N) := by
  obtain ⟨h₁,h₂⟩ := base_log pa hb W hw
  push_cast
  rw [log_pow]
  push_cast
  have hlo := pa.reach
  have hpos : 0 < log (side N) := log_pos (by exact_mod_cast side_gt pa.hN)
  linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg c),
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (c:ℝ)*b),
    mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (c:ℝ)*b),
    show 0 ≤ (c:ℝ)*b*log (side N) by positivity]

structure Engine (K : Type) [Field K] (N H W b r U rank : ℕ) where
  f : Cross K (side N) H W
  T : WiredSource K (side N) W b r
  valid : Splits f T
  fast : Fast T U rank
  hN : 2 ≤ N
  hb : 4*H+2 ≤ b
  hU : 0 < U
  hR : 0 < rank
  save : log (rank:ℝ) + (U:ℝ)*b*log (channels W)
      ≤ 3.7308 * (U:ℝ) * b * log (seed N)

theorem engine_exists (K : Type) [Field K] :
    ∃ N H W b r U rank, Nonempty (Engine K N H W b r U rank) := by
  obtain ⟨H,N,pa⟩ := params_exist
  obtain ⟨W,⟨f⟩⟩ := crossing_exists K pa.hH pa.cap
  let b := 4*H+2
  have hb : 0 < b := by unfold b; omega
  obtain ⟨r,hr,hl,T,hs⟩ := fuse pa b f
  obtain ⟨c,hc,h⟩ := fast_exists T (side_gt pa.hN) hb hr hl
  have hx := base_gt (side_gt pa.hN) hb W
  exact ⟨N,H,W,b,r,10000*c,_,⟨⟨f,T,hs,h,pa.hN,le_rfl,
    by positivity,by positivity,by simpa only [Nat.cast_mul,Nat.cast_ofNat] using (fast_saving pa f.small hb c)⟩⟩⟩

end HC4
end

/- Part: Kron -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open HC
variable {A B C K R : Type} [CommRing R] [Field K] {G : Set R}
    [Fintype A] [Fintype B] [Fintype C] {r d : ℕ}

def transform (W : Fin d → A → B → R) (v : (Fin d → A) → R) (y : Fin d → B) : R :=
    ∑ x, v x * ∏ i, W i (x i) (y i)

omit [Fintype B] in
theorem transform_succ (W : Fin (d+1) → A → B → R) (v : (Fin (d+1) → A) → R)
    (y : Fin (d+1) → B) :
    transform W v y = ∑ a,
      transform (fun i => W i.succ) (fun x => v (consA a x)) (fun i => y i.succ) * W 0 a (y 0) := by
  unfold transform
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => A)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.prod_univ_succ]
  change v (consA a x) * (W 0 (consA a x 0) (y 0) * ∏ i : Fin d, W i.succ (consA a x i.succ) (y i.succ)) = _
  simp only [consA, Fin.cons_zero, Fin.cons_succ]
  ring

theorem transform_runs (ha : Fintype.card A ≤ r) (hb : Fintype.card B ≤ r)
    (W : Fin d → A → B → R) (v : (Fin d → A) → R) (hz : (0:R) ∈ G)
    (hW : ∀ i a b, W i a b ∈ G) (hv : ∀ x, v x ∈ G) :
    Runs G (d*2*r*r^d) (Set.range (transform W v)) := by
  induction d with
  | zero =>
    apply Runs.done
    rw [Set.range_subset_iff]
    intro x
    simpa [transform] using hv default
  | succ d ih =>
    let sub (a : A) := transform (fun i : Fin d => W i.succ) (fun x => v (consA a x))
    have hsub := Runs.family (fun a => Set.range (sub a))
      (fun a => ih (fun i => W i.succ) (fun x => v (consA a x))
        (fun i => hW i.succ) (fun x => hv _))
    refine (hsub.seq (m:=Fintype.card (Fin (d+1) → B)*(Fintype.card A*(1+1))) ?_).inc ?_
    · intro H hG hm
      apply Runs.family'
      intro y
      rw [transform_succ]
      refine Runs.sumAll _ (hG hz) ?_
      intro a
      apply Runs.times _ (hG (hW _ _ _))
      exact hm (Set.mem_iUnion.mpr ⟨a,⟨fun i => y i.succ,rfl⟩⟩)
    · rw [Fintype.card_fun,Fintype.card_fin]
      refine (Nat.add_le_add (Nat.mul_le_mul_right _ ha)
        (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.mul_le_mul_right _ ha))).trans ?_
      exact le_of_eq (by rw [pow_succ]; ring)

def contract (U : Fin d → A → B → C → R)
    (v : (Fin d → A) → R) (w : (Fin d → B) → R) (z : Fin d → C) : R :=
  ∑ x, ∑ y, (v x*w y) * ∏ i, U i (x i) (y i) (z i)

omit [Fintype C] in
lemma contract_transform (U : Fin d → A → B → C → R)
    (v : (Fin d → A) → R) (w : (Fin d → B) → R)
    (F : Fin d → A → Fin r → R) (G : Fin d → B → Fin r → R) (H : Fin d → Fin r → C → R)
    (h : ∀ i a b c, U i a b c = ∑ j, F i a j * G i b j * H i j c) :
    contract U v w = transform H (fun s => transform F v s * transform G w s) := by
  funext z
  unfold contract transform
  simp_rw [h,Fintype.prod_sum, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.prod_mul_distrib]
  ring

theorem contract_runs (ha : Fintype.card A ≤ r) (hb : Fintype.card B ≤ r)
    (hc : Fintype.card C ≤ r) (a : K →+* R) (haG : ∀ x, a x ∈ G)
    (T : Fin d → A → B → C → K) (hr : ∀ i, TriRank (T i) r)
    (v : (Fin d → A) → R) (w : (Fin d → B) → R) (hv : ∀ x, v x ∈ G) (hw : ∀ y, w y ∈ G) :
    Runs G ((6*d*r+1)*r^d) (Set.range (contract (fun i x y z => a (T i x y z)) v w)) := by
  choose F J L hh using hr
  let F' (i : Fin d) (x : A) (u : Fin r) := a (F i x u)
  let J' (i : Fin d) (x : B) (u : Fin r) := a (J i x u)
  let L' (i : Fin d) (u : Fin r) (z : C) := a (L i z u)
  rw [contract_transform _ _ _ F' J' L' (by
    intro i x y z
    simp only [hh,map_sum,map_mul,F',J',L'])]
  have hz : (0:R) ∈ G := by simpa using haG 0
  have hs := (transform_runs ha (Fintype.card_fin r).le F' v hz
    (fun i x u => haG _) hv).both (transform_runs hb (Fintype.card_fin r).le J' w hz
      (fun i x u => haG _) hw)
  refine (hs.seq (m:=r^d + d*2*r*r^d) ?_).inc (le_of_eq (by ring))
  intro G' hG hvw
  have hw' : Runs G' (r^d) (Set.range (fun s => transform F' v s * transform J' w s)) := by
    simpa only [Fintype.card_fun,Fintype.card_fin,mul_one] using
      Runs.family' (fun s => transform F' v s * transform J' w s) (fun s => Runs.times
        (hvw (Or.inl ⟨s,rfl⟩)) (hvw (Or.inr ⟨s,rfl⟩)))
  refine hw'.seq (fun G'' hG' hm => transform_runs (Fintype.card_fin r).le hc L' _ (hG' <| hG hz)
    (fun i u z => hG' <| hG <| haG _) (fun s => hm ⟨s,rfl⟩))

end HC4
end

/- Part: Reshape -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open HC Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
variable {H W N b q r U rank d ℓ : ℕ} {K : Type} [Field K] {R : Type} [CommRing R]
         {X Y : Type} [Fintype X] [Fintype Y] {G : Set R}
set_option linter.unusedSectionVars false

def factors (e : X ≃ XGrid ℓ U q b) (T : WiredSource K q W b r)
    (s : Grid ℓ U (Tag b W)) (x y : X) (v : YGrid ℓ U r) : K :=
  ∏ m, ∏ t, T (s m t) (e x m t) (e y m t) (v m t)

theorem layer_coeff (e : X ≃ XGrid ℓ U q b) (T : WiredSource K q W b r)
    (s : Grid ℓ U (Tag b W)) (x y : X × X × X) (z : YGrid ℓ U r × X × X) :
    (∏ m, layer T (s m) (pack e e x m) (pack e e y m) (pack e (Equiv.refl _) z m)) =
       factors e T s x.1 y.1 z.1 *
        (if y.2.1=x.2.1 ∧ y.2.2=z.2.1 ∧ z.2.2=x.2.2 then 1 else 0) := by
  simp only [layer,wired,pack,Equiv.coe_fn_mk,Equiv.refl_apply,
    Finset.prod_mul_distrib]
  apply congrArg (fun val => factors e T s x.1 y.1 z.1 * val)
  split_ifs with hh
  · exact Finset.prod_eq_one (fun i _ => Finset.prod_eq_one (fun j _ =>
        if_pos (by rw [hh.1,hh.2.1,hh.2.2]; tauto)))
  · have hn : ¬∀ m t, e y.2.1 m t = e x.2.1 m t ∧ e y.2.2 m t = e z.2.1 m t ∧
        e z.2.2 m t = e x.2.2 m t := by
      simpa only [forall_and, ← funext_iff,e.injective.eq_iff] using hh
    obtain ⟨m,hm⟩ := not_forall.mp hn
    obtain ⟨t,ht⟩ := not_forall.mp hm
    exact Finset.prod_eq_zero (mem_univ m) (Finset.prod_eq_zero (mem_univ t) (if_neg ht))

def mix (A B : X → X → X → R) (w : X → X → Y → R) (z : Y × X × X) : R :=
  ∑ a, ∑ i, ∑ b, (A a i z.2.2 * B b i z.2.1) * w a b z.1

lemma contract_eq_mix (e : X ≃ XGrid ℓ U q b) (T : WiredSource K q W b r)
    (s : Grid ℓ U (Tag b W)) (a : K →+* R) (A B : X → X → X → R) (z : YGrid ℓ U r × X × X) :
    contract (fun i x y w => a (layer T (s i) x y w)) (packin e A) (packin e B)
      (pack e (Equiv.refl _) z) =
    mix A B (fun x y t => a (factors e T s x y t)) z := by
  unfold contract
  rw [← Equiv.sum_comp (pack e e)]
  conv_lhs =>
    arg 2
    ext x
    rw [← Equiv.sum_comp (pack e e)]
  simp only [← map_prod,layer_coeff,packin,Equiv.symm_apply_apply,map_mul,
    apply_ite a, map_one, map_zero]
  simp [Fintype.sum_prod_type,mix,ite_mul,mul_ite,Finset.sum_ite_eq', ite_and]

lemma mix_runs {T : WiredSource K q W b r} (e : X ≃ XGrid ℓ U q b)
    (s : Grid ℓ U (Tag b W)) (hf : Fast T U rank) (a : K →+* R) (haG : ∀ x, a x ∈ G)
    (A B : X → X → X → R) (hA : ∀ x i j, A x i j ∈ G) (hB : ∀ x i j, B x i j ∈ G) :
    Runs G ((6*ℓ*rank+1)*rank^ℓ)
      (Set.range (mix A B (fun x y t => a (factors e T s x y t)))) := by
  refine (contract_runs hf.rin hf.rin hf.rout a haG (fun i => layer T (s i))
    (fun i => hf.decomp _) (packin e A) (packin e B)
    (fun x => hA _ _ _) (fun x => hB _ _ _)).into ?_
  rintro _ ⟨z,rfl⟩
  exact ⟨pack e (Equiv.refl _) z,contract_eq_mix e T s a A B z⟩

end HC4
end

/- Part: Quad -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open HC Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
variable {H W N b q r U rank d ℓ : ℕ} {K : Type} [Field K] {R : Type} [CommRing R]
         {X Y : Type} [Fintype X] [Fintype Y] {G : Set R}
set_option linter.unusedSectionVars false

abbrev Tensor4 (X R : Type) := X → X → X → X → R
abbrev Tuple8 (X : Type) := X × X × X × X × X × X × X × X
abbrev Tuple6 (X : Type) := X × X × X × X × X × X

def turn : Tuple8 X ≃ Tuple8 X where
  toFun | (k,j,a,i,b,c,l,d) => (l,i,a,j,d,c,k,b)
  invFun | (k,j,a,i,b,c,l,d) => (l,i,a,j,d,c,k,b)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def turnW (F : Tensor4 X R) : Tensor4 X R := fun a b c d => F a d c b

def term (A B C D : Table X R) (F : Tensor4 X R) : Tuple8 X → R
  | (k,j,a,i,b,c,l,d) => (A a i j * B b i k) * (C c l k * D d l j) * F a b c d

def square (A B C D : Table X R) (F : Tensor4 X R) := ∑ x, term A B C D F x

def edge (A B C D : Table X R) : Tuple6 X → R
  | (k,j,a,i,b,l) => (A a i j * B b i k) * (C a l k * D b l j)

def quad (A B C D : Table X R) := ∑ x, edge A B C D x

def wick (V W : X → X → Y → R) : Tensor4 X R :=
  fun a b c d => ∑ t, V a b t * W c d t

lemma square_swap (A B C D : Table X R) (F : Tensor4 X R) :
    square A B C D F = square (flipW A) (flipW D) (flipW C) (flipW B) (turnW F) := by
  unfold square
  rw [← turn.sum_comp (term (flipW A) (flipW D) (flipW C) (flipW B) (turnW F))]
  refine Finset.sum_congr rfl fun ⟨k,j,a,i,b,c,l,d⟩ _ => ?_
  simp only [turn,Equiv.coe_fn_mk,term,flipW,turnW]
  ring

lemma square_sum {J : Type} [Fintype J] (A B C D : Table X R) (F : J → Tensor4 X R) :
    square A B C D (fun a b c d => ∑ u, F u a b c d) = ∑ u, square A B C D (F u) := by
  unfold square
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨k,j,a,i,b,c,l,d⟩ _ => ?_
  simp [term,Finset.mul_sum]

def crossed (X R : Type) [CommRing R] : Tensor4 X R := fun a b c d =>
  (if a=c then 1 else 0) * (if b=d then 1 else 0)

lemma square_quad (A B C D : Table X R) :
    square A B C D (crossed X R) = quad A B C D := by
  simp [square,term,crossed,quad,edge,Fintype.sum_prod_type,mul_ite,ite_mul]

lemma square_dot (A B C D : Table X R) (V W : X → X → Y → R) :
    square A B C D (wick V W) = ∑ z, mix A B V z * mix C D W (twist z) := by
  rw [show wick V W = fun a b c d => ∑ t, V a b t * W c d t from rfl,
      square_sum A B C D (fun t a b c d => V a b t * W c d t)]
  simp only [square,term,Fintype.sum_prod_type,mix,twist]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  repeat' refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma square_runs {T : WiredSource K q W b r} (e : X ≃ XGrid ℓ U q b)
    (s t : Grid ℓ U (Tag b W)) (hf : Fast T U rank) (a : K →+* R) (haG : ∀ x, a x ∈ G)
    (A B C D : Table X R) (hA : ∀ x i j, A x i j ∈ G) (hB : ∀ x i j, B x i j ∈ G)
    (hC : ∀ x i j, C x i j ∈ G) (hD : ∀ x i j, D x i j ∈ G) :
    Runs G ((12*ℓ*rank+4)*rank^ℓ) {square A B C D (wick
      (fun x y z => a (factors e T s x y z)) (fun x y z => a (factors e T t x y z)))} := by
  rw [square_dot]
  have h := (mix_runs e s hf a haG A B hA hB).both (mix_runs e t hf a haG C D hC hD)
  refine (h.seq (m:=rank^ℓ*2) ?_).inc (le_of_eq (by ring))
  intro H hG hm
  have hz : (0:R) ∈ H := by simpa using hG (haG 0)
  refine (Runs.sumAll (n:=1) _ hz (fun z => Runs.times
    (hm (Or.inl ⟨z,rfl⟩)) (hm (Or.inr ⟨twist z,rfl⟩)))).inc ?_
  apply Nat.mul_le_mul_right
  rw [Fintype.card_congr (pack e (Equiv.refl (YGrid ℓ U r))),Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_left hf.rout _

end HC4
end

/- Part: Grouping -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open HC Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
variable {H W N b q r U rank d ℓ : ℕ} {K : Type} [Field K] {R : Type} [CommRing R]
         {X Y : Type} [Fintype X] [Fintype Y] {G : Set R}
set_option linter.unusedSectionVars false

def dword (f : Cross K q H W) (a : K →+* R) (s : Fin d → Channel W) :
    Tensor4 (Words q d) R := fun x y z v => a (∏ i, f.D (s i) (x i) (y i) (z i) (v i))

lemma dword_sum (f : Cross K q H W) (a : K →+* R) (d : ℕ) :
    crossed (Words q d) R = fun x y z v => ∑ s : Fin d → Channel W, dword f a s x y z v := by
  funext x y z v
  unfold dword
  rw [← map_sum, ← Fintype.prod_sum (fun i j => f.D j (x i) (y i) (z i) (v i))]
  simp only [f.identity, Finset.prod_mul_distrib, Finset.prod_ite_zero, mem_univ, forall_const,
    Finset.prod_const_one, ← funext_iff,map_mul,apply_ite a,map_one,map_zero,crossed]
  split_ifs <;> rfl

def sidevec (p : Slab ℓ U b d) (s : Fin d → Channel W) (δ : Bool)
    (T : WiredSource K q W b r) (a : K →+* R) :
    Words q d → Words q d → YGrid ℓ U r → R :=
  fun x y t => a (factors (gridEq q p) T (tile p s δ) x y t)

lemma dword_grid {f : Cross K q H W} {T : WiredSource K q W b r} (ht : Splits f T)
    (a : K →+* R) (p : Slab ℓ U b d) (s : Fin d → Channel W)
    (hp : ∀ u, good H (fun j => s (p (u,j))) (direct s))
    (x y z v : Words q d) :
    dword f a s x y z v =
      wick (sidevec p s true T a) (sidevec p s false T a)
        x (if direct s then y else v) z (if direct s then v else y) := by
  unfold wick sidevec dword factors
  simp only [← map_mul,← map_sum]
  apply congrArg a
  rw [← Equiv.prod_comp p,Fintype.prod_prod_type,Fintype.prod_prod_type]
  let X := gridEq q p x
  let Y := gridEq q p y
  let Z := gridEq q p z
  let V := gridEq q p v
  let S := fun (m : Fin ℓ) (t : Fin U) j => s (p ((m,t),j))
  change (∏ m, ∏ t, ∏ j,
    f.D (S m t j) (X m t j) (Y m t j) (Z m t j) (V m t j)) = _
  have hi (m : Fin ℓ) (t : Fin U) :=
    ht (S m t) (direct s) (hp (m,t)) (X m t) (Y m t) (Z m t) (V m t)
  simp_rw [hi]
  simp_rw [Fintype.prod_sum,Finset.prod_mul_distrib]
  cases h : direct s <;> simp only [tile,h,Bool.false_eq_true,if_false,if_true] <;> rfl

lemma dword_runs {f : Cross K q H W} {T : WiredSource K q W b r} (ht : Splits f T)
    (hf : Fast T U rank) (hb : 4*H+2 ≤ b) (a : K →+* R) (haG : ∀ x, a x ∈ G)
    (p₀ : Slab ℓ U b d) (s : Fin d → Channel W) (A B C D : Table (Words q d) R)
    (hA : ∀ x i j, A x i j ∈ G) (hB : ∀ x i j, B x i j ∈ G)
    (hC : ∀ x i j, C x i j ∈ G) (hD : ∀ x i j, D x i j ∈ G) :
    Runs G ((12*ℓ*rank+4)*rank^ℓ) {square A B C D (dword f a s)} := by
  obtain ⟨p,hp⟩ := balanced p₀ s f.small hb
  have hi := dword_grid ht a p s hp
  cases h : direct s
  · have he : turnW (dword f a s) = wick (sidevec p s true T a) (sidevec p s false T a) := by
      funext x y z v
      simpa only [turnW,h,Bool.false_eq_true,if_false] using hi x v z y
    rw [square_swap,he]
    exact square_runs (gridEq q p) (tile p s true) (tile p s false) hf a haG _ _ _ _
      (fun x i j => hA x j i) (fun x i j => hD x j i) (fun x i j => hC x j i) (fun x i j => hB x j i)
  · have he : dword f a s = wick (sidevec p s true T a) (sidevec p s false T a) := by
      funext x y z v
      simpa only [h,if_true] using hi x y z v
    rw [he]
    exact square_runs (gridEq q p) (tile p s true) (tile p s false) hf a haG _ _ _ _ hA hB hC hD

def price (W U b rank ℓ : ℕ) := (channels W)^(span U b ℓ)*((12*ℓ*rank+4)*rank^ℓ+1)

def slab (ℓ U b : ℕ) : Slab ℓ U b (span U b ℓ) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

theorem quad_runs (E : Engine K N H W b r U rank) (a : K →+* R) (haG : ∀ x, a x ∈ G)
    (h : d = span U b ℓ) (A B C D : Table (Words (side N) d) R)
    (hA : ∀ x i j, A x i j ∈ G) (hB : ∀ x i j, B x i j ∈ G)
    (hC : ∀ x i j, C x i j ∈ G) (hD : ∀ x i j, D x i j ∈ G) :
    Runs G (price W U b rank ℓ) {quad A B C D} := by
  subst d
  rw [← square_quad,dword_sum E.f a,square_sum A B C D (dword E.f a)]
  have hz : (0:R) ∈ G := by simpa using haG 0
  simpa only [Fintype.card_fun,chan_card,Fintype.card_fin,price,channels] using
    Runs.sumAll _ hz (fun s => dword_runs E.valid E.fast E.hb a haG (slab ℓ U b) s A B C D hA hB hC hD)

end HC4
end

/- Part: Behrend -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {L X J : Type} {N n d : ℕ}

namespace Label
variable (t : Label J L) {x y : J}
theorem ab (ha : t.a x=t.a y) (hb : t.b x=t.b y) : x=y :=
  (t.force x y y ha hb rfl).1
theorem ac (ha : t.a x=t.a y) (hc : t.c x=t.c y) : x=y :=
  (t.force x y x ha rfl hc.symm).1
theorem bc (hb : t.b x=t.b y) (hc : t.c x=t.c y) : x=y :=
  (t.force x x y rfl hb hc).2

def sub (e : X ↪ J) : Label X L where
  a x := t.a (e x)
  b x := t.b (e x)
  c x := t.c (e x)
  force x y z hx hy hz :=
    let he := t.force (e x) (e y) (e z) hx hy hz
    ⟨e.injective he.1,e.injective he.2⟩
end Label

def energy (v : Words N d) := ∑ i, (v i).val^2

theorem sphere (x y z : Words N d) (hx : energy x = energy z) (hy : energy y = energy z)
    (h : ∀ i, (x i).val + (y i).val = 2*(z i).val) :
    x=y ∧ y=z := by
  let f := fun i => 4*(z i).val^2
  let g := fun i => 2*(x i).val^2 + 2*(y i).val^2
  have hs : ∑ i, f i = ∑ i, g i := by
    simp only [f,g, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold energy at *
    omega
  have hle : ∀ i ∈ univ, f i ≤ g i := by
    intro i _
    have he := congrArg (fun n : ℕ => n^2) (h i)
    dsimp [f,g] at *
    rcases le_total (x i).val (y i).val with hxy|hxy <;> nlinarith
  have he (i : Fin d) : (x i).val = (y i).val := by
    have h' := (Finset.sum_eq_sum_iff_of_le hle).mp hs i (mem_univ _)
    have he := congrArg (fun n : ℕ => n^2) (h i)
    dsimp [f,g] at *
    by_contra hne
    rcases lt_or_gt_of_ne hne with heq|heq <;> nlinarith
  exact ⟨funext (fun i => Fin.ext (he i)),funext (fun i => Fin.ext (by have := h i; have := he i; omega))⟩

abbrev MatchType (N d u : ℕ) :=
  {x : Words N d × Words N d // energy x.2 = u}

def behrend (N d u : ℕ) : Label (MatchType N d u) (Words (3*N) d) where
  a x i := ⟨(x.val.1 i).val, by have := (x.val.1 i).isLt; omega⟩
  b x i := ⟨(x.val.1 i).val+(x.val.2 i).val, by
    have := (x.val.1 i).isLt; have := (x.val.2 i).isLt; omega⟩
  c x i := ⟨(x.val.1 i).val+2*(x.val.2 i).val, by
    have := (x.val.1 i).isLt; have := (x.val.2 i).isLt; omega⟩
  force x y z ha hb hc := by
    have ha' (i : Fin d) : (x.val.1 i).val = (y.val.1 i).val := congrArg (@Fin.val (3*N)) (congrFun ha i)
    have hb' (i : Fin d) : (x.val.1 i).val+(x.val.2 i).val =
        (z.val.1 i).val+(z.val.2 i).val := congrArg Fin.val (congrFun hb i)
    have hc' (i : Fin d) : (y.val.1 i).val+2*(y.val.2 i).val =
        (z.val.1 i).val+2*(z.val.2 i).val := congrArg Fin.val (congrFun hc i)
    have hv : ∀ i : Fin d, (x.val.2 i).val+(z.val.2 i).val = 2*(y.val.2 i).val := by
      intro i
      have := ha' i; have := hb' i; have := hc' i; omega
    obtain ⟨hx,hz⟩ := sphere _ _ _ (x.property.trans y.property.symm)
      (z.property.trans y.property.symm) hv
    have hh : y.val.1 = z.val.1 := by
      funext i
      have h := hc' i
      rw [hz] at h
      exact Fin.ext (by omega)
    exact ⟨Subtype.ext (Prod.ext (funext (fun i => Fin.ext (ha' i))) (hx.trans hz)),
      Subtype.ext (Prod.ext hh hz.symm)⟩

lemma sizable_fiber {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] [Nonempty B] (g : A → B)
    (h : Fintype.card B*n ≤ Fintype.card A) :
    ∃ b : B, n ≤ Fintype.card {a // g a = b} := by
  by_contra! hh
  apply (not_lt.mpr h)
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv g), Fintype.card_sigma]
  simpa using (Finset.sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hh i))

lemma polynomial_room (h : 2*N^2+3 ≤ d) : d*N^2+1 ≤ 2^d := by
  refine le_trans ?_ (Nat.choose_le_two_pow d 2)
  rw [Nat.choose_two_right]
  have hd : 2*(N^2+1) ≤ d-1 := by omega
  have hl := Nat.mul_le_mul_left d hd
  rw [Nat.mul_comm 2, ← Nat.mul_assoc] at hl
  have hr : d*N^2 + 1 ≤ d*(N^2+1) := by nlinarith
  omega

theorem label_exists (N n d : ℕ) (hd : 2*N^2+3 ≤ d) (hn : n ≤ seed N ^ d) :
    Nonempty (Label (Fin n) (Words (3*N) d)) := by
  let f : Words N d × Words N d → Fin (d*N^2+1) :=
    fun x => ⟨energy x.2, by
      have hs := Finset.sum_le_sum (s:=univ)
        (fun i _ => Nat.pow_le_pow_left (x.2 i).isLt.le 2)
      have he : energy x.2 ≤ d*N^2 := by simpa [energy] using hs
      omega⟩
  have hc : Fintype.card (Fin (d*N^2+1))*n ≤ Fintype.card (Words N d × Words N d) := by
    rw [Fintype.card_fin,Fintype.card_prod,card_words]
    refine (Nat.mul_le_mul (polynomial_room hd) hn).trans ?_
    rw [← mul_pow,← mul_pow,← sq]
    exact Nat.pow_le_pow_left (show 2*seed N ≤ N^2 by unfold seed; omega) _
  obtain ⟨u,hu⟩ := sizable_fiber f hc
  let equiv : MatchType N d u.val ≃ {x // f x = u} :=
    Equiv.subtypeEquivRight (fun x => by
      change (f x).val = u.val ↔ f x = u
      exact Fin.ext_iff.symm)
  obtain ⟨e⟩ : Nonempty (Fin n ↪ MatchType N d u.val) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_congr equiv, Fintype.card_fin]
    exact hu
  exact ⟨(behrend N d u.val).sub e⟩

end HC4
end

/- Part: Reduction -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false
variable {J L X R : Type} [CommRing R]

namespace Label
variable (t : Label J L) (e : (L × L) ↪ X)

def all : Corners J → Tuple6 X
  | (u,v,w,z) => (t.k₀ e u z, t.j₀ e v w, t.a₀ e u w, t.i₀ e u v, t.b₀ e v z, t.l₀ e w z)

lemma α_inj : Function.Injective (t.α e) := by
  rintro ⟨u,v,w⟩ ⟨u',v',w'⟩ h
  simp only [α,a₀,i₀,j₀, Prod.mk.injEq,e.injective.eq_iff] at h
  exact Prod.ext (t.ab h.2.1.1 h.1.1) (Prod.ext (t.ab h.2.1.2 h.2.2.1) (t.ab h.1.2 h.2.2.2))

lemma β_inj : Function.Injective (t.β e) := by
  rintro ⟨u,v,z⟩ ⟨u',v',z'⟩ h
  simp only [β,b₀,i₀,k₀, Prod.mk.injEq,e.injective.eq_iff] at h
  exact Prod.ext (t.ac h.2.1.1 h.2.2.1) (Prod.ext (t.ac h.2.1.2 h.1.1) (t.ab h.2.2.2 h.1.2))

lemma γ_inj : Function.Injective (t.γ e) := by
  rintro ⟨u,w,z⟩ ⟨u',w',z'⟩ h
  simp only [γ,a₀,l₀,k₀, Prod.mk.injEq,e.injective.eq_iff] at h
  exact Prod.ext (t.bc h.1.1 h.2.2.1) (Prod.ext (t.ac h.1.2 h.2.1.1) (t.ac h.2.2.2 h.2.1.2))

lemma δ_inj : Function.Injective (t.δ e) := by
  rintro ⟨v,w,z⟩ ⟨v',w',z'⟩ h
  simp only [δ,b₀,l₀,j₀, Prod.mk.injEq,e.injective.eq_iff] at h
  exact Prod.ext (t.bc h.2.2.1 h.1.1) (Prod.ext (t.bc h.2.2.2 h.2.1.1) (t.bc h.1.2 h.2.1.2))

lemma all_inj : Function.Injective (t.all e) := by
  rintro ⟨u,v,w,z⟩ ⟨u',v',w',z'⟩ h
  simp only [all, Prod.mk.injEq] at h
  have h₁ := t.α_inj e (show t.α e (u,v,w) = t.α e (u',v',w') from Prod.ext
    h.2.2.1 (Prod.ext h.2.2.2.1 h.2.1))
  have h₂ := t.β_inj e (show t.β e (u,v,z) = t.β e (u',v',z') from Prod.ext
    h.2.2.2.2.1 (Prod.ext h.2.2.2.1 h.1))
  simp only [Prod.mk.injEq] at *
  exact ⟨h₁.1,h₁.2.1,h₁.2.2,h₂.2.2⟩

theorem consistent (k j a i b l : X)
    (h₀ : (a,i,j) ∈ Set.range (t.α e)) (h₁ : (b,i,k) ∈ Set.range (t.β e))
    (h₂ : (a,l,k) ∈ Set.range (t.γ e)) (h₃ : (b,l,j) ∈ Set.range (t.δ e)) :
    (k,j,a,i,b,l) ∈ Set.range (t.all e) := by
  obtain ⟨⟨u,v,w⟩,h₀⟩ := h₀
  obtain ⟨⟨p,q,z⟩,h₁⟩ := h₁
  obtain ⟨⟨c,d,r⟩,h₂⟩ := h₂
  obtain ⟨⟨s,h,m⟩,h₃⟩ := h₃
  simp only [α,β,γ,δ,Prod.mk.injEq] at h₀ h₁ h₂ h₃
  have hi := Prod.mk.inj (e.injective (h₀.2.1.trans h₁.2.1.symm))
  have ha := Prod.mk.inj (e.injective (h₀.1.trans h₂.1.symm))
  have hj := Prod.mk.inj (e.injective (h₀.2.2.trans h₃.2.2.symm))
  have hk := Prod.mk.inj (e.injective (h₁.2.2.trans h₂.2.2.symm))
  have hb := Prod.mk.inj (e.injective (h₁.1.trans h₃.1.symm))
  have hl := Prod.mk.inj (e.injective (h₂.2.1.trans h₃.2.1.symm))
  obtain ⟨rfl,rfl⟩ := t.force u p c hi.1 ha.1 hk.1
  obtain ⟨rfl,rfl⟩ := t.force v q s hi.2 hj.1 hb.1
  obtain ⟨rfl,rfl⟩ := t.force w d h ha.2 hj.2 hl.1
  obtain ⟨rfl,rfl⟩ := t.force z r m hk.2 hb.2 hl.2
  exact ⟨(u,v,w,z),Prod.ext h₁.2.2 (Prod.ext h₀.2.2 (Prod.ext h₀.1
    (Prod.ext h₀.2.1 (Prod.ext h₁.1 h₂.2.1))))⟩

end Label

def extension (h : Face J → Face X) (A : Table J R) : Table X R :=
  fun x y z => Function.extend h (fun s => A s.1 s.2.1 s.2.2) 0 (x,y,z)

def tetraTerm (A B C D : Table J R) : Corners J → R
  | (u,v,w,z) => (A u v w * B u v z) * (C u w z * D v w z)
def tetra [Fintype J] (A B C D : Table J R) := ∑ s, tetraTerm A B C D s

lemma extension_mem {G : Set R} (h : Face J → Face X) (hh : Function.Injective h)
    (A : Table J R) (hA : ∀ x y z, A x y z ∈ G) (hz : (0:R) ∈ G) (x y z : X) :
    extension h A x y z ∈ G := by
  unfold extension
  by_cases hf : (x,y,z) ∈ Set.range h
  · obtain ⟨s,he⟩ := hf
    rw [← he,hh.extend_apply]
    exact hA _ _ _
  · rw [Function.extend_apply' _ _ _ hf]
    exact hz

theorem tetra_quad [Fintype J] [Fintype X] (t : Label J L) (e : L × L ↪ X)
    (A B C D : Table J R) :
    tetra A B C D = quad (extension (t.α e) A) (extension (t.β e) B)
      (extension (t.γ e) C) (extension (t.δ e) D) := by
  apply Fintype.sum_of_injective (t.all e) (t.all_inj e)
  · rintro ⟨k,j,a,i,b,l⟩ hn
    change (extension (t.α e) A a i j * extension (t.β e) B b i k) *
      (extension (t.γ e) C a l k * extension (t.δ e) D b l j) = 0
    by_cases ha : (a,i,j) ∈ Set.range (t.α e)
    · by_cases hb : (b,i,k) ∈ Set.range (t.β e)
      · by_cases hc : (a,l,k) ∈ Set.range (t.γ e)
        · have hd : (b,l,j) ∉ Set.range (t.δ e) :=
            fun hd => hn (t.consistent e k j a i b l ha hb hc hd)
          simp only [extension,Function.extend_apply' _ _ _ hd,Pi.zero_apply,mul_zero]
        · simp only [extension,Function.extend_apply' _ _ _ hc,Pi.zero_apply,zero_mul,mul_zero]
      · simp only [extension,Function.extend_apply' _ _ _ hb,Pi.zero_apply,zero_mul,mul_zero]
    · simp only [extension,Function.extend_apply' _ _ _ ha,Pi.zero_apply,zero_mul]
  · rintro ⟨u,v,w,z⟩
    change (A u v w * B u v z) * (C u w z * D v w z) =
     (Function.extend (t.α e) (fun s => A s.1 s.2.1 s.2.2) 0 (t.α e (u,v,w)) *
      Function.extend (t.β e) (fun s => B s.1 s.2.1 s.2.2) 0 (t.β e (u,v,z))) *
     (Function.extend (t.γ e) (fun s => C s.1 s.2.1 s.2.2) 0 (t.γ e (u,w,z)) *
      Function.extend (t.δ e) (fun s => D s.1 s.2.1 s.2.2) 0 (t.δ e (v,w,z)))
    rw [(t.α_inj e).extend_apply,(t.β_inj e).extend_apply,
        (t.γ_inj e).extend_apply,(t.δ_inj e).extend_apply]

end HC4
end

/- Part: Rate -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Real
variable {H W N b q r U rank d m n : ℕ} {K : Type} [Field K]
set_option linter.unusedSectionVars false

def step (U b : ℕ) := 10000*U*b
def capacity (N U b : ℕ) := seed N ^ step U b

lemma span_times (U b m : ℕ) : span U b (10000*m) = step U b*m := by
  unfold span step; ring

lemma price_crude (W U b rank m : ℕ) (hr : 0 < rank) :
    price W U b rank (10000*m) ≤
      (120000*rank+5) * (2^m * channels W ^ span U b (10000*m) * rank ^ (10000*m)) := by
  have hl : 1 ≤ rank^(10000*m) := Nat.one_le_pow _ _ hr
  have hk : 12*(10000*m)*rank+5 ≤ (120000*rank+5)*2^m := by
    have hx : m ≤ 2^m := Nat.lt_two_pow_self.le
    have hh : 1 ≤ 2^m := by exact (show 0 < 2^m by positivity)
    nlinarith
  unfold price
  refine (Nat.mul_le_mul_left _
    (show (12*(10000*m)*rank+4)*rank^(10000*m)+1 ≤
      ((120000*rank+5)*2^m)*rank^(10000*m) from
      le_trans (by nlinarith) (Nat.mul_le_mul_right _ hk))).trans (le_of_eq (by ring))

lemma cost_power (E : Engine K N H W b r U rank) (m : ℕ) :
    (((2^m * channels W ^ span U b (10000*m) * rank ^ (10000*m)) : ℕ):ℝ) ≤
      ((capacity N U b ^ m:ℕ):ℝ)^(3.731:ℝ) := by
  have hs := seed_gt E.hN
  have h1 : 0 < seed N := by omega
  have hr := E.hR
  have hw : 0 < channels W := by unfold channels; omega
  have hU := E.hU
  have hb : 0 < b := by have := E.hb; omega
  have hlog : log 2 ≤ log (seed N) := log_le_log (by norm_num) (by exact_mod_cast hs)
  have hspos : 0 ≤ log (seed N) := log_nonneg (by exact_mod_cast h1)
  have hmul : 1 ≤ (U:ℝ)*b := by exact_mod_cast (show 0 < U*b by positivity)
  have hlog' := hlog.trans (le_mul_of_one_le_left hspos hmul)
  unfold capacity
  rw [span_times]
  unfold step
  push_cast
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  simp only [log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left E.save (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg m),
    show 0 ≤ (m:ℝ)*U*b*log (seed N) by positivity]

lemma price_bound (E : Engine K N H W b r U rank) (m : ℕ) :
    (price W U b rank (10000*m):ℝ) ≤ (120000*(rank:ℝ)+5) *
      ((capacity N U b ^ m:ℕ):ℝ)^(3.731:ℝ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost_power E m) (by positivity))
  exact_mod_cast price_crude W U b rank m E.hR

lemma capacity_gt (E : Engine K N H W b r U rank) : 1 < capacity N U b := by
  have hU := E.hU
  have hb : 0 < b := by have := E.hb; omega
  exact one_lt_pow₀ (seed_gt E.hN) (show step U b ≠ 0 by unfold step; positivity)

lemma pack_power (E : Engine K N H W b r U rank) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∃ ℓ : ℕ,
      2*N^2+3 ≤ span U b ℓ ∧ n ≤ seed N ^ span U b ℓ ∧
      (price W U b rank ℓ:ℝ) ≤ C*(n:ℝ)^(3.731:ℝ) := by
  let M := 2*N^2+3
  let g := capacity N U b
  have hg : 1 < g := capacity_gt E
  have hg₀ : 0 < g := by omega
  have hb : 0 < b := by have := E.hb; omega
  have hU := E.hU
  refine ⟨(120000*(rank:ℝ)+5)*((g^M:ℕ):ℝ)^(3.731:ℝ), by positivity,?_⟩
  intro n hn
  let m := M + Nat.log g n
  have hm : M ≤ m := Nat.le_add_right _ _
  have ht : 0 < step U b := by unfold step; positivity
  have hs : seed N ^ span U b (10000*m) = g^m := by
    rw [span_times,pow_mul]
    rfl
  refine ⟨10000*m,?_,?_,?_⟩
  · rw [span_times]
    exact hm.trans (Nat.le_mul_of_pos_left _ ht)
  · rw [hs]
    exact (Nat.lt_pow_succ_log_self hg n).le.trans
      (Nat.pow_le_pow_right hg₀ (by unfold m M; omega))
  · refine (price_bound E m).trans ?_
    have hu : g^m ≤ g^M*n := by
      unfold m
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne')
    rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
      (by positivity)
    exact_mod_cast hu

end HC4
end

/- Part: Tetra -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open HC
variable {H W N b q r U rank d ℓ n : ℕ} {K : Type} [Field K] {R : Type} [CommRing R]
         {G : Set R}
set_option linter.unusedSectionVars false

lemma pairable (N d : ℕ) :
    Nonempty ((Words (3*N) d × Words (3*N) d) ↪ Words (side N) d) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod, card_words, card_words, ← mul_pow, side, sq]

theorem tetra_runs (E : Engine K N H W b r U rank) (a : K →+* R) (haG : ∀ x, a x ∈ G)
    (hd : 2*N^2+3 ≤ span U b ℓ) (hn : n ≤ seed N ^ span U b ℓ)
    (A B C D : Table (Fin n) R)
    (hA : ∀ x i j, A x i j ∈ G) (hB : ∀ x i j, B x i j ∈ G)
    (hC : ∀ x i j, C x i j ∈ G) (hD : ∀ x i j, D x i j ∈ G) :
    Runs G (price W U b rank ℓ) {tetra A B C D} := by
  obtain ⟨t⟩ := label_exists N n _ hd hn
  obtain ⟨e⟩ := pairable N (span U b ℓ)
  have hz : (0:R) ∈ G := by simpa using haG 0
  rw [tetra_quad t e]
  exact quad_runs E a haG rfl _ _ _ _
    (extension_mem _ (t.α_inj e) _ hA hz) (extension_mem _ (t.β_inj e) _ hB hz)
    (extension_mem _ (t.γ_inj e) _ hC hz) (extension_mem _ (t.δ_inj e) _ hD hz)

abbrev Reg (K : Type) (n : ℕ) := K ⊕ Input n

def result (v : Input n → R) := tetra (tab v 0) (tab v 1) (tab v 2) (tab v 3)

lemma result_eq (v : Input n → R) :
    result v = ∑ u, ∑ v', ∑ w, ∑ z,
      (v (0,u,v',w)*v (1,u,v',z)) * (v (2,u,w,z)*v (3,v',w,z)) := by
  simp [result,tetra,tetraTerm,tab,Fintype.sum_prod_type]

lemma result_map {R' : Type} [CommRing R'] (v : Input n → R) (a : R →+* R') :
    a (result v) = result (a ∘ v) := by
  simp only [result_eq, map_sum, map_mul, Function.comp_apply]

def vars (K : Type) [Field K] (n : ℕ) : Input n → MvPolynomial (Input n) K := MvPolynomial.X

def sym (K : Type) [Field K] (n : ℕ) : Reg K n → MvPolynomial (Input n) K :=
  Sum.elim MvPolynomial.C (vars K n)

theorem symbolic (E : Engine K N H W b r U rank)
    (hd : 2*N^2+3 ≤ span U b ℓ) (hn : n ≤ seed N ^ span U b ℓ) :
    ∃ p : Circuit (Reg K n), p.gates ≤ price W U b rank ℓ ∧
      p.eval (sym K n) = result (vars K n) := by
  let x := vars K n
  let G := Set.range (sym K n)
  have h (i : Fin 4) (a b c : Fin n) : tab x i a b c ∈ G := ⟨Sum.inr (i,a,b,c),rfl⟩
  have ha (k : K) : MvPolynomial.C k ∈ G := ⟨Sum.inl k,rfl⟩
  have hr := tetra_runs E MvPolynomial.C ha hd hn _ _ _ _ (h 0) (h 1) (h 2) (h 3)
  exact Circuit.realize hr (sym K n) (by rfl) _ rfl

theorem specialize {p : Circuit (Reg K n)} (hp : p.eval (sym K n) = result (vars K n))
    (a : K →+* R) (v : Input n → R) : p.eval (Sum.elim a v) = result v := by
  let m := MvPolynomial.eval₂Hom a v
  have he := congrArg m hp
  rw [Circuit.natural, result_map] at he
  have hx : (⇑m ∘ vars K n) = v := by
    funext i
    simp [m,vars]
  have hy : (⇑m ∘ sym K n) = Sum.elim a v := by
    funext i
    cases i <;> simp [m,sym,vars]
  rw [hx, hy] at he
  exact he

end HC4
end

/- Part: Sharp -/
noncomputable section
open Finset Fintype
open scoped Classical
namespace HC4
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open HC

/-- A single two-input addition/multiplication circuit on symbolic entries,
over any fixed field. The multiplicative constant can depend on that field. -/
theorem hyperclique_polynomial (K : Type) [Field K] :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∃ p : Circuit (Reg K n),
      (p.gates:ℝ) ≤ C * (n:ℝ)^(3.731:ℝ) ∧
      p.eval (sym K n) = result (vars K n) := by
  obtain ⟨N,H,W,b,r,U,rank,⟨E⟩⟩ := engine_exists K
  obtain ⟨C,hC,hb⟩ := pack_power E
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨ℓ,hd,hcap,hp⟩ := hb n hn
  obtain ⟨p,hs,he⟩ := symbolic E hd hcap
  exact ⟨p,(Nat.cast_le.mpr hs).trans hp,he⟩

/-- Weighted 4-partite tetrahedra in a 3-uniform hypergraph. The circuit is selected
before any of the four weight tables. Its only input symbols besides the entries
are constants from K; every gate is a binary sum or product. -/
theorem weighted_tetrahedra (K : Type) [Field K] :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ p : Circuit (K ⊕ Fin 4 × Fin n × Fin n × Fin n),
      (p.gates:ℝ) ≤ C * (n:ℝ)^(3.731:ℝ) ∧
      ∀ (R : Type) [CommRing R] (a : K →+* R) (v : Fin 4 × Fin n × Fin n × Fin n → R),
        p.eval (Sum.elim a v) =
          ∑ i, ∑ j, ∑ k, ∑ l, (v (0,i,j,k) * v (1,i,j,l)) * (v (2,i,k,l) * v (3,j,k,l)) := by
  obtain ⟨C,hC,hp⟩ := hyperclique_polynomial K
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨p,hs,he⟩ := hp n hn
  exact ⟨p,hs,fun R _ a v => (specialize he a v).trans (result_eq v)⟩

end HC4
end
