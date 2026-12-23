module
public import CoordinateModuloExact
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section
universe u v w

namespace InvariantsUniversality.Coordinates
open scoped BigOperators Classical
noncomputable section

theorem integerBezout {m n : ℕ} (h : m.Coprime n) :
    (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
  have e := Nat.gcd_eq_gcd_ab m n
  rw [h.gcd_eq_one, Nat.cast_one] at e
  exact e.symm

theorem multiplesSub_dvd {A : Type*} [AddCommGroup A] {m n : ℕ} (h : m ∣ n) :
    multiplesSub A n ≤ multiplesSub A m := by
  obtain ⟨k,rfl⟩ := h
  rintro _ ⟨x,rfl⟩
  exact ⟨k • x, (mul_smul m k x).symm⟩

theorem multiplesSub_coprime_pair {A : Type*} [AddCommGroup A] {m n : ℕ} (h : m.Coprime n)
    (x : A) : x ∈ multiplesSub A (m*n) ↔ x ∈ multiplesSub A m ∧ x ∈ multiplesSub A n := by
  constructor
  · intro hx
    exact ⟨multiplesSub_dvd (dvd_mul_right m n) hx,
      multiplesSub_dvd (dvd_mul_left n m) hx⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    change m • a = x at ha
    change n • b = x at hb
    refine ⟨m.gcdA n • b + m.gcdB n • a, ?_⟩
    change (m*n) • (_ : A) = x
    have h₁ : (m*n) • (m.gcdA n • b) = ((m : ℤ)*m.gcdA n) • x := by
      rw [← natCast_zsmul, Int.natCast_mul, ← mul_zsmul, ← hb, ← natCast_zsmul, ← mul_zsmul]
      congr 1
      ring
    have h₂ : (m*n) • (m.gcdB n • a) = ((n : ℤ)*m.gcdB n) • x := by
      rw [← natCast_zsmul, Int.natCast_mul, ← mul_zsmul, ← ha, ← natCast_zsmul, ← mul_zsmul]
      congr 1
      ring
    rw [nsmul_add, h₁, h₂, ← add_zsmul, integerBezout h, one_zsmul]

theorem coprime_representatives {A : Type*} [AddCommGroup A] {m n : ℕ} (h : m.Coprime n)
    (x y : A) : ∃ z : A, quotientMod A m z = quotientMod A m x ∧
      quotientMod A n z = quotientMod A n y := by
  let a := (m : ℤ) * m.gcdA n
  let b := (n : ℤ) * m.gcdB n
  have hab : a+b=1 := integerBezout h
  refine ⟨a • y+b • x, ?_, ?_⟩
  · have h₀ (z : Modulo A m) : a • z = 0 := by
      change ((m : ℤ)*m.gcdA n) • z = 0
      rw [Int.mul_comm, mul_zsmul, natCast_zsmul, quotientMod_killed, smul_zero]
    have hh : b • quotientMod A m x = quotientMod A m x := by
      calc
        b • quotientMod A m x = (a+b) • quotientMod A m x := by rw [add_zsmul, h₀, zero_add]
        _ = _ := by rw [hab, one_zsmul]
    rw [map_add, map_zsmul, map_zsmul, h₀, zero_add, hh]
  · have h₀ (z : Modulo A n) : b • z = 0 := by
      change ((n : ℤ)*m.gcdB n) • z = 0
      rw [Int.mul_comm, mul_zsmul, natCast_zsmul, quotientMod_killed, smul_zero]
    have hh : a • quotientMod A n y = quotientMod A n y := by
      calc
        a • quotientMod A n y = (a+b) • quotientMod A n y := by rw [add_zsmul, h₀, add_zero]
        _ = _ := by rw [hab, one_zsmul]
    rw [map_add, map_zsmul, map_zsmul, h₀, add_zero, hh]

theorem multiplesSub_finset_coprime {I A : Type*} [AddCommGroup A] (d : I → ℕ) (s : Finset I)
    (h : (s : Set I).Pairwise (fun i j => (d i).Coprime (d j))) (x : A) :
    x ∈ multiplesSub A (∏ i ∈ s, d i) ↔ ∀ i ∈ s, x ∈ multiplesSub A (d i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, iff_true]
    exact ⟨x, one_nsmul x⟩
  | insert a s ha ih =>
    have hs : (s : Set I).Pairwise (fun i j => (d i).Coprime (d j)) :=
      h.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    have hc : (d a).Coprime (∏ i ∈ s, d i) := Nat.Coprime.prod_right (fun j hj =>
      h (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) (fun e => ha (e.symm ▸ hj)))
    rw [Finset.prod_insert ha, multiplesSub_coprime_pair hc, ih hs]
    simp only [Finset.mem_insert, or_imp, forall_and, forall_eq]

theorem finset_coprime_representatives {I A : Type*} [AddCommGroup A] (d : I → ℕ) (s : Finset I)
    (h : (s : Set I).Pairwise (fun i j => (d i).Coprime (d j)))
    (v : ∀ i : s, Modulo A (d i.val)) :
    ∃ z : A, ∀ i : s, quotientMod A (d i.val) z = v i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun i => (Finset.notMem_empty i.val i.property).elim⟩
  | insert a s ha ih =>
    have hs : (s : Set I).Pairwise (fun i j => (d i).Coprime (d j)) :=
      h.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    have hc : (d a).Coprime (∏ i ∈ s, d i) := Nat.Coprime.prod_right (fun j hj =>
      h (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) (fun e => ha (e.symm ▸ hj)))
    obtain ⟨x,hx⟩ := quotientMod_surjective A (d a) (v ⟨a,Finset.mem_insert_self _ _⟩)
    obtain ⟨y,hy⟩ := ih hs (fun i => v ⟨i.val,Finset.mem_insert_of_mem i.property⟩)
    obtain ⟨z, hz₀, hz₁⟩ := coprime_representatives hc x y
    refine ⟨z, ?_⟩
    rintro ⟨j,hj⟩
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hz₀.trans hx
    · have hr := congrArg (moduloReduction A (Finset.dvd_prod_of_mem d hj')) hz₁
      simp only [moduloReduction_quotient] at hr
      exact hr.trans (hy ⟨j,hj'⟩)

theorem primeFactorPow_dvd (n : ℕ) (hn : 0 < n) (p : n.primeFactors) :
    p.val ^ n.factorization p.val ∣ n := by
  exact (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) p.property).trans
    (Nat.prod_primeFactors_pow_factorization hn.ne').symm.dvd

theorem primeFactorPow_dvd_coherent {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m ∣ n)
    (p : ℕ) : p ^ m.factorization p ∣ p ^ n.factorization p :=
  pow_dvd_pow p ((Nat.factorization_le_iff_dvd hm.ne' hn.ne').mpr h p)

def primeCRTMap (A : Type*) [AddCommGroup A] (n : ℕ) (hn : 0 < n) :
    Modulo A n →+ (∀ p : n.primeFactors, Modulo A (p.val ^ n.factorization p.val)) where
  toFun z p := moduloReduction A (primeFactorPow_dvd n hn p) z
  map_zero' := funext (fun p => (moduloReduction A (primeFactorPow_dvd n hn p)).map_zero)
  map_add' x y := funext (fun p => (moduloReduction A (primeFactorPow_dvd n hn p)).map_add x y)

theorem primeFactors_pairwise (n : ℕ) : (n.primeFactors : Set ℕ).Pairwise
    (fun i j => (i ^ n.factorization i).Coprime (j ^ n.factorization j)) := by
  intro i hi j hj h
  exact n.pairwise_coprime_pow_primeFactors_factorization
    (show (⟨i,hi⟩ : n.primeFactors) ≠ ⟨j,hj⟩ from fun e => h (congrArg Subtype.val e))

theorem primeCRTMap_bijective (A : Type*) [AddCommGroup A] (n : ℕ) (hn : 0 < n) :
    Function.Bijective (primeCRTMap A n hn) := by
  constructor
  · intro a b h
    obtain ⟨x,rfl⟩ := quotientMod_surjective A n a
    obtain ⟨y,rfl⟩ := quotientMod_surjective A n b
    apply quotientMod_eq_iff.mpr
    change x-y ∈ multiplesSub A n
    have hprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn.ne'
    nth_rw 1 [hprod]
    apply (multiplesSub_finset_coprime (fun p => p ^ n.factorization p) n.primeFactors
      (primeFactors_pairwise n) (x-y)).mpr
    intro p hp
    exact quotientMod_eq_iff.mp (congrFun h ⟨p,hp⟩)
  · intro a
    obtain ⟨z,hz⟩ := finset_coprime_representatives (fun p => p ^ n.factorization p)
      n.primeFactors (primeFactors_pairwise n) a
    exact ⟨quotientMod A n z,funext hz⟩

def primeCRT (A : Type*) [AddCommGroup A] (n : ℕ) (hn : 0 < n) :
    Modulo A n ≃+ (∀ p : n.primeFactors, Modulo A (p.val ^ n.factorization p.val)) :=
  AddEquiv.ofBijective (primeCRTMap A n hn) (primeCRTMap_bijective A n hn)

@[simp] theorem primeCRT_apply {A : Type*} [AddCommGroup A] (n : ℕ) (hn : 0 < n)
    (x : Modulo A n) (p : n.primeFactors) :
    primeCRT A n hn x p = moduloReduction A (primeFactorPow_dvd n hn p) x := rfl

theorem primeCRT_natural {A C : Type*} [AddCommGroup A] [AddCommGroup C] (n : ℕ)
    (hn : 0 < n) (f : A →+ C) (x : Modulo A n) (p : n.primeFactors) :
    primeCRT C n hn (quotientOfHom n f x) p =
      quotientOfHom (p.val ^ n.factorization p.val) f (primeCRT A n hn x p) := by
  obtain ⟨z,rfl⟩ := quotientMod_surjective A n x
  rfl

end
end InvariantsUniversality.Coordinates
#print axioms InvariantsUniversality.Coordinates.primeCRT
