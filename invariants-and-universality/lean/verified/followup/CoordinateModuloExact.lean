module
public import LevelDivisionIntegerQuotExact
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
universe u v w

namespace InvariantsUniversality.Coordinates
open scoped BigOperators Classical
open InvariantsUniversality.LevelDivision
noncomputable section

def multiplesSub (A : Type u) [AddCommGroup A] (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom n).range

abbrev Modulo (A : Type u) [AddCommGroup A] (n : ℕ) := A ⧸ multiplesSub A n

def quotientMod (A : Type u) [AddCommGroup A] (n : ℕ) : A →+ Modulo A n :=
  QuotientAddGroup.mk' (multiplesSub A n)

theorem quotientMod_surjective (A : Type u) [AddCommGroup A] (n : ℕ) :
    Function.Surjective (quotientMod A n) :=
  QuotientAddGroup.mk'_surjective _

theorem quotientMod_eq_iff {A : Type u} [AddCommGroup A] {n : ℕ} {x y : A} :
    quotientMod A n x = quotientMod A n y ↔ ∃ z : A, n • z = x - y :=
  QuotientAddGroup.eq_iff_sub_mem

@[simp] theorem quotientMod_killed {A : Type u} [AddCommGroup A] (n : ℕ) (x : Modulo A n) :
    n • x = 0 := by
  obtain ⟨y,rfl⟩ := quotientMod_surjective A n x
  rw [← map_nsmul, ← (quotientMod A n).map_zero]
  exact quotientMod_eq_iff.mpr ⟨y, (sub_zero _).symm⟩

def moduloReduction (A : Type u) [AddCommGroup A] {m n : ℕ} (h : m ∣ n) :
    Modulo A n →+ Modulo A m :=
  QuotientAddGroup.map (multiplesSub A n) (multiplesSub A m) (AddMonoidHom.id _) (by
    obtain ⟨k,rfl⟩ := h
    rintro _ ⟨x,rfl⟩
    exact ⟨k • x, (mul_smul m k x).symm⟩)

@[simp] theorem moduloReduction_quotient {A : Type u} [AddCommGroup A] {m n : ℕ} (h : m ∣ n)
    (x : A) : moduloReduction A h (quotientMod A n x) = quotientMod A m x :=
  rfl

def quotientOfHom {A C : Type*} [AddCommGroup A] [AddCommGroup C] (n : ℕ)
    (f : A →+ C) : Modulo A n →+ Modulo C n :=
  QuotientAddGroup.map (multiplesSub A n) (multiplesSub C n) f (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x, (map_nsmul f n x).symm⟩)

@[simp] theorem quotientOfHom_quotient {A C : Type*} [AddCommGroup A] [AddCommGroup C] (n : ℕ)
    (f : A →+ C) (x : A) : quotientOfHom n f (quotientMod A n x) = quotientMod C n (f x) :=
  rfl

theorem quotientOfHom_surjective {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    (f : A →+ C) {p : ℕ} (h : Function.Surjective (quotientOfHom p f)) (k : ℕ) :
    Function.Surjective (quotientOfHom (p^k) f) := by
  induction k with
  | zero =>
    intro z
    obtain ⟨x,rfl⟩ := quotientMod_surjective C (p^0) z
    refine ⟨0, ?_⟩
    rw [map_zero, ← (quotientMod C (p^0)).map_zero]
    exact quotientMod_eq_iff.mpr ⟨-x, by simp⟩
  | succ k ih =>
    intro z
    obtain ⟨x,rfl⟩ := quotientMod_surjective C (p^(k+1)) z
    obtain ⟨b,hb⟩ := h (quotientMod C p x)
    obtain ⟨a,rfl⟩ := quotientMod_surjective A p b
    rw [quotientOfHom_quotient] at hb
    obtain ⟨y,hy⟩ := quotientMod_eq_iff.mp hb.symm
    obtain ⟨b,hb⟩ := ih (quotientMod C (p^k) y)
    obtain ⟨a',rfl⟩ := quotientMod_surjective A (p^k) b
    rw [quotientOfHom_quotient] at hb
    obtain ⟨w,hw⟩ := quotientMod_eq_iff.mp hb
    refine ⟨quotientMod A (p^(k+1)) (a + p • a'), ?_⟩
    rw [quotientOfHom_quotient]
    apply quotientMod_eq_iff.mpr
    refine ⟨w, ?_⟩
    rw [pow_succ', mul_smul, hw, nsmul_sub, map_add, map_nsmul, hy]
    abel

theorem quotientOfHom_torsionFree_injective {A C : Type*} [AddCommGroup A] [AddCommGroup C]
    (f : A →+ C) {p : ℕ} (hinj : Function.Injective (fun x : C => p • x))
    (h : Function.Injective (quotientOfHom p f)) (k : ℕ) :
    Function.Injective (quotientOfHom (p^k) f) := by
  induction k with
  | zero =>
    intro x y _
    obtain ⟨a,rfl⟩ := quotientMod_surjective A (p^0) x
    obtain ⟨b,rfl⟩ := quotientMod_surjective A (p^0) y
    exact quotientMod_eq_iff.mpr ⟨a-b, by simp⟩
  | succ k ih =>
    intro x y hxy
    obtain ⟨a,rfl⟩ := quotientMod_surjective A (p^(k+1)) x
    obtain ⟨b,rfl⟩ := quotientMod_surjective A (p^(k+1)) y
    simp only [quotientOfHom_quotient] at hxy
    obtain ⟨c,hc⟩ := quotientMod_eq_iff.mp hxy
    have e : quotientMod A p a = quotientMod A p b := h (by
      simp only [quotientOfHom_quotient]
      exact quotientMod_eq_iff.mpr ⟨p^k • c, by rw [← mul_smul, ← pow_succ', hc]⟩)
    obtain ⟨z,hz⟩ := quotientMod_eq_iff.mp e
    have hh : f z = p^k • c := by
      apply hinj
      change p • f z = p • (p^k • c)
      rw [← map_nsmul, hz, map_sub, ← hc, pow_succ', mul_smul]
    have hz' : quotientMod A (p^k) z = quotientMod A (p^k) 0 := ih (by
      simp only [quotientOfHom_quotient, map_zero]
      exact quotientMod_eq_iff.mpr ⟨c, by rw [sub_zero, hh]⟩)
    obtain ⟨w,hw⟩ := quotientMod_eq_iff.mp hz'
    exact quotientMod_eq_iff.mpr ⟨w, by rw [pow_succ', mul_smul, hw, sub_zero, hz]⟩

def assemble {I A : Type*} [AddCommGroup A] (v : I → A) : (I →₀ ℤ) →+ A :=
  (Finsupp.linearCombination ℤ v).toAddMonoidHom

@[simp] theorem assemble_single {I A : Type*} [AddCommGroup A] (v : I → A) (i : I) (z : ℤ) :
    assemble v (Finsupp.single i z) = z • v i :=
  Finsupp.linearCombination_single ℤ z i

theorem killedNat_smul_mod {A : Type*} [AddCommGroup A] {n : ℕ} (hn : ∀ x : A, n • x = 0)
    (c : ℕ) (x : A) : (c % n) • x = c • x := by
  have h := congrArg (fun k : ℕ => k • x) (Nat.mod_add_div c n)
  simpa only [add_nsmul, mul_smul, hn, nsmul_zero, add_zero] using h

@[instance_reducible] def finiteScalarModule (A : Type*) [AddCommGroup A] {n : ℕ} [NeZero n] [Fact (1 < n)]
    (h : ∀ x : A, n • x = 0) : Module (ZMod n) A where
  smul a x := a.val • x
  one_smul x := by
    change ((1 : ZMod n).val) • x = x
    rw [ZMod.val_one, one_nsmul]
  mul_smul a b x := by
    change (a*b).val • x = a.val • (b.val • x)
    rw [ZMod.val_mul, killedNat_smul_mod h, mul_smul]
  smul_zero a := nsmul_zero _
  smul_add a x y := nsmul_add _ _ _
  add_smul a b x := by
    change (a+b).val • x = a.val • x + b.val • x
    rw [ZMod.val_add, killedNat_smul_mod h, add_nsmul]
  zero_smul x := by
    change ((0 : ZMod n).val) • x = 0
    rw [ZMod.val_zero, zero_nsmul]

scoped instance quotientPrimeModule {A : Type*} [AddCommGroup A] (p : ℕ) [Fact p.Prime] :
    Module (ZMod p) (Modulo A p) := by
  let _ : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  exact finiteScalarModule _ (quotientMod_killed p)

theorem quotientPrime_natCast_smul {A : Type*} [AddCommGroup A] {p : ℕ} [Fact p.Prime]
    (n : ℕ) (x : Modulo A p) : (n : ZMod p) • x = n • x := by
  change ((n : ZMod p).val) • x = _
  rw [ZMod.val_natCast, killedNat_smul_mod (quotientMod_killed p)]

theorem quotientPrime_intCast_smul {A : Type*} [AddCommGroup A] {p : ℕ} [Fact p.Prime]
    (n : ℤ) (x : Modulo A p) : (n : ZMod p) • x = n • x := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, natCast_zsmul] using
      quotientPrime_natCast_smul n x
  | negSucc n =>
    rw [show Int.negSucc n = -(n+1 : ℕ) by rfl, Int.cast_neg, Int.cast_natCast, neg_smul,
      quotientPrime_natCast_smul, neg_zsmul, natCast_zsmul]

end
end InvariantsUniversality.Coordinates
#print axioms InvariantsUniversality.Coordinates.quotientOfHom_torsionFree_injective
#print axioms InvariantsUniversality.Coordinates.quotientOfHom_surjective
