module
public import CoordinatePrimePowersExact
public import CoordinateCRTExact
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
universe u v w

namespace InvariantsUniversality.Coordinates
open scoped BigOperators Classical
open InvariantsUniversality.LevelDivision
noncomputable section

abbrev PrimeNat := {p : ℕ // p.Prime}
scoped instance primeNatFact (p : PrimeNat) : Fact p.val.Prime := ⟨p.property⟩

abbrev modPrimeIndex (n : ℕ) (p : n.primeFactors) : PrimeNat :=
  ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩

def primeCoefficientInverses (X : Type*) (n : ℕ) :
    (∀ p : n.primeFactors, Residues X (p.val ^ n.factorization p.val)) →+
      (∀ p : n.primeFactors, Modulo (X →₀ ℤ) (p.val ^ n.factorization p.val)) where
  toFun a p :=
    (coefficientEquiv X _ (Nat.pow_pos (Nat.pos_of_mem_primeFactors p.property))).symm (a p)
  map_zero' := funext (fun _ => map_zero _)
  map_add' _ _ := funext (fun _ => map_add _ _ _)

def combinePrimeResidues (X : Type*) (n : ℕ) (hn : 0 < n) :
    (∀ p : n.primeFactors, Residues X (p.val ^ n.factorization p.val)) →+ Residues X n :=
  (coefficientEquiv X n hn).toAddMonoidHom.comp
    ((primeCRT (X →₀ ℤ) n hn).symm.toAddMonoidHom.comp (primeCoefficientInverses X n))

theorem combinePrimeResidues_spec {X : Type*} {n : ℕ} (hn : 0 < n)
    (a : ∀ p : n.primeFactors, Residues X (p.val ^ n.factorization p.val)) (p : n.primeFactors) :
    reduceResidues X (primeFactorPow_dvd n hn p) (combinePrimeResidues X n hn a) = a p := by
  let hp := Nat.pow_pos (n := n.factorization p.val) (Nat.pos_of_mem_primeFactors p.property)
  let c (q : n.primeFactors) := (coefficientEquiv X _ (Nat.pow_pos
    (Nat.pos_of_mem_primeFactors q.property))).symm (a q)
  change reduceResidues X (primeFactorPow_dvd n hn p)
    (coefficientEquiv X n hn ((primeCRT (X →₀ ℤ) n hn).symm c)) = _
  rw [coefficientEquiv_reduce hp hn]
  have e := congrFun ((primeCRT (X →₀ ℤ) n hn).apply_symm_apply c) p
  rw [primeCRT_apply] at e
  rw [e]
  exact (coefficientEquiv X _ hp).apply_symm_apply (a p)

theorem primeResidues_ext {X : Type*} {n : ℕ} (hn : 0 < n) {a b : Residues X n}
    (h : ∀ p : n.primeFactors, reduceResidues X (primeFactorPow_dvd n hn p) a =
      reduceResidues X (primeFactorPow_dvd n hn p) b) : a = b := by
  obtain ⟨u,rfl⟩ := (coefficientEquiv X n hn).surjective a
  obtain ⟨v,rfl⟩ := (coefficientEquiv X n hn).surjective b
  congr 1
  apply (primeCRT (X →₀ ℤ) n hn).injective
  funext p
  specialize h p
  rw [primeCRT_apply, primeCRT_apply]
  simp only [coefficientEquiv_reduce (Nat.pow_pos (Nat.pos_of_mem_primeFactors p.property)) hn] at h
  exact (coefficientEquiv X _ _).injective h

structure PrimeLiftFamily (A : Type u) (X : Type v) [AddCommGroup A] where
  index : PrimeNat → Type u
  basis : ∀ p : PrimeNat, Module.Basis (index p) (ZMod p.val) (Modulo A p.val)
  lift : (p : PrimeNat) → index p → A
  lifted : ∀ p i, quotientMod A p.val (lift p i) = basis p i
  label : ∀ p, index p ↪ X

def powerRead {A : Type u} {X : Type v} [AddCommGroup A] (hA : TorsionFreeByPositive A)
    (b : PrimeLiftFamily A X) (p : PrimeNat) (k : ℕ) : A →+ Residues X (p.val^k) :=
  (Finsupp.mapDomain.addMonoidHom (b.label p)).comp
    ((liftedBasisPower hA (b.basis p) (b.lift p) (b.lifted p) k).toAddMonoidHom.comp
      (quotientMod A (p.val^k)))

theorem reduceResidues_mapDomain {I X : Type*} {m n : ℕ} (h : m ∣ n) (e : I → X)
    (z : Residues I n) :
    reduceResidues X h (Finsupp.mapDomain e z) = Finsupp.mapDomain e (reduceResidues I h z) := by
  exact (DFunLike.congr_fun (Finsupp.mapDomain.addMonoidHom_comp_mapRange e
    (ZMod.castHom h (ZMod m)).toAddMonoidHom) z).symm

theorem powerRead_reduce {A : Type u} {X : Type v} [AddCommGroup A]
    (hA : TorsionFreeByPositive A) (b : PrimeLiftFamily A X) (p : PrimeNat)
    {k l : ℕ} (hkl : k ≤ l) (x : A) :
    reduceResidues X (pow_dvd_pow p.val hkl) (powerRead hA b p l x) = powerRead hA b p k x := by
  simp only [powerRead, AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply,
    AddEquiv.coe_toAddMonoidHom, reduceResidues_mapDomain]
  rw [liftedBasisPower_coherent hA (b.basis p) _ (b.lifted p) hkl, moduloReduction_quotient]

def gluedRead {A : Type u} {X : Type v} [AddCommGroup A] (hA : TorsionFreeByPositive A)
    (b : PrimeLiftFamily A X) (n : ℕ) (hn : 0 < n) : A →+ Residues X n :=
  (combinePrimeResidues X n hn).comp
    { toFun := fun x p => powerRead hA b (modPrimeIndex n p) (n.factorization p.val) x
      map_zero' := funext (fun _ => map_zero _)
      map_add' := fun x y => funext (fun p => map_add (powerRead hA b (modPrimeIndex n p) _) x y) }

theorem gluedRead_spec {A : Type u} {X : Type v} [AddCommGroup A]
    (hA : TorsionFreeByPositive A) (b : PrimeLiftFamily A X) (n : ℕ) (hn : 0 < n) (x : A)
    (p : n.primeFactors) :
    reduceResidues X (primeFactorPow_dvd n hn p) (gluedRead hA b n hn x) =
      powerRead hA b (modPrimeIndex n p) (n.factorization p.val) x :=
  combinePrimeResidues_spec hn _ p

theorem gluedRead_coherent {A : Type u} {X : Type v} [AddCommGroup A]
    (hA : TorsionFreeByPositive A) (b : PrimeLiftFamily A X) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) (x : A) :
    reduceResidues X h (gluedRead hA b n hn x) = gluedRead hA b m hm x := by
  apply primeResidues_ext hm
  intro p
  let P : n.primeFactors := ⟨p.val, Nat.primeFactors_mono h hn.ne' p.property⟩
  have e : m.factorization p.val ≤ n.factorization p.val :=
    (Nat.factorization_le_iff_dvd hm.ne' hn.ne').mpr h p.val
  have he := reduceResidues_trans (pow_dvd_pow p.val e) (primeFactorPow_dvd n hn P)
    (gluedRead hA b n hn x)
  calc
    _ = reduceResidues X (pow_dvd_pow p.val e)
        (reduceResidues X (primeFactorPow_dvd n hn P) (gluedRead hA b n hn x)) :=
      (reduceResidues_trans (primeFactorPow_dvd m hm p) h (gluedRead hA b n hn x)).trans he.symm
    _ = reduceResidues X (pow_dvd_pow p.val e)
        (powerRead hA b (modPrimeIndex n P) (n.factorization p.val) x) :=
      congrArg (reduceResidues X (pow_dvd_pow p.val e)) (gluedRead_spec hA b n hn x P)
    _ = powerRead hA b (modPrimeIndex m p) (m.factorization p.val) x :=
      powerRead_reduce hA b (modPrimeIndex m p) e x
    _ = _ := (gluedRead_spec hA b m hm x p).symm

def homToR {A : Type u} {X : Type v} [AddCommGroup A] (hA : TorsionFreeByPositive A)
    (b : PrimeLiftFamily A X) : A →+ FactorialCompletion X where
  toFun x := ⟨fun n => gluedRead hA b (Nat.factorial n) (Nat.factorial_pos n) x,
    fun m n h => gluedRead_coherent hA b (Nat.factorial_pos m) (Nat.factorial_pos n)
      (Nat.factorial_dvd_factorial h) x⟩
  map_zero' := Subtype.ext (funext (fun _ => map_zero _))
  map_add' x y := Subtype.ext (funext (fun _ => map_add _ x y))

theorem homToR_modulo {A : Type u} {X : Type v} [AddCommGroup A] (hA : TorsionFreeByPositive A)
    (b : PrimeLiftFamily A X) (n : ℕ) (hn : 0 < n) (x : A) :
    reduce X n hn (homToR hA b x) = gluedRead hA b n hn x :=
  gluedRead_coherent hA b hn (Nat.factorial_pos n) (Nat.dvd_factorial hn le_rfl) x

def choosePrimeLiftFamily (A X : Type u) [AddCommGroup A]
    (h : Cardinal.mk A ≤ Cardinal.mk X) : PrimeLiftFamily A X where
  index p := Module.Basis.ofVectorSpaceIndex (ZMod p.val) (Modulo A p.val)
  basis p := Module.Basis.ofVectorSpace _ _
  lift p i := (quotientMod_surjective A p.val (Module.Basis.ofVectorSpace _ _ i)).choose
  lifted p i := (quotientMod_surjective A p.val (Module.Basis.ofVectorSpace _ _ i)).choose_spec
  label p := by
    let I := Module.Basis.ofVectorSpaceIndex (ZMod p.val) (Modulo A p.val)
    have h₁ : Cardinal.mk I ≤ Cardinal.mk (Modulo A p.val) :=
      Cardinal.mk_le_of_injective (Subtype.val_injective (p := I))
    have h₂ : Cardinal.mk (Modulo A p.val) ≤ Cardinal.mk A :=
      Cardinal.mk_le_of_surjective (quotientMod_surjective A p.val)
    exact ((Cardinal.le_def I X).mp (h₁.trans (h₂.trans h))).some

end
end InvariantsUniversality.Coordinates
#print axioms InvariantsUniversality.Coordinates.homToR_modulo
#print axioms InvariantsUniversality.Coordinates.choosePrimeLiftFamily
