module
public import CycleMixed
public import CoordinateTorsionFreeCompletionExact
public import CoordinateModularTorsionCompletionExact
public import MixedCyclicGuestFrameExact

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical DirectSum Cardinal Coordinates
open Function Coordinates IU.Root.Ch17.JointGroups
noncomputable section

/-! §16.2.6, adic records. Keep the lifts for different primes distinct.
Reduce at each prime power in its own mixed basis, include the resulting
coordinates in the common direct sum, and combine by CRT. -/

variable (A : Type) [AddCommGroup A]

abbrev GuestIndex := Σ p : PrimeNat, (mixedPrimeBasis A p.val).index

def guestOrder (i : GuestIndex A) : ℕ := (mixedPrimeBasis A i.1.val).order i.2

def guestVector (i : GuestIndex A) : A := (mixedPrimeBasis A i.1.val).lift i.2

theorem guestKilled (i : GuestIndex A) : guestOrder A i • guestVector A i = 0 :=
  (mixedPrimeBasis A i.1.val).killed i.2

abbrev guestSource : CyclicSum (guestOrder A) →+ A :=
  cyclicAssemble (guestVector A) (guestKilled A)

theorem guestSmall {K : Type} (hk : ℵ₀ ≤ #K) (hA : #A ≤ #K) :
    #(GuestIndex A) ≤ #K := by
  let e (p : PrimeNat) := ((Cardinal.le_def _ _).mp (mixedPrimeBasis A p.val).index_small).some
  have hi : Injective (fun i : GuestIndex A => (i.1, e i.1 i.2)) := by
    rintro ⟨p,i⟩ ⟨q,j⟩ h
    have hp : p = q := congrArg Prod.fst h
    subst q
    have he : i = j := (e p).injective (congrArg Prod.snd h)
    rw [he]
  apply (Cardinal.mk_le_of_injective hi).trans
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_mul' (Cardinal.mk_le_aleph0.trans hk) hA).trans_eq (Cardinal.mul_eq_self hk)

namespace GuestResidues

abbrev SumGroup := CyclicSum (guestOrder A)

/-- The summands for one prime, including the free letters. -/
def includePrime (p : PrimeNat) :
    CyclicSum (mixedPrimeBasis A p.val).order →+ SumGroup A :=
  cyclicAssemble (n := (mixedPrimeBasis A p.val).order)
    (fun i => cyclicGenerator (guestOrder A) ⟨p,i⟩) (by
      intro i
      change guestOrder A ⟨p,i⟩ • cyclicGenerator (guestOrder A) ⟨p,i⟩ = 0
      rw [cyclicGenerator, ← map_nsmul, cyclicCoeff_killed, map_zero])

theorem source_include (p : PrimeNat) :
    (guestSource A).comp (includePrime A p) = (mixedPrimeBasis A p.val).hom := by
  apply cyclicSum_hom_ext (mixedPrimeBasis A p.val).order
  intro i
  let z := cyclicGenerator (mixedPrimeBasis A p.val).order i
  change guestSource A (includePrime A p z) = (mixedPrimeBasis A p.val).hom z
  rw [includePrime, cyclicAssemble_generator, guestSource, cyclicAssemble_generator,
    MixedPrimeLift.hom, cyclicAssemble_generator]
  rfl

/-- Invert the prime power comparison on the summands for p alone. -/
def localRead (p : PrimeNat) (k : ℕ) :
    A →+ Modulo (CyclicSum (mixedPrimeBasis A p.val).order) (p.val^k) :=
  ((mixedPrimeBasis A p.val).powerEquiv k).symm.toAddMonoidHom.comp (quotientMod A (p.val^k))

theorem localRead_spec (p : PrimeNat) (k : ℕ) (x : A) :
    quotientOfHom (p.val^k) (mixedPrimeBasis A p.val).hom (localRead A p k x) =
      quotientMod A (p.val^k) x :=
  ((mixedPrimeBasis A p.val).powerEquiv k).apply_symm_apply _

def primeRead (p : PrimeNat) (k : ℕ) : A →+ Modulo (SumGroup A) (p.val^k) :=
  (quotientOfHom (p.val^k) (includePrime A p)).comp (localRead A p k)

theorem primeRead_spec (p : PrimeNat) (k : ℕ) (x : A) :
    quotientOfHom (p.val^k) (guestSource A) (primeRead A p k x) =
      quotientMod A (p.val^k) x := by
  change (quotientOfHom (p.val^k) (guestSource A)).comp
    (quotientOfHom (p.val^k) (includePrime A p)) (localRead A p k x) = _
  rw [← quotientOfHom_comp, source_include, localRead_spec]

theorem primeRead_reduce (p : PrimeNat) {k l : ℕ} (h : k ≤ l) (x : A) :
    moduloReduction (SumGroup A) (pow_dvd_pow p.val h) (primeRead A p l x) =
      primeRead A p k x := by
  rw [primeRead, AddMonoidHom.comp_apply, moduloReduction_natural, primeRead,
    AddMonoidHom.comp_apply]
  apply congrArg (quotientOfHom (p.val^k) (includePrime A p))
  apply ((mixedPrimeBasis A p.val).bijective k).1
  rw [← moduloReduction_natural, localRead_spec, moduloReduction_quotient, localRead_spec]

def residues (n : ℕ) (hn : 0 < n) : A →+ Modulo (SumGroup A) n :=
  (primeCRT (SumGroup A) n hn).symm.toAddMonoidHom.comp
    { toFun := fun x p => primeRead A (modPrimeIndex n p) (n.factorization p.val) x
      map_zero' := funext fun _ => map_zero _
      map_add' := fun x y => funext fun p =>
        map_add (primeRead A (modPrimeIndex n p) (n.factorization p.val)) x y }

theorem residues_prime (n : ℕ) (hn : 0 < n) (x : A) (p : n.primeFactors) :
    moduloReduction (SumGroup A) (primeFactorPow_dvd n hn p) (residues A n hn x) =
      primeRead A (modPrimeIndex n p) (n.factorization p.val) x :=
  congrFun ((primeCRT (SumGroup A) n hn).apply_symm_apply
    (fun q => primeRead A (modPrimeIndex n q) (n.factorization q.val) x)) p

theorem residues_recover (n : ℕ) (hn : 0 < n) (x : A) :
    quotientOfHom n (guestSource A) (residues A n hn x) = quotientMod A n x := by
  apply (primeCRT A n hn).injective
  funext p
  rw [primeCRT_natural, primeCRT_apply, residues_prime, primeCRT_apply, moduloReduction_quotient]
  exact primeRead_spec A (modPrimeIndex n p) (n.factorization p.val) x

theorem residues_reduce {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) (x : A) :
    moduloReduction (SumGroup A) h (residues A n hn x) = residues A m hm x := by
  apply (primeCRT (SumGroup A) m hm).injective
  funext p
  let q : n.primeFactors := ⟨p.val, Nat.primeFactors_mono h hn.ne' p.property⟩
  have e : m.factorization p.val ≤ n.factorization p.val :=
    (Nat.factorization_le_iff_dvd hm.ne' hn.ne').mpr h p.val
  rw [primeCRT_apply, primeCRT_apply, residues_prime, moduloReduction_chain,
    ← moduloReduction_chain (pow_dvd_pow p.val e) (primeFactorPow_dvd n hn q),
    residues_prime A n hn x q]
  exact primeRead_reduce A (modPrimeIndex m p) e x

def completion : A →+ ModularCompletion (SumGroup A) where
  toFun x := ⟨fun n => residues A (Nat.factorial n) (Nat.factorial_pos n) x,
    fun m n h => residues_reduce A (Nat.factorial_pos m) (Nat.factorial_pos n)
      (Nat.factorial_dvd_factorial h) x⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' x y := Subtype.ext (funext fun _ => map_add _ x y)

end GuestResidues

/-- Reading the finite representatives back on the selected lifts
recovers the original guest modulo every factorial. -/
theorem guestCRT :
    ∃ e : A →+ ModularCompletion (CyclicSum (guestOrder A)), ∀ x k,
      quotientOfHom (Nat.factorial k) (guestSource A) ((e x).val k) =
        quotientMod A (Nat.factorial k) x :=
  ⟨GuestResidues.completion A,
    fun x k => GuestResidues.residues_recover A _ (Nat.factorial_pos k) x⟩

#print axioms guestSmall
#print axioms guestCRT
end
end InvariantsUniversality.BorelCycles
