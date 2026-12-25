module
public import CoordinatePrimaryBasicExact
public import CyclicDigitCompletionExact

@[expose] public section
universe u
namespace InvariantsUniversality.BorelCycles
open scoped Classical BigOperators DirectSum
open Function Coordinates BorelTensors LevelDivision IU.Root.Ch17.JointGroups
noncomputable section

/-! §16.2.6, adic records. The finite stages need not exhaust the
quotient by p. The cyclic modulus 0 denotes a free integral summand.
The condition order ∤ p^r selects precisely the letters of degree > r,
including all complementary letters. -/

structure MixedPrimeLift (A : Type u) [AddCommGroup A] (p : ℕ) [Fact p.Prime] where
  index : Type u
  basis : Module.Basis index (ZMod p) (Modulo A p)
  order : index → ℕ
  shape : ∀ i, order i = 0 ∨ ∃ a : ℕ, 0 < a ∧ order i = p^a
  lift : index → A
  lifted : ∀ i, quotientMod A p (lift i) = basis i
  killed : ∀ i, order i • lift i = 0
  higher : ∀ (r : ℕ) (x : A) (i : index), p^r • x = 0 → ¬ order i ∣ p^r →
    basis.repr (quotientMod A p x) i = 0

/-- Extend the union of adapted stages to the whole quotient. -/
def mixedPrimeBasis (A : Type u) [AddCommGroup A] (p : ℕ) [Fact p.Prime] :
    MixedPrimeLift A p := by
  let S := projectedPrimeGroup A p
  let sm := projectedPrimeGroup_mono (A := A) p
  let sz := projectedPrimeGroup_zero (A := A) p
  let B := filteredIndex S sm sz
  have hi : LinearIndepOn (ZMod p) id B :=
    linearIndepOn_iUnion_of_directed (stagedBasis_mono S sm sz).directed_le
      (fun n => (stagedBasis S sm sz n).independent)
  let I := hi.extend (Set.subset_univ B)
  let b : Module.Basis I (ZMod p) (Modulo A p) := Module.Basis.extend hi
  let o (i : I) := if h : i.val ∈ B then p ^ filteredRank (⟨i.val,h⟩ : B) else 0
  have shape (i : I) : o i = 0 ∨ ∃ a : ℕ, 0 < a ∧ o i = p^a := by
    by_cases h : i.val ∈ B
    · exact Or.inr ⟨_,filteredRank_pos (⟨i.val,h⟩ : B),dite_eq_left h⟩
    · exact Or.inl (dite_eq_right h)
  have hl (i : I) : ∃ x : A, o i • x = 0 ∧ quotientMod A p x = b i := by
    rw [show b i = i.val from Module.Basis.extend_apply_self hi i]
    by_cases h : i.val ∈ B
    · let j : B := ⟨i.val,h⟩
      rw [show o i = p ^ filteredRank j from dite_eq_left h]
      exact mem_projectedPrimeGroup.mp ((stagedBasis S sm sz (filteredRank j)).letters_subset
        (filteredRank_memb j))
    · obtain ⟨x,hx⟩ := quotientMod_surjective A p i.val
      exact ⟨x,by rw [show o i = 0 from dite_eq_right h, zero_smul],hx⟩
  refine ⟨I,b,o,shape,fun i => (hl i).choose,fun i => (hl i).choose_spec.2,
    fun i => (hl i).choose_spec.1,?_⟩
  intro r x i hx hhigh
  have hs : S r ≤ (b.coord i).ker := by
    rw [← (stagedBasis S sm sz r).spans]
    apply Submodule.span_le.mpr
    intro y hy
    have hyB : y ∈ B := Set.mem_iUnion.mpr ⟨r,hy⟩
    let j : I := ⟨y, hi.subset_extend (Set.subset_univ B) hyB⟩
    have hji : j ≠ i := by
      intro e
      apply hhigh
      rw [← e,show o j = p ^ filteredRank (⟨y,hyB⟩ : B) from dite_eq_left hyB]
      exact pow_dvd_pow p (Nat.find_min' (Set.mem_iUnion.mp hyB) hy)
    rw [show y = b j from (Module.Basis.extend_apply_self hi j).symm]
    change b.repr (b j) i = 0
    simp [hji]
  exact hs (mem_projectedPrimeGroup.mpr ⟨x,hx,rfl⟩)

namespace MixedPrimeLift
variable {A : Type u} [AddCommGroup A] {p : ℕ} [Fact p.Prime] (b : MixedPrimeLift A p)

abbrev hom : CyclicSum b.order →+ A := cyclicAssemble b.lift b.killed

/-- At valuation r, entries surviving multiplication by p^r have
coefficients divisible by p. -/
theorem high_dvd (c : b.index →₀ ℤ) (t : A) (r : ℕ)
    (h : p^r • assemble b.lift c = p^r • (p • t))
    (i : b.index) (hi : ¬ b.order i ∣ p^r) : (p : ℤ) ∣ c i := by
  have hz : p^r • (assemble b.lift c - p • t) = 0 := by rw [nsmul_sub,h,sub_self]
  have he := b.higher r _ i hz hi
  rw [map_sub, map_nsmul, quotientMod_killed, sub_zero,
    prime_basis_comparison b.basis b.lift b.lifted, integerResidues_apply] at he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) p).mp he

/-- Discard the coordinates already killed and divide all others by p. -/
theorem divide (x : CyclicSum b.order) (t : A) (r : ℕ)
    (h : p^r • b.hom x = p^r • (p • t)) :
    ∃ y : CyclicSum b.order, p^(r+1) • y = p^r • x := by
  obtain ⟨c,rfl⟩ := cyclicPack_surjective b.order x
  rw [hom, cyclicAssemble_pack] at h
  let q := c.mapRange (fun z => z / (p : ℤ)) (Int.zero_ediv _)
  refine ⟨cyclicPack b.order q,?_⟩
  ext i
  rw [cyclicSum_nsmul_apply, cyclicSum_nsmul_apply, cyclicPack_apply, cyclicPack_apply]
  by_cases hi : b.order i ∣ p^r
  · rw [pow_succ, mul_smul, cyclicNatDivKill hi, cyclicNatDivKill hi]
  · have hd := b.high_dvd c t r h i hi
    have he : (p : ℤ) * q i = c i :=
      (mul_comm _ _).trans (Int.ediv_mul_cancel hd)
    rw [pow_succ, mul_smul, AdaptedPrimeLift.cyclic_mul_int, he]

theorem extract (n r : ℕ) (x : CyclicSum b.order) (t : A)
    (h : p^r • b.hom x = p^(r+n) • t) :
    ∃ y : CyclicSum b.order, p^(r+n) • y = p^r • x := by
  induction n generalizing r x with
  | zero => exact ⟨x,rfl⟩
  | succ n ih =>
    have hn : r+(n+1) = r+1+n := by omega
    obtain ⟨y,hy⟩ := b.divide x (p^n • t) r (by
      rw [h, pow_add, pow_succ', mul_smul, mul_smul])
    have h' : p^(r+1) • b.hom y = p^(r+1+n) • t := by
      rw [← map_nsmul, hy, map_nsmul, h, hn]
    obtain ⟨z,hz⟩ := ih (r+1) y h'
    exact ⟨z,by rw [hn,hz,hy]⟩

theorem bijective (k : ℕ) : Bijective (quotientOfHom (p^k) b.hom) := by
  constructor
  · intro u v he
    obtain ⟨x,rfl⟩ := quotientMod_surjective _ _ u
    obtain ⟨y,rfl⟩ := quotientMod_surjective _ _ v
    simp only [quotientOfHom_quotient] at he
    obtain ⟨t,ht⟩ := quotientMod_eq_iff.mp he
    obtain ⟨z,hz⟩ := b.extract k 0 (x-y) t (by simpa only [pow_zero,one_smul,zero_add,
      map_sub] using ht.symm)
    exact quotientMod_eq_iff.mpr ⟨z, by simpa only [zero_add,pow_zero,one_smul] using hz⟩
  · apply quotientOfHom_surjective
    intro z
    obtain ⟨c,hc⟩ := integerResidues_surjective b.index p (Fact.out : p.Prime).pos (b.basis.repr z)
    refine ⟨quotientMod _ p (cyclicPack b.order c), b.basis.repr.injective ?_⟩
    rw [quotientOfHom_quotient, hom, cyclicAssemble_pack,
      prime_basis_comparison b.basis b.lift b.lifted, hc]

theorem index_small : Cardinal.mk b.index ≤ Cardinal.mk A :=
  (Cardinal.mk_le_of_injective b.basis.injective).trans
    (Cardinal.mk_le_of_surjective (quotientMod_surjective A p))

def powerEquiv (k : ℕ) : Modulo (CyclicSum b.order) (p^k) ≃+ Modulo A (p^k) :=
  AddEquiv.ofBijective _ (b.bijective k)

/-- Coordinates on G/p^k G, computed from the same lifts at every level. -/
def coordinates (k : ℕ) : Modulo A (p^k) ≃+ CyclicSum (gcdOrders b.order (p^k)) :=
  (b.powerEquiv k).symm.trans (gcdCyclicQuotientEquiv b.order (p^k))

theorem coordinates_lift (k : ℕ) (i : b.index) :
    b.coordinates k (quotientMod A (p^k) (b.lift i)) =
      cyclicGenerator (gcdOrders b.order (p^k)) i := by
  have e : b.powerEquiv k (quotientMod _ (p^k) (cyclicGenerator b.order i)) =
      quotientMod A (p^k) (b.lift i) :=
    congrArg (quotientMod A (p^k)) (cyclicAssemble_generator b.lift b.killed i)
  rw [← e, coordinates, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  exact gcdCyclicReduction_gen _ _ _

theorem coordinates_coherent {k l : ℕ} (h : k ≤ l) (x : Modulo A (p^l)) :
    b.coordinates k (moduloReduction A (pow_dvd_pow p h) x) =
      cyclicDivMap (gcdOrders_dvd b.order (pow_dvd_pow p h)) (b.coordinates l x) := by
  obtain ⟨z,rfl⟩ := (b.powerEquiv l).surjective x
  have e : moduloReduction A (pow_dvd_pow p h) (b.powerEquiv l z) =
      b.powerEquiv k (moduloReduction _ (pow_dvd_pow p h) z) :=
    moduloReduction_natural b.hom _ z
  simp only [e, coordinates, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  exact gcdCyclicQuotient_natural _ _ _

theorem finite_order {i : b.index} {a : ℕ} (h : b.order i = p^a) (k : ℕ) :
    gcdOrders b.order (p^k) i = p^(min a k) := by
  unfold gcdOrders
  rw [h]
  rcases le_total a k with he|he
  · rw [min_eq_left he, Nat.gcd_eq_right (pow_dvd_pow p he)]
  · rw [min_eq_right he, Nat.gcd_eq_left (pow_dvd_pow p he)]

theorem free_order {i : b.index} (h : b.order i = 0) (k : ℕ) :
    gcdOrders b.order (p^k) i = p^k := by simp [gcdOrders,h]

/-- Exact order of the class of a chosen lift in the guest quotient. -/
theorem quotient_order (i : b.index) (k : ℕ) :
    addOrderOf (quotientMod A (p^k) (b.lift i)) = gcdOrders b.order (p^k) i := by
  let o := gcdOrders b.order (p^k)
  let x := quotientMod A (p^k) (b.lift i)
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply (b.coordinates k).injective
    rw [map_nsmul, coordinates_lift, map_zero, cyclicGenerator, ← map_nsmul,
      cyclicCoeff_killed, map_zero]
  · have e := congrArg (b.coordinates k) (addOrderOf_nsmul_eq_zero x)
    rw [map_nsmul, map_zero, show b.coordinates k x = cyclicGenerator o i from
      b.coordinates_lift k i] at e
    have e' := congrArg (fun z : CyclicSum o => z i) e
    simp only [cyclicSum_nsmul_apply, cyclicGenerator, DirectSum.of_eq_same,
      DFinsupp.zero_apply] at e'
    have hz := congrArg (intCyclicZMod (o i)) e'
    rw [map_nsmul, intCyclicOne, intCyclicZMod_mk, Int.cast_one, map_zero,
      nsmul_eq_mul, mul_one] at hz
    exact (ZMod.natCast_eq_zero_iff (addOrderOf x) (o i)).mp hz

/-- The complement contributes infinite-order elements and a letter
entering at stage a has order exactly p^a. -/
theorem lift_order (i : b.index) : addOrderOf (b.lift i) = b.order i := by
  apply Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (b.killed i))
  have divides (k : ℕ) : gcdOrders b.order (p^k) i ∣ addOrderOf (b.lift i) := by
    rw [← b.quotient_order]
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  rcases b.shape i with h|⟨a,_,h⟩
  · let m := addOrderOf (b.lift i)
    have hd := divides m
    rw [b.free_order h] at hd
    have ht : m < p^m := lt_of_lt_of_le (Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le m)
    have hm : m = 0 := by
      by_contra hne
      exact ht.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)
    change b.order i ∣ m
    rw [hm]
    exact dvd_zero _
  · have hd := divides a
    rw [b.finite_order h, min_self] at hd
    rwa [h]

end MixedPrimeLift

/-- No primary or torsion-free hypothesis is imposed on A. -/
theorem mixed_coordinates (A : Type u) [AddCommGroup A] (p : ℕ) [Fact p.Prime] :
    ∃ (I : Type u) (v : I → A) (o : I → ℕ) (hv : ∀ i, o i • v i = 0),
      Cardinal.mk I ≤ Cardinal.mk A ∧
      (∀ i, o i = 0 ∨ ∃ a : ℕ, 0 < a ∧ o i = p^a) ∧
      (∀ i, addOrderOf (v i) = o i) ∧
      ∀ k : ℕ, Bijective (quotientOfHom (p^k) (cyclicAssemble v hv)) := by
  let b := mixedPrimeBasis A p
  exact ⟨b.index,b.lift,b.order,b.killed,b.index_small,b.shape,b.lift_order,b.bijective⟩

end
end InvariantsUniversality.BorelCycles

#print axioms InvariantsUniversality.BorelCycles.mixedPrimeBasis
#print axioms InvariantsUniversality.BorelCycles.MixedPrimeLift.high_dvd
#print axioms InvariantsUniversality.BorelCycles.MixedPrimeLift.divide
#print axioms InvariantsUniversality.BorelCycles.MixedPrimeLift.extract
#print axioms InvariantsUniversality.BorelCycles.MixedPrimeLift.bijective
#print axioms InvariantsUniversality.BorelCycles.MixedPrimeLift.index_small
#print axioms InvariantsUniversality.BorelCycles.MixedPrimeLift.coordinates
#print axioms InvariantsUniversality.BorelCycles.MixedPrimeLift.coordinates_lift
#print axioms InvariantsUniversality.BorelCycles.MixedPrimeLift.coordinates_coherent
#print axioms InvariantsUniversality.BorelCycles.MixedPrimeLift.finite_order
#print axioms InvariantsUniversality.BorelCycles.MixedPrimeLift.free_order
#print axioms InvariantsUniversality.BorelCycles.MixedPrimeLift.quotient_order
#print axioms InvariantsUniversality.BorelCycles.MixedPrimeLift.lift_order
#print axioms InvariantsUniversality.BorelCycles.mixed_coordinates
