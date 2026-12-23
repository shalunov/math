module
public import CoordinatePrimePowersExact
public import CoordinateFilteredBasisExact
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
universe u v

namespace InvariantsUniversality.Coordinates
open scoped Classical
noncomputable section

def boundedPrimeGroup (A : Type*) [AddCommGroup A] (p n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom (p^n)).ker

theorem mem_boundedPrimeGroup {A : Type*} [AddCommGroup A] {p n : ℕ} {a : A} :
    a ∈ boundedPrimeGroup A p n ↔ p^n • a = 0 := Iff.rfl

def projectedPrimeGroup (A : Type*) [AddCommGroup A] (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Submodule (ZMod p) (Modulo A p) where
  __ := (boundedPrimeGroup A p n).map (quotientMod A p)
  smul_mem' a x hx := by
    rw [← ZMod.intCast_zmod_cast a, quotientPrime_intCast_smul]
    exact ((boundedPrimeGroup A p n).map (quotientMod A p)).zsmul_mem hx _

theorem mem_projectedPrimeGroup {A : Type*} [AddCommGroup A] {p : ℕ} [Fact p.Prime]
    {n : ℕ} {x : Modulo A p} :
    x ∈ projectedPrimeGroup A p n ↔ ∃ a : A, p^n • a = 0 ∧ quotientMod A p a = x :=
  Iff.rfl

theorem projectedPrimeGroup_mono {A : Type*} [AddCommGroup A] (p : ℕ) [Fact p.Prime] :
    Monotone (projectedPrimeGroup A p) := by
  intro r s hrs x hx
  obtain ⟨a,ha,rfl⟩ := mem_projectedPrimeGroup.mp hx
  refine mem_projectedPrimeGroup.mpr ⟨a, ?_, rfl⟩
  obtain ⟨k,h⟩ := pow_dvd_pow p hrs
  rw [h, Nat.mul_comm, mul_smul, ha, nsmul_zero]

theorem projectedPrimeGroup_zero {A : Type*} [AddCommGroup A] (p : ℕ) [Fact p.Prime] :
    projectedPrimeGroup A p 0 = ⊥ := by
  ext x
  rw [mem_projectedPrimeGroup, Submodule.mem_bot]
  constructor
  · rintro ⟨a,ha,rfl⟩
    simp only [pow_zero, one_nsmul] at ha
    rw [ha,map_zero]
  · rintro rfl
    exact ⟨0, nsmul_zero _, map_zero _⟩

theorem projectedPrimeGroup_exhausts {A : Type*} [AddCommGroup A] (p : ℕ) [Fact p.Prime]
    (h : ∀ a : A, ∃ n : ℕ, p^n • a = 0) (x : Modulo A p) :
    ∃ n, x ∈ projectedPrimeGroup A p n := by
  obtain ⟨a,rfl⟩ := quotientMod_surjective A p x
  obtain ⟨n,hn⟩ := h a
  exact ⟨n,mem_projectedPrimeGroup.mpr ⟨a,hn,rfl⟩⟩

structure AdaptedPrimeLift (A : Type u) [AddCommGroup A] (p : ℕ) [Fact p.Prime] where
  index : Type u
  basis : Module.Basis index (ZMod p) (Modulo A p)
  degree : index → ℕ
  pos : ∀ i, 0 < degree i
  lift : index → A
  lifted : ∀ i, quotientMod A p (lift i) = basis i
  killed : ∀ i, p^(degree i) • lift i = 0
  higher : ∀ (r : ℕ) (x : A) (i : index), p^r • x = 0 → r < degree i →
    basis.repr (quotientMod A p x) i = 0

def adaptedPrimeBasis {A : Type u} [AddCommGroup A] (p : ℕ) [Fact p.Prime]
    (h : ∀ a : A, ∃ n : ℕ, p^n • a = 0) : AdaptedPrimeLift A p := by
  let S := projectedPrimeGroup A p
  let sm := projectedPrimeGroup_mono (A:=A) p
  let sz := projectedPrimeGroup_zero (A:=A) p
  let M := filteredIndex S sm sz
  let b := fullFilteredBasis S sm sz (projectedPrimeGroup_exhausts p h)
  have hLift (i : M) : ∃ x : A, p^(filteredRank i) • x = 0 ∧ quotientMod A p x = b i := by
    rw [fullFilteredBasis_apply]
    exact mem_projectedPrimeGroup.mp ((stagedBasis S sm sz (filteredRank i)).letters_subset
      (filteredRank_memb i))
  exact { index := M
          basis := b
          degree := filteredRank
          pos := filteredRank_pos
          lift := fun i => (hLift i).choose
          lifted := fun i => (hLift i).choose_spec.2
          killed := fun i => (hLift i).choose_spec.1
          higher := fun r x i hx hi => filteredRepr_high_zero (projectedPrimeGroup_exhausts p h) i
            (mem_projectedPrimeGroup.mpr ⟨x,hx,rfl⟩) hi }

end
end InvariantsUniversality.Coordinates
#print axioms InvariantsUniversality.Coordinates.adaptedPrimeBasis
