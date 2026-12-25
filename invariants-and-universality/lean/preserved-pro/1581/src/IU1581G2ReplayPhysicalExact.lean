import IU1581G2ReplayCommonExact
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Ring.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.OfMap
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Tactic.Abel

section
set_option autoImplicit false

open scoped commutatorElement

namespace InvariantsUniversality.LastLayer1581

universe u v

section PartialPath

variable {R : Type u} [SemigroupWithZero R]

/-- A nonempty ordered initial path of length n+1. -/
def pathProd (e : ℕ → R) : ℕ → R
  | 0 => e 0
  | n + 1 => pathProd e n * e (n + 1)

/-- Right-following edges may multiply only on a successive path. -/
def AdjacentOnly (e : ℕ → R) : Prop :=
  ∀ i j, j ≠ i + 1 → e i * e j = 0

theorem square_of_reverse_zero {a b : R} (h : b * a = 0) :
    (a * b) * (a * b) = 0 := by
  rw [mul_assoc a b (a * b), ← mul_assoc b a b, h, zero_mul, mul_zero]

theorem mul_pathProd_of_kills_head (e : ℕ → R) {z : R}
    (h : z * e 0 = 0) (n : ℕ) : z * pathProd e n = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
      rw [pathProd, ← mul_assoc, ih, zero_mul]

theorem adjacentOnly_square {e : ℕ → R} (h : AdjacentOnly e) (n : ℕ) :
    e n * e n = 0 :=
  h n n (Nat.ne_of_lt (Nat.lt_succ_self n))

theorem adjacentOnly_reverse_prefix {e : ℕ → R} (h : AdjacentOnly e) (n : ℕ) :
    e (n + 1) * pathProd e n = 0 :=
  mul_pathProd_of_kills_head e (h (n + 1) 0 (by simp)) n

theorem adjacentOnly_path_square {e : ℕ → R} (h : AdjacentOnly e) (n : ℕ) :
    pathProd e n * pathProd e n = 0 := by
  cases n with
  | zero => exact adjacentOnly_square h 0
  | succ n => exact square_of_reverse_zero (adjacentOnly_reverse_prefix h n)


/-- Extend a physical finite list of edges by zero outside its real slots. -/
def finiteEdges {r : ℕ} (e : Fin r → R) (i : ℕ) : R :=
  if h : i < r then e ⟨i,h⟩ else 0

theorem finiteEdges_read {r : ℕ} (e : Fin r → R) (i : Fin r) :
    finiteEdges e i.val = e i := by
  simp [finiteEdges, i.isLt]

theorem finiteEdges_adjacentOnly {r : ℕ} {e : Fin r → R}
    (he : ∀ i j : Fin r, j.val ≠ i.val + 1 → e i * e j = 0) :
    AdjacentOnly (finiteEdges e) := by
  intro i j hij
  by_cases hi : i < r
  · by_cases hj : j < r
    · simp only [finiteEdges, dite_eq_left hi, dite_eq_left hj]
      exact he ⟨i,hi⟩ ⟨j,hj⟩ hij
    · simp [finiteEdges, hi, hj]
  · simp [finiteEdges, hi]

end PartialPath

section GroupWord

variable {G : Type u} [Group G]

def leftWord (e : ℕ → G) : ℕ → G
  | 0 => e 0
  | n + 1 => ⁅leftWord e n, e (n + 1)⁆

theorem leftWord_map {H : Type v} [Group H] (f : G →* H) (e : ℕ → G) (n : ℕ) :
    f (leftWord e n) = leftWord (fun i => f (e i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [leftWord, map_commutatorElement, ih]

end GroupWord

section SquareUnit

variable {R : Type u} [Ring R]

def squareUnit (x : R) (hx : x * x = 0) : Rˣ where
  val := 1 + x
  inv := 1 - x
  val_inv := by
    calc
      (1 + x) * (1 - x) = 1 - x * x := by noncomm_ring
      _ = 1 := by rw [hx, sub_zero]
  inv_val := by
    calc
      (1 - x) * (1 + x) = 1 - x * x := by noncomm_ring
      _ = 1 := by rw [hx, sub_zero]

theorem squareUnit_commutator {x y : R} (hx : x * x = 0) (hy : y * y = 0)
    (h : y * x = 0) :
    ⁅squareUnit x hx, squareUnit y hy⁆ = squareUnit (x * y) (square_of_reverse_zero h) := by
  apply Units.ext
  rw [commutatorElement_def]
  change (1 + x) * (1 + y) * (1 - x) * (1 - y) = 1 + x * y
  have hleft : (1 + x) * (1 + y) * (1 - x) = 1 + y + x * y := by
    calc
      _ = 1 + y + x * y - (x * x + y * x + x * (y * x)) := by noncomm_ring
      _ = _ := by simp [hx, h]
  rw [hleft]
  calc
    _ = 1 + x * y - (y * y + x * (y * y)) := by noncomm_ring
    _ = _ := by simp [hy]

theorem leftWord_squareUnit {e : ℕ → R} (h : AdjacentOnly e) (n : ℕ) :
    leftWord (fun i => squareUnit (e i) (adjacentOnly_square h i)) n =
      squareUnit (pathProd e n) (adjacentOnly_path_square h n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [leftWord, ih]
      exact squareUnit_commutator _ _ (adjacentOnly_reverse_prefix h n)

end SquareUnit

section GenuineOnePlus

variable (A : Type u) [NonUnitalRing A]

local instance : IsScalarTower ℤ A A where
  smul_assoc z a b := by
    change (z • a) * b = z • (a * b)
    exact map_zsmul (AddMonoidHom.mulRight b) z a

local instance : SMulCommClass ℤ A A where
  smul_comm z a b := by
    change (z • (a * b)) = a * (z • b)
    exact (map_zsmul (AddMonoidHom.mulLeft a) z b).symm

abbrev U := Unitization ℤ A

/-- The actual augmentation map on units; its kernel is the actual 1+A form. -/
def augment : (U A)ˣ →* ℤˣ :=
  Units.map (Unitization.fstHom ℤ A).toMonoidHom

def onePlusGroup : Subgroup ((U A)ˣ) := (augment A).ker

abbrev OnePlus := onePlusGroup A

variable {A}

theorem onePlus_fst (u : OnePlus A) : ((u.val : (U A)ˣ) : U A).fst = 1 := by
  exact congrArg Units.val ((MonoidHom.mem_ker).mp u.property)

theorem square_coe {x : A} (hx : x * x = 0) :
    (x : U A) * (x : U A) = 0 := by
  rw [← Unitization.inr_mul, hx, Unitization.inr_zero]

def squarePathUnit (x : A) (hx : x * x = 0) : OnePlus A :=
  ⟨squareUnit (x : U A) (square_coe hx), (MonoidHom.mem_ker).mpr (Units.ext (by
      change ((1 : U A) + (x : U A)).fst = 1
      simp))⟩

theorem squarePathUnit_eq_iff {x y : A} (hx : x * x = 0) (hy : y * y = 0) :
    squarePathUnit x hx = squarePathUnit y hy ↔ x = y := by
  constructor
  · intro h
    have e := congrArg (fun u : OnePlus A => (u.val : U A)) h
    change (1 : U A) + (x : U A) = 1 + (y : U A) at e
    exact Unitization.inr_injective (add_left_cancel e)
  · intro h
    subst y
    rfl

/-- The same unit criterion for the stock IsNilpotent predicate, by the actual finite two-sided
geometric inverse in a not-necessarily commutative ring. -/
private theorem nativeIsUnitOneAdd {R : Type*} [Ring R] {r : R}
    (hr : IsNilpotent r) : IsUnit (1 + r) := by
  obtain ⟨n, hn⟩ := hr
  have hneg : (-r) ^ n = 0 := by rw [neg_pow, hn, mul_zero]
  refine ⟨⟨1 + r, ∑ i ∈ Finset.range n, (-r) ^ i, ?_, ?_⟩, rfl⟩
  · simpa only [sub_neg_eq_add, hneg, sub_zero] using mul_neg_geom_sum (-r) n
  · simpa only [sub_neg_eq_add, hneg, sub_zero] using geom_sum_mul_neg (-r) n

noncomputable def onePlusOfNil (x : A) (hx : IsNilpotent (x : U A)) : OnePlus A :=
  ⟨(nativeIsUnitOneAdd hx).unit, (MonoidHom.mem_ker).mpr (Units.ext (by
      change (((nativeIsUnitOneAdd hx).unit : (U A)ˣ) : U A).fst = 1
      rw [(nativeIsUnitOneAdd hx).unit_spec]
      simp))⟩

theorem onePlusOfNil_val (x : A) (hx : IsNilpotent (x : U A)) :
    ((onePlusOfNil x hx).val : U A) = 1 + (x : U A) :=
  (nativeIsUnitOneAdd hx).unit_spec

/-- If the ring really is nil, every additive coordinate occurs in the augmentation kernel,
and kernel elements have no extra additive coordinate beyond the original ring. -/
theorem onePlusOfNil_bijective (hn : ∀ x : A, IsNilpotent (x : U A)) :
    Function.Bijective (fun x : A => onePlusOfNil x (hn x)) := by
  constructor
  · intro x y h
    have e := congrArg (fun u : OnePlus A => (u.val : U A)) h
    change ((onePlusOfNil x (hn x)).val : U A) =
      ((onePlusOfNil y (hn y)).val : U A) at e
    rw [onePlusOfNil_val, onePlusOfNil_val] at e
    exact Unitization.inr_injective (add_left_cancel e)
  · intro u
    let x := (u.val : U A).snd
    refine ⟨x, Subtype.ext (Units.ext ?_)⟩
    change ((onePlusOfNil x (hn x)).val : U A) = (u.val : U A)
    rw [onePlusOfNil_val]
    apply Unitization.ext
    · simp [onePlus_fst u]
    · simp [x]

theorem adjacentOnly_coe {e : ℕ → A} (h : AdjacentOnly e) :
    AdjacentOnly (fun i => (e i : U A)) := by
  intro i j hij
  change (e i : U A) * (e j : U A) = 0
  rw [← Unitization.inr_mul, h i j hij, Unitization.inr_zero]

theorem pathProd_coe (e : ℕ → A) (n : ℕ) :
    pathProd (fun i => (e i : U A)) n = ((pathProd e n : A) : U A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change pathProd (fun i => (e i : U A)) n * (e (n + 1) : U A) =
        ((pathProd e n * e (n + 1) : A) : U A)
      rw [ih, Unitization.inr_mul]

/-- A left-nested commutator in the genuine 1+A group reads the ordered path product,
with positive sign and with no residual terms. -/
theorem onePlus_nested_path {e : ℕ → A} (h : AdjacentOnly e) (n : ℕ) :
    leftWord (fun i => squarePathUnit (e i) (adjacentOnly_square h i)) n =
      squarePathUnit (pathProd e n) (adjacentOnly_path_square h n) := by
  apply Subtype.ext
  have hm := leftWord_map (onePlusGroup A).subtype
    (fun i => squarePathUnit (e i) (adjacentOnly_square h i)) n
  change (leftWord (fun i => squarePathUnit (e i) (adjacentOnly_square h i)) n).val =
    (squarePathUnit (pathProd e n) (adjacentOnly_path_square h n)).val
  rw [show (leftWord (fun i => squarePathUnit (e i) (adjacentOnly_square h i)) n).val =
      leftWord (fun i => squareUnit (e i : U A) (adjacentOnly_square (adjacentOnly_coe h) i)) n from hm]
  rw [leftWord_squareUnit (adjacentOnly_coe h)]
  apply Units.ext
  change 1 + pathProd (fun i => (e i : U A)) n = 1 + ((pathProd e n : A) : U A)
  rw [pathProd_coe]

/-- No nilpotence, order or exponent restriction is imposed on the external host.
The equality pattern of the actual commutator words recovers the path outputs. -/
theorem onePlus_path_read_in_arbitrary_host {H : Type v} [Group H]
    (f : OnePlus A →* H) (hf : Function.Injective f)
    {e d : ℕ → A} (he : AdjacentOnly e) (hd : AdjacentOnly d) (n : ℕ) :
    leftWord (fun i => f (squarePathUnit (e i) (adjacentOnly_square he i))) n =
      leftWord (fun i => f (squarePathUnit (d i) (adjacentOnly_square hd i))) n ↔
      pathProd e n = pathProd d n := by
  have h₁ := (leftWord_map f (fun i => squarePathUnit (e i) (adjacentOnly_square he i)) n).symm.trans
    (congrArg f (onePlus_nested_path he n))
  have h₂ := (leftWord_map f (fun i => squarePathUnit (d i) (adjacentOnly_square hd i)) n).symm.trans
    (congrArg f (onePlus_nested_path hd n))
  rw [h₁, h₂]
  exact hf.eq_iff.trans (squarePathUnit_eq_iff _ _)

end GenuineOnePlus


end InvariantsUniversality.LastLayer1581
end

section
set_option autoImplicit false

open scoped commutatorElement

namespace InvariantsUniversality.LastLayer1581

universe u

section Filtration

variable {A : Type u} [NonUnitalRing A]

namespace IntegralPathUnitization

scoped instance intScalarTower : IsScalarTower ℤ A A where
  smul_assoc z a b := by
    change (z • a) * b = z • (a * b)
    exact map_zsmul (AddMonoidHom.mulRight b) z a

scoped instance intSMulCommClass : SMulCommClass ℤ A A where
  smul_comm z a b := by
    change z • (a * b) = a * (z • b)
    exact (map_zsmul (AddMonoidHom.mulLeft a) z b).symm

end IntegralPathUnitization

open scoped IntegralPathUnitization

def unitValue : OnePlus A →* U A :=
  (Units.coeHom (U A)).comp (onePlusGroup A).subtype

def coordinate (u : OnePlus A) : A := (unitValue u).snd

theorem unitValue_eq_one (u : OnePlus A) :
    unitValue u = 1 + ((coordinate u : A) : U A) := by
  apply Unitization.ext
  · change ((u.val : (U A)ˣ) : U A).fst = ((1 : U A) + ((coordinate u : A) : U A)).fst
    simp [onePlus_fst u]
  · simp [coordinate]

theorem coordinate_one : coordinate (1 : OnePlus A) = 0 := rfl

theorem coordinate_mul (x y : OnePlus A) :
    coordinate (x * y) = coordinate x + coordinate y + coordinate x * coordinate y := by
  change (unitValue (x * y)).snd = _
  rw [map_mul, Unitization.snd_mul]
  change (((x.val : (U A)ˣ) : U A).fst • coordinate y +
    ((y.val : (U A)ˣ) : U A).fst • coordinate x) + coordinate x * coordinate y = _
  rw [onePlus_fst x, onePlus_fst y, one_smul, one_smul, add_comm (coordinate y) (coordinate x)]

theorem coordinate_eq_zero_iff (x : OnePlus A) : coordinate x = 0 ↔ x = 1 := by
  constructor
  · intro hx
    have hv := unitValue_eq_one x
    rw [hx, Unitization.inr_zero, add_zero] at hv
    exact Subtype.ext (Units.ext hv)
  · rintro rfl
    exact coordinate_one

/-- An additive filtration used only in the present lemma. The next section constructs it
from the actual width of proper intervals and the actual terminal output coordinate. -/
structure UnitDepthData (A : Type u) [NonUnitalRing A] where
  layer : ℕ → AddSubgroup A
  descending : Antitone layer
  layerOne : layer 1 = ⊤
  layerMul : ∀ {m n : ℕ} {x y : A}, x ∈ layer m → y ∈ layer n → x * y ∈ layer (m + n)

namespace UnitDepthData

variable (D : UnitDepthData A)

theorem coordinate_mem_one (x : OnePlus A) : coordinate x ∈ D.layer 1 := by
  rw [D.layerOne]
  exact AddSubgroup.mem_top _

theorem inverse_preserves {n : ℕ} {x : OnePlus A} (hx : coordinate x ∈ D.layer n) :
    coordinate x⁻¹ ∈ D.layer n := by
  have hm := D.descending (Nat.le_add_right n 1) (D.layerMul hx (D.coordinate_mem_one x⁻¹))
  have he := coordinate_mul x x⁻¹
  rw [mul_inv_cancel, coordinate_one] at he
  have hy : coordinate x⁻¹ = -coordinate x - coordinate x * coordinate x⁻¹ := by
    calc
      coordinate x⁻¹ =
          (coordinate x + coordinate x⁻¹ + coordinate x * coordinate x⁻¹) -
            coordinate x - coordinate x * coordinate x⁻¹ := by abel
      _ = -coordinate x - coordinate x * coordinate x⁻¹ := by rw [← he, zero_sub]
  rw [hy]
  exact (D.layer n).sub_mem ((D.layer n).neg_mem hx) hm

def groupLayer (n : ℕ) : Subgroup (OnePlus A) where
  carrier := {x | coordinate x ∈ D.layer n}
  one_mem' := by
    change coordinate (1 : OnePlus A) ∈ D.layer n
    rw [coordinate_one]
    exact (D.layer n).zero_mem
  mul_mem' {x y} hx hy := by
    change coordinate (x * y) ∈ D.layer n
    rw [coordinate_mul]
    exact (D.layer n).add_mem ((D.layer n).add_mem hx hy)
      (D.descending (Nat.le_add_right n 1) (D.layerMul hx (D.coordinate_mem_one y)))
  inv_mem' hx := D.inverse_preserves hx

/-- Right-multiplying an existing positive-degree element by an actual 1+A unit cannot
decrease its degree; this does not assume a commutative ring. -/
theorem inr_mul_unitValue {z : A} (u : OnePlus A) :
    (z : U A) * unitValue u = ((z + z * coordinate u : A) : U A) := by
  rw [unitValue_eq_one u, mul_add, mul_one, ← Unitization.inr_mul, Unitization.inr_add]

theorem right_unit_preserves {n : ℕ} {z : A} (hz : z ∈ D.layer n) (u : OnePlus A) :
    z + z * coordinate u ∈ D.layer n :=
  (D.layer n).add_mem hz
    (D.descending (Nat.le_add_right n 1) (D.layerMul hz (D.coordinate_mem_one u)))

theorem commutator_value (x y : OnePlus A) :
    unitValue (⁅x,y⁆) =
      1 + ((coordinate x * coordinate y - coordinate y * coordinate x : A) : U A) *
        unitValue x⁻¹ * unitValue y⁻¹ := by
  have h₁ : unitValue x * unitValue x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h₂ : unitValue y * unitValue y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have he : unitValue y * unitValue x * unitValue x⁻¹ * unitValue y⁻¹ = 1 := by
    rw [mul_assoc (unitValue y) (unitValue x) (unitValue x⁻¹), h₁, mul_one, h₂]
  have hd : unitValue x * unitValue y - unitValue y * unitValue x =
      ((coordinate x * coordinate y - coordinate y * coordinate x : A) : U A) := by
    let x' : U A := ((coordinate x : A) : U A)
    let y' : U A := ((coordinate y : A) : U A)
    calc
      _ = (1 + x') * (1 + y') - (1 + y') * (1 + x') :=
        congrArg₂ (fun a b : U A => a * b - b * a)
          (unitValue_eq_one x) (unitValue_eq_one y)
      _ = x' * y' - y' * x' := by
        simp only [mul_add, add_mul, mul_one, one_mul]
        abel
      _ = _ := by
        simp only [x', y', Unitization.inr_sub, Unitization.inr_mul]
  rw [commutatorElement_def, map_mul, map_mul, map_mul, ← hd, sub_mul, sub_mul, he]
  abel

theorem commutator_falls_in_sum {m n : ℕ} {x y : OnePlus A}
    (hx : x ∈ D.groupLayer m) (hy : y ∈ D.groupLayer n) :
    ⁅x,y⁆ ∈ D.groupLayer (m + n) := by
  let z : A := coordinate x * coordinate y - coordinate y * coordinate x
  have hz : z ∈ D.layer (m+n) :=
    (D.layer (m+n)).sub_mem (D.layerMul hx hy) (by
      simpa only [Nat.add_comm] using D.layerMul hy hx)
  have h₁ := D.right_unit_preserves hz x⁻¹
  have h₂ := D.right_unit_preserves h₁ y⁻¹
  change coordinate (⁅x,y⁆ : OnePlus A) ∈ D.layer (m+n)
  have he := congrArg (fun w : U A => w.snd) (commutator_value x y)
  change coordinate (⁅x,y⁆ : OnePlus A) =
    ((1 : U A) + (z : U A) * unitValue x⁻¹ * unitValue y⁻¹).snd at he
  rw [inr_mul_unitValue, inr_mul_unitValue, Unitization.snd_add,
    Unitization.snd_one, Unitization.snd_inr, zero_add] at he
  exact he.symm ▸ h₂

/-- Ordinary group lower-central series, not a mere assertion about chosen generator words. -/
theorem lowerCentral_into (n : ℕ) :
    lower (OnePlus A) n ≤ D.groupLayer (n+1) := by
  induction n with
  | zero =>
      intro x _
      exact D.coordinate_mem_one x
  | succ n ih =>
      rw [lower_succ]
      apply Subgroup.commutator_le.mpr
      intro x hx y _
      exact D.commutator_falls_in_sum (ih hx) (D.coordinate_mem_one y)

theorem lowerCentral_vanishes {r : ℕ} (h : D.layer (r+1) = ⊥) :
    lower (OnePlus A) r = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x hx
  have he : coordinate x ∈ D.layer (r+1) := D.lowerCentral_into r hx
  rw [h] at he
  exact (Subgroup.mem_bot).mpr (coordinate_eq_zero_iff x |>.mp (AddSubgroup.mem_bot.mp he))

end UnitDepthData

end Filtration


end InvariantsUniversality.LastLayer1581
end

section
set_option autoImplicit false

open scoped TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v w z

section DependentWords

variable {I : Type v} {J : Type w} {K : Type z}

/-- Cast a coordinate along genuine equality of its slot, as a linear map. -/
def slotCast (V : I → Type u) [∀ i, AddCommGroup (V i)] {i j : I} (h : i = j) :
    V i →ₗ[ℤ] V j := by
  subst j
  exact LinearMap.id

/-- Literal integral tensor-list concatenation, with each slot retaining its own group. -/
def concat (V : I ⊕ J → Type u) [∀ i, AddCommGroup (V i)]
    (a : ⨂[ℤ] i : I, V (.inl i)) (b : ⨂[ℤ] j : J, V (.inr j)) :
    (⨂[ℤ] p, V p) :=
  PiTensorProduct.tmulEquivDep ℤ V (a ⊗ₜ[ℤ] b)

/-- Move a tensor back to its literal slot indexing; the only coordinate cast is the
canonical one from the two inverse equations of the equivalence. -/
def relabelTensor (V : J → Type u) [∀ j, AddCommGroup (V j)] (e : I ≃ J) :
    (⨂[ℤ] i : I, V (e i)) →ₗ[ℤ] (⨂[ℤ] j : J, V j) :=
  (PiTensorProduct.map fun j : J => slotCast V (e.apply_symm_apply j)).comp
    (PiTensorProduct.reindex ℤ (fun i : I => V (e i)) e).toLinearMap

end DependentWords

/-- Half-open slots on a true finite interval: `lo` through `hi-1`. -/
def Segment (lo hi : ℕ) := {i : ℕ // lo ≤ i ∧ i < hi}

/-- Actual incidence of successive half-open intervals, preserving each slot number. -/
def segmentJoin {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    Segment i j ⊕ Segment j k ≃ Segment i k where
  toFun
    | .inl p => ⟨p.val, p.property.1, lt_of_lt_of_le p.property.2 hjk⟩
    | .inr p => ⟨p.val, hij.trans p.property.1, p.property.2⟩
  invFun p := if hp : p.val < j then
      .inl ⟨p.val, p.property.1, hp⟩
    else .inr ⟨p.val, Nat.le_of_not_gt hp, p.property.2⟩
  left_inv p := by
    cases p with
    | inl p =>
      simp [p.property.2]
      exact congrArg Sum.inl (Subtype.ext rfl)
    | inr p =>
      simp [Nat.not_lt_of_ge p.property.1]
      exact congrArg Sum.inr (Subtype.ext rfl)
  right_inv p := by
    apply Subtype.ext
    by_cases hp : p.val < j <;> simp [hp]

section PhysicalIntervals

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)]

abbrev IntervalTensor (i j : ℕ) := ⨂[ℤ] p : Segment i j, X p.val

/-- The actual bilinear concatenation on adjacent integral intervals, including dependent
slot groups. No source-supplied bilinear concatenation map is used. -/
def intervalConcat {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (a : IntervalTensor X i j) (b : IntervalTensor X j k) : IntervalTensor X i k :=
  relabelTensor (fun p : Segment i k => X p.val) (segmentJoin hij hjk)
    (concat (fun p => X ((segmentJoin hij hjk) p).val) a b)

end PhysicalIntervals

end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped BigOperators TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

section Sums

variable (X : ℕ → Type u) [∀ n, AddCommGroup (X n)]

private def intervalConcatLinear {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (IntervalTensor X i j ⊗[ℤ] IntervalTensor X j k) →ₗ[ℤ] IntervalTensor X i k :=
  (relabelTensor (fun p : Segment i k => X p.val) (segmentJoin hij hjk)).comp
    (PiTensorProduct.tmulEquivDep ℤ
      (fun p => X ((segmentJoin hij hjk) p).val)).toLinearMap

theorem intervalConcat_zero_left {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (b : IntervalTensor X j k) :
    intervalConcat X hij hjk (0 : IntervalTensor X i j) b = 0 := by
  change (intervalConcatLinear X hij hjk) ((0 : IntervalTensor X i j) ⊗ₜ[ℤ] b) = 0
  have hz : (0 : IntervalTensor X i j) ⊗ₜ[ℤ] b = 0 :=
    TensorProduct.zero_tmul (R := ℤ) (M := IntervalTensor X i j) b
  exact (congrArg (intervalConcatLinear X hij hjk) hz).trans
    (intervalConcatLinear X hij hjk).map_zero

theorem intervalConcat_zero_right {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (a : IntervalTensor X i j) :
    intervalConcat X hij hjk a (0 : IntervalTensor X j k) = 0 := by
  change (intervalConcatLinear X hij hjk) (a ⊗ₜ[ℤ] (0 : IntervalTensor X j k)) = 0
  have hz : a ⊗ₜ[ℤ] (0 : IntervalTensor X j k) = 0 :=
    TensorProduct.tmul_zero (R := ℤ) (N := IntervalTensor X j k) a
  exact (congrArg (intervalConcatLinear X hij hjk) hz).trans
    (intervalConcatLinear X hij hjk).map_zero

end Sums

structure Block (r : ℕ) where
  lo : Fin (r + 1)
  hi : Fin (r + 1)
  strict : lo < hi
deriving DecidableEq

section UncontractedRing

variable (X : ℕ → Type u) [∀ n, AddCommGroup (X n)] (r : ℕ)

/-- Each actual interval contributes its own integral tensor group. There are only finitely
many positions, so the product presentation is exactly the finite direct sum. -/
abbrev RawPath := ∀ p : Block r, IntervalTensor X p.lo.val p.hi.val

variable {X r}

/-- The summand at a genuine matching intermediate endpoint; all invalid positions are zero. -/
def pathTerm (a b : RawPath X r) (p : Block r) (j : Fin (r + 1)) :
    IntervalTensor X p.lo.val p.hi.val :=
  if h : p.lo < j ∧ j < p.hi then
    intervalConcat X (Nat.le_of_lt h.1) (Nat.le_of_lt h.2)
      (a ⟨p.lo,j,h.1⟩) (b ⟨j,p.hi,h.2⟩)
  else 0

def pathMul (a b : RawPath X r) : RawPath X r :=
  fun p => ∑ j : Fin (r + 1), pathTerm a b p j

/-- The filtration is defined by the actual width of a nonzero physical interval. -/
def HasDepth (a : RawPath X r) (d : ℕ) : Prop :=
  ∀ p : Block r, p.hi.val - p.lo.val < d → a p = 0

end UncontractedRing

end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped BigOperators TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

variable {X : ℕ → Type u} [∀ n, AddCommGroup (X n)] {r : ℕ}

theorem depth_one (a : RawPath X r) : HasDepth a 1 := by
  intro p hp
  have h := p.strict
  change p.lo.val < p.hi.val at h
  omega

theorem depth_too_long {a : RawPath X r} (h : HasDepth a (r + 1)) : a = 0 := by
  funext p
  exact h p (lt_of_le_of_lt (Nat.sub_le _ _) p.hi.isLt)

theorem depth_pathMul {a b : RawPath X r} {n m : ℕ}
    (ha : HasDepth a n) (hb : HasDepth b m) : HasDepth (pathMul a b) (n + m) := by
  intro p hp
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : p.lo < j ∧ j < p.hi
  · have h₁ : p.lo.val < j.val := h.1
    have h₂ : j.val < p.hi.val := h.2
    have hsplit : j.val - p.lo.val < n ∨ p.hi.val - j.val < m := by omega
    rcases hsplit with hn | hm
    · simp only [pathTerm, dite_eq_left h, ha ⟨p.lo,j,h.1⟩ hn, intervalConcat_zero_left]
    · simp only [pathTerm, dite_eq_left h, hb ⟨j,p.hi,h.2⟩ hm, intervalConcat_zero_right]
  · simp [pathTerm,h]

theorem depth_pathSub {a b : RawPath X r} {d : ℕ}
    (ha : HasDepth a d) (hb : HasDepth b d) : HasDepth (a - b) d := by
  intro p h
  change a p - b p = 0
  rw [ha p h, hb p h, sub_zero]

end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v w

section DependentWords

variable {I : Type v} {J : Type w}

theorem concat_tprod (V : I ⊕ J → Type u) [∀ i, AddCommGroup (V i)]
    (f : ∀ i : I, V (.inl i)) (g : ∀ j : J, V (.inr j)) :
    concat V (PiTensorProduct.tprod ℤ f) (PiTensorProduct.tprod ℤ g) =
      PiTensorProduct.tprod ℤ (Sum.rec f g) :=
  PiTensorProduct.tmulEquivDep_apply ℤ V f g

theorem concat_add_left (V : I ⊕ J → Type u) [∀ i, AddCommGroup (V i)]
    (a a' : ⨂[ℤ] i : I, V (.inl i)) (b : ⨂[ℤ] j : J, V (.inr j)) :
    concat V (a + a') b = concat V a b + concat V a' b := by
  simp only [concat, TensorProduct.add_tmul, map_add]

theorem concat_add_right (V : I ⊕ J → Type u) [∀ i, AddCommGroup (V i)]
    (a : ⨂[ℤ] i : I, V (.inl i)) (b b' : ⨂[ℤ] j : J, V (.inr j)) :
    concat V a (b + b') = concat V a b + concat V a b' := by
  simp only [concat, TensorProduct.tmul_add, map_add]

theorem concat_smul_left (V : I ⊕ J → Type u) [∀ i, AddCommGroup (V i)]
    (m : ℤ) (a : ⨂[ℤ] i : I, V (.inl i)) (b : ⨂[ℤ] j : J, V (.inr j)) :
    concat V (m • a) b = m • concat V a b := by
  simp only [concat, ← TensorProduct.smul_tmul', map_smul]

theorem concat_smul_right (V : I ⊕ J → Type u) [∀ i, AddCommGroup (V i)]
    (m : ℤ) (a : ⨂[ℤ] i : I, V (.inl i)) (b : ⨂[ℤ] j : J, V (.inr j)) :
    concat V a (m • b) = m • concat V a b := by
  simp only [concat, TensorProduct.tmul_smul, map_smul]

theorem relabelTensor_tprod (V : J → Type u) [∀ j, AddCommGroup (V j)] (e : I ≃ J)
    (f : ∀ i : I, V (e i)) :
    relabelTensor V e (PiTensorProduct.tprod ℤ f) =
      PiTensorProduct.tprod ℤ (fun j => slotCast V (e.apply_symm_apply j) (f (e.symm j))) := by
  simp only [relabelTensor, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod, PiTensorProduct.map_tprod]

private theorem slotCast_image (V : J → Type u) [∀ j, AddCommGroup (V j)]
    (e : I ≃ J) (f : ∀ i, V (e i)) (i : I) :
    slotCast V (e.apply_symm_apply (e i)) (f (e.symm (e i))) = f i := by
  have h (j : I) (hj : j = i) :
      slotCast V (congrArg e hj) (f j) = f i := by
    subst j
    rfl
  exact h _ (e.symm_apply_apply i)

end DependentWords

section PhysicalIntervals

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)]

theorem intervalConcat_tprod {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (f : ∀ p : Segment i j, X p.val) (g : ∀ p : Segment j k, X p.val) :
    intervalConcat X hij hjk (PiTensorProduct.tprod ℤ f) (PiTensorProduct.tprod ℤ g) =
      PiTensorProduct.tprod ℤ (fun p : Segment i k =>
        if h : p.val < j then f ⟨p.val,p.property.1,h⟩
        else g ⟨p.val,Nat.le_of_not_gt h,p.property.2⟩) := by
  let V := fun p : Segment i k => X p.val
  let e := segmentJoin hij hjk
  let f' : ∀ q : Segment i j, V (e (.inl q)) := f
  let g' : ∀ q : Segment j k, V (e (.inr q)) := g
  let packed : ∀ p, V (e p) := Sum.rec (motive := fun p => V (e p)) f' g'
  change relabelTensor V e
    (concat (fun p => V (e p)) (PiTensorProduct.tprod ℤ f') (PiTensorProduct.tprod ℤ g')) = _
  rw [concat_tprod (fun p => V (e p)) f' g', relabelTensor_tprod V e]
  apply congrArg (PiTensorProduct.tprod ℤ)
  funext p
  obtain ⟨p, rfl⟩ := e.surjective p
  cases p with
  | inl q =>
      calc
        _ = packed (.inl q) := slotCast_image V e packed _
        _ = _ := by
          have hq : (e (.inl q)).val < j := q.property.2
          simp only [dite_eq_left hq]
          rfl
  | inr q =>
      calc
        _ = packed (.inr q) := slotCast_image V e packed _
        _ = _ := by
          have hq : ¬ (e (.inr q)).val < j := Nat.not_lt_of_ge q.property.1
          simp only [dite_eq_right hq]
          rfl

private def intervalConcatBilinearMap {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (IntervalTensor X i j ⊗[ℤ] IntervalTensor X j k) →ₗ[ℤ] IntervalTensor X i k :=
  (relabelTensor (fun p : Segment i k => X p.val) (segmentJoin hij hjk)).comp
    (PiTensorProduct.tmulEquivDep ℤ
      (fun p => X ((segmentJoin hij hjk) p).val)).toLinearMap

theorem intervalConcat_add_left {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (a a' : IntervalTensor X i j) (b : IntervalTensor X j k) :
    intervalConcat X hij hjk (a + a') b =
      intervalConcat X hij hjk a b + intervalConcat X hij hjk a' b := by
  let L := intervalConcatBilinearMap X hij hjk
  change L ((a + a') ⊗ₜ[ℤ] b) = L (a ⊗ₜ[ℤ] b) + L (a' ⊗ₜ[ℤ] b)
  exact (congrArg L (TensorProduct.add_tmul a a' b)).trans (map_add L _ _)

theorem intervalConcat_add_right {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (a : IntervalTensor X i j) (b b' : IntervalTensor X j k) :
    intervalConcat X hij hjk a (b + b') =
      intervalConcat X hij hjk a b + intervalConcat X hij hjk a b' := by
  let L := intervalConcatBilinearMap X hij hjk
  change L (a ⊗ₜ[ℤ] (b + b')) = L (a ⊗ₜ[ℤ] b) + L (a ⊗ₜ[ℤ] b')
  exact (congrArg L (TensorProduct.tmul_add a b b')).trans (map_add L _ _)

theorem intervalConcat_smul_left {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (n : ℤ) (a : IntervalTensor X i j) (b : IntervalTensor X j k) :
    intervalConcat X hij hjk (n • a) b = n • intervalConcat X hij hjk a b := by
  let L := intervalConcatBilinearMap X hij hjk
  change L ((n • a) ⊗ₜ[ℤ] b) = n • L (a ⊗ₜ[ℤ] b)
  exact (congrArg L (TensorProduct.smul_tmul' n a b).symm).trans (map_smul L _ _)

theorem intervalConcat_smul_right {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (n : ℤ) (a : IntervalTensor X i j) (b : IntervalTensor X j k) :
    intervalConcat X hij hjk a (n • b) = n • intervalConcat X hij hjk a b := by
  let L := intervalConcatBilinearMap X hij hjk
  change L (a ⊗ₜ[ℤ] (n • b)) = n • L (a ⊗ₜ[ℤ] b)
  exact (congrArg L (TensorProduct.tmul_smul n a b)).trans (map_smul L _ _)

/-- Associativity at actual numerical adjacent intervals. Both sides land in the same
physical segment with the same dependent factor at every slot. -/
theorem intervalConcat_assoc {i j k l : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    (a : IntervalTensor X i j) (b : IntervalTensor X j k) (c : IntervalTensor X k l) :
    intervalConcat X (hij.trans hjk) hkl (intervalConcat X hij hjk a b) c =
      intervalConcat X hij (hjk.trans hkl) a (intervalConcat X hjk hkl b c) := by
  induction a using PiTensorProduct.induction_on with
  | add a₁ a₂ h₁ h₂ =>
      simp only [intervalConcat_add_left, h₁, h₂]
  | smul_tprod na fa =>
      simp only [intervalConcat_smul_left]
      apply congrArg (fun x : IntervalTensor X i l => na • x)
      induction b using PiTensorProduct.induction_on with
      | add b₁ b₂ h₁ h₂ =>
          simp only [intervalConcat_add_left, intervalConcat_add_right, h₁, h₂]
      | smul_tprod nb fb =>
          simp only [intervalConcat_smul_left, intervalConcat_smul_right]
          apply congrArg (fun x : IntervalTensor X i l => nb • x)
          induction c using PiTensorProduct.induction_on with
          | add c₁ c₂ h₁ h₂ =>
              simp only [intervalConcat_add_right, h₁, h₂]
          | smul_tprod nc fc =>
              simp only [intervalConcat_smul_right]
              apply congrArg (fun x : IntervalTensor X i l => nc • x)
              simp only [intervalConcat_tprod]
              apply congrArg (PiTensorProduct.tprod ℤ)
              funext p
              by_cases hpj : p.val < j
              · have hpk : p.val < k := hpj.trans_le hjk
                simp [hpj, hpk]
              · by_cases hpk : p.val < k <;> simp [hpj, hpk]

variable {C : Type v} [AddCommGroup C]

/-- The only full-length contraction in the printed path ring is exactly the map
induced by the given integral multilinear tensor. -/
def terminalContract (r : ℕ) (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C) :
    IntervalTensor X 0 r →ₗ[ℤ] C :=
  PiTensorProduct.lift a

theorem terminalContract_reads (r : ℕ)
    (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)
    (f : ∀ p : Segment 0 r, X p.val) :
    terminalContract X r a (PiTensorProduct.tprod ℤ f) = a f :=
  PiTensorProduct.lift.tprod f

end PhysicalIntervals


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped BigOperators TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

section Sums

variable (X : ℕ → Type u) [∀ n, AddCommGroup (X n)]

theorem intervalConcat_sum_left {D : Type*} (I : Finset D) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (f : D → IntervalTensor X i j)
    (b : IntervalTensor X j k) :
    intervalConcat X hij hjk (∑ x ∈ I, f x) b =
      ∑ x ∈ I, intervalConcat X hij hjk (f x) b := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [intervalConcat_zero_left]
  | insert x I hx ih => simp [hx, intervalConcat_add_left, ih]

theorem intervalConcat_sum_right {D : Type*} (I : Finset D) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (a : IntervalTensor X i j)
    (f : D → IntervalTensor X j k) :
    intervalConcat X hij hjk a (∑ x ∈ I, f x) =
      ∑ x ∈ I, intervalConcat X hij hjk a (f x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [intervalConcat_zero_right]
  | insert x I hx ih => simp [hx, intervalConcat_add_right, ih]

end Sums

section UncontractedRing

variable {X : ℕ → Type u} [∀ n, AddCommGroup (X n)] {r : ℕ}

theorem pathMul_add_left (a a' b : RawPath X r) :
    pathMul (a + a') b = pathMul a b + pathMul a' b := by
  funext p
  change (∑ j : Fin (r + 1), pathTerm (a + a') b p j) =
    (∑ j : Fin (r + 1), pathTerm a b p j) + ∑ j : Fin (r + 1), pathTerm a' b p j
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : p.lo < j ∧ j < p.hi
  · simp only [pathTerm, dite_eq_left h, Pi.add_apply, intervalConcat_add_left]
  · simp [pathTerm, h]

theorem pathMul_add_right (a b b' : RawPath X r) :
    pathMul a (b + b') = pathMul a b + pathMul a b' := by
  funext p
  change (∑ j : Fin (r + 1), pathTerm a (b + b') p j) =
    (∑ j : Fin (r + 1), pathTerm a b p j) + ∑ j : Fin (r + 1), pathTerm a b' p j
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : p.lo < j ∧ j < p.hi
  · simp only [pathTerm, dite_eq_left h, Pi.add_apply, intervalConcat_add_right]
  · simp [pathTerm, h]

theorem pathMul_zero_left (b : RawPath X r) : pathMul 0 b = 0 := by
  funext p
  change (∑ j : Fin (r + 1), pathTerm (0 : RawPath X r) b p j) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : p.lo < j ∧ j < p.hi
  · simp only [pathTerm, dite_eq_left h, Pi.zero_apply, intervalConcat_zero_left]
  · simp [pathTerm, h]

theorem pathMul_zero_right (a : RawPath X r) : pathMul a 0 = 0 := by
  funext p
  change (∑ j : Fin (r + 1), pathTerm a (0 : RawPath X r) p j) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : p.lo < j ∧ j < p.hi
  · simp only [pathTerm, dite_eq_left h, Pi.zero_apply, intervalConcat_zero_right]
  · simp [pathTerm, h]

private def leftTriple (a b c : RawPath X r) (p : Block r) (j k : Fin (r + 1)) :
    IntervalTensor X p.lo.val p.hi.val :=
  if h : p.lo < k ∧ k < p.hi then
    intervalConcat X (Nat.le_of_lt h.1) (Nat.le_of_lt h.2)
      (pathTerm a b ⟨p.lo,k,h.1⟩ j) (c ⟨k,p.hi,h.2⟩)
  else 0

private def rightTriple (a b c : RawPath X r) (p : Block r) (j k : Fin (r + 1)) :
    IntervalTensor X p.lo.val p.hi.val :=
  if h : p.lo < j ∧ j < p.hi then
    intervalConcat X (Nat.le_of_lt h.1) (Nat.le_of_lt h.2)
      (a ⟨p.lo,j,h.1⟩) (pathTerm b c ⟨j,p.hi,h.2⟩ k)
  else 0

private theorem triple_same (a b c : RawPath X r) (p : Block r) (j k : Fin (r + 1)) :
    leftTriple a b c p j k = rightTriple a b c p j k := by
  by_cases h : p.lo < j ∧ j < k ∧ k < p.hi
  · have hk : p.lo < k ∧ k < p.hi := ⟨h.1.trans h.2.1,h.2.2⟩
    have hj : p.lo < j ∧ j < p.hi := ⟨h.1,h.2.1.trans h.2.2⟩
    have hl : p.lo < j ∧ j < k := ⟨h.1,h.2.1⟩
    have hr : j < k ∧ k < p.hi := h.2
    simp only [leftTriple, rightTriple, dite_eq_left hk, dite_eq_left hj, pathTerm, dite_eq_left hl, dite_eq_left hr]
    exact intervalConcat_assoc X (Nat.le_of_lt h.1) (Nat.le_of_lt h.2.1) (Nat.le_of_lt h.2.2)
      (a ⟨p.lo,j,h.1⟩) (b ⟨j,k,h.2.1⟩) (c ⟨k,p.hi,h.2.2⟩)
  · have hl : leftTriple a b c p j k = 0 := by
      by_cases hk : p.lo < k ∧ k < p.hi
      · have hinner : ¬ (p.lo < j ∧ j < k) := fun q => h ⟨q.1,q.2,hk.2⟩
        simp [leftTriple, hk, pathTerm, hinner, intervalConcat_zero_left]
      · simp [leftTriple, hk]
    have hr : rightTriple a b c p j k = 0 := by
      by_cases hj : p.lo < j ∧ j < p.hi
      · have hinner : ¬ (j < k ∧ k < p.hi) := fun q => h ⟨hj.1,q.1,q.2⟩
        simp [rightTriple, hj, pathTerm, hinner, intervalConcat_zero_right]
      · simp [rightTriple, hj]
    exact hl.trans hr.symm

/-- Actual raw path multiplication is associative: every finite two-cut convolution
uses the same four ordered endpoints, including all zero cases. -/
theorem pathMul_assoc (a b c : RawPath X r) : pathMul (pathMul a b) c = pathMul a (pathMul b c) := by
  funext p
  calc
    pathMul (pathMul a b) c p = ∑ k : Fin (r + 1), ∑ j : Fin (r + 1), leftTriple a b c p j k := by
      unfold pathMul
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : p.lo < k ∧ k < p.hi
      · simp only [pathTerm, dite_eq_left h, leftTriple, intervalConcat_sum_left]
      · simp [pathTerm, leftTriple, h]
    _ = ∑ j : Fin (r + 1), ∑ k : Fin (r + 1), rightTriple a b c p j k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      exact triple_same a b c p j k
    _ = pathMul a (pathMul b c) p := by
      unfold pathMul
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : p.lo < j ∧ j < p.hi
      · simp only [pathTerm, dite_eq_left h, rightTriple, intervalConcat_sum_right]
      · simp [pathTerm, rightTriple, h]

/-- The underlying addition is the literal coordinate addition, not a new encoding. -/
@[instance_reducible]
def rawPathRing : NonUnitalRing (RawPath X r) where
  toAddCommGroup := (inferInstance : AddCommGroup (RawPath X r))
  mul := pathMul
  mul_assoc := pathMul_assoc
  zero_mul := pathMul_zero_left
  mul_zero := pathMul_zero_right
  left_distrib := pathMul_add_right
  right_distrib := pathMul_add_left

end UncontractedRing


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped BigOperators TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v

section TerminalCollapse

variable (X : ℕ → Type u) [∀ n, AddCommGroup (X n)]
variable {r : ℕ} (hr : 0 < r)

def topSlot : Block r :=
  ⟨⟨0, Nat.zero_lt_succ r⟩, Fin.last r, hr⟩

def topRead : RawPath X r →ₗ[ℤ] IntervalTensor X 0 r :=
  LinearMap.proj (topSlot hr)

def topInsert : IntervalTensor X 0 r →ₗ[ℤ] RawPath X r :=
  LinearMap.single ℤ (fun p : Block r => IntervalTensor X p.lo.val p.hi.val) (topSlot hr)

theorem topRead_topInsert (x : IntervalTensor X 0 r) : topRead X hr (topInsert X hr x) = x := by
  exact DFunLike.congr_fun (LinearMap.proj_comp_single_same ℤ
    (fun p : Block r => IntervalTensor X p.lo.val p.hi.val) (topSlot hr)) x

theorem topInsert_zero_else (x : IntervalTensor X 0 r) {p : Block r}
    (h : p ≠ topSlot hr) : topInsert X hr x p = 0 := by
  exact DFunLike.congr_fun (LinearMap.proj_comp_single_ne ℤ
    (fun q : Block r => IntervalTensor X q.lo.val q.hi.val) p (topSlot hr) h) x

theorem topInsert_ann_left (x : IntervalTensor X 0 r) (a : RawPath X r) :
    pathMul (topInsert X hr x) a = 0 := by
  funext p
  change (∑ j : Fin (r + 1), pathTerm (topInsert X hr x) a p j) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : p.lo < j ∧ j < p.hi
  · have hne : (⟨p.lo,j,h.1⟩ : Block r) ≠ topSlot hr := by
      intro e
      have hj : j.val = r := congrArg (fun q : Block r => q.hi.val) e
      have hp : j.val < p.hi.val := h.2
      have hmax := p.hi.isLt
      omega
    simp only [pathTerm, dite_eq_left h, topInsert_zero_else X hr x hne, intervalConcat_zero_left]
  · simp [pathTerm,h]

theorem topInsert_ann_right (x : IntervalTensor X 0 r) (a : RawPath X r) :
    pathMul a (topInsert X hr x) = 0 := by
  funext p
  change (∑ j : Fin (r + 1), pathTerm a (topInsert X hr x) p j) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : p.lo < j ∧ j < p.hi
  · have hne : (⟨j,p.hi,h.2⟩ : Block r) ≠ topSlot hr := by
      intro e
      have hj : j.val = 0 := congrArg (fun q : Block r => q.lo.val) e
      have hp : p.lo.val < j.val := h.1
      omega
    simp only [pathTerm, dite_eq_left h, topInsert_zero_else X hr x hne, intervalConcat_zero_right]
  · simp [pathTerm,h]

abbrev Proper : Submodule ℤ (RawPath X r) := (topRead X hr).ker

def eraseTop : RawPath X r →ₗ[ℤ] RawPath X r :=
  LinearMap.id - (topInsert X hr).comp (topRead X hr)

theorem eraseTop_add_top (a : RawPath X r) :
    eraseTop X hr a + topInsert X hr (topRead X hr a) = a := by
  change (a - topInsert X hr (topRead X hr a)) + topInsert X hr (topRead X hr a) = a
  exact sub_add_cancel _ _

theorem topRead_eraseTop (a : RawPath X r) : topRead X hr (eraseTop X hr a) = 0 := by
  change topRead X hr (a - topInsert X hr (topRead X hr a)) = 0
  rw [map_sub, topRead_topInsert, sub_self]

def properRead : RawPath X r →ₗ[ℤ] Proper X hr :=
  (eraseTop X hr).codRestrict (Proper X hr) (fun a => LinearMap.mem_ker.mpr (topRead_eraseTop X hr a))

theorem eraseTop_mul_left (a b : RawPath X r) :
    pathMul (eraseTop X hr a) b = pathMul a b := by
  calc
    pathMul (eraseTop X hr a) b =
      pathMul (eraseTop X hr a) b + pathMul (topInsert X hr (topRead X hr a)) b := by
        rw [topInsert_ann_left, add_zero]
    _ = pathMul (eraseTop X hr a + topInsert X hr (topRead X hr a)) b :=
      (pathMul_add_left _ _ _).symm
    _ = pathMul a b := by rw [eraseTop_add_top]

theorem eraseTop_mul_right (a b : RawPath X r) :
    pathMul a (eraseTop X hr b) = pathMul a b := by
  calc
    pathMul a (eraseTop X hr b) =
      pathMul a (eraseTop X hr b) + pathMul a (topInsert X hr (topRead X hr b)) := by
        rw [topInsert_ann_right, add_zero]
    _ = pathMul a (eraseTop X hr b + topInsert X hr (topRead X hr b)) :=
      (pathMul_add_right _ _ _).symm
    _ = pathMul a b := by rw [eraseTop_add_top]

variable {C : Type v} [AddCommGroup C]

/-- The ordinary path ring's additive group: the proper tensor intervals and one output group.
The rejected raw full interval is not retained as a hidden coordinate. -/
abbrev Contracted := Proper X hr × C

def contractWrite (a : IntervalTensor X 0 r →ₗ[ℤ] C) :
    RawPath X r →ₗ[ℤ] Contracted (C:=C) X hr :=
  (properRead X hr).prod (a.comp (topRead X hr))

/-- The input top coefficient is ignored in multiplication, and the new top coefficient
is obtained by applying the given actual multilinear tensor's linearization once. -/
def contractedMul (a : IntervalTensor X 0 r →ₗ[ℤ] C)
    (g h : Contracted (C:=C) X hr) : Contracted (C:=C) X hr :=
  contractWrite X hr a (pathMul g.1.val h.1.val)

theorem contractedMul_assoc (a : IntervalTensor X 0 r →ₗ[ℤ] C)
    (x y z : Contracted (C:=C) X hr) :
    contractedMul X hr a (contractedMul X hr a x y) z =
      contractedMul X hr a x (contractedMul X hr a y z) := by
  change contractWrite X hr a
      (pathMul (eraseTop X hr (pathMul x.1.val y.1.val)) z.1.val) =
    contractWrite X hr a
      (pathMul x.1.val (eraseTop X hr (pathMul y.1.val z.1.val)))
  rw [eraseTop_mul_left, eraseTop_mul_right, pathMul_assoc]

theorem contractedMul_add_left (a : IntervalTensor X 0 r →ₗ[ℤ] C)
    (x y z : Contracted (C:=C) X hr) :
    contractedMul X hr a (x + y) z = contractedMul X hr a x z + contractedMul X hr a y z := by
  change contractWrite X hr a (pathMul (x.1.val + y.1.val) z.1.val) =
    contractWrite X hr a (pathMul x.1.val z.1.val) + contractWrite X hr a (pathMul y.1.val z.1.val)
  rw [pathMul_add_left, map_add]

theorem contractedMul_add_right (a : IntervalTensor X 0 r →ₗ[ℤ] C)
    (x y z : Contracted (C:=C) X hr) :
    contractedMul X hr a x (y + z) = contractedMul X hr a x y + contractedMul X hr a x z := by
  change contractWrite X hr a (pathMul x.1.val (y.1.val + z.1.val)) =
    contractWrite X hr a (pathMul x.1.val y.1.val) + contractWrite X hr a (pathMul x.1.val z.1.val)
  rw [pathMul_add_right, map_add]

theorem contractedMul_zero_left (a : IntervalTensor X 0 r →ₗ[ℤ] C) (x : Contracted (C:=C) X hr) :
    contractedMul X hr a 0 x = 0 := by
  change contractWrite X hr a (pathMul 0 x.1.val) = 0
  rw [pathMul_zero_left,map_zero]

theorem contractedMul_zero_right (a : IntervalTensor X 0 r →ₗ[ℤ] C) (x : Contracted (C:=C) X hr) :
    contractedMul X hr a x 0 = 0 := by
  change contractWrite X hr a (pathMul x.1.val 0) = 0
  rw [pathMul_zero_right,map_zero]

/-- The actual unitalization input is the contracted path ring, not the raw tensor ring. -/
@[instance_reducible]
def contractedRing (a : IntervalTensor X 0 r →ₗ[ℤ] C) : NonUnitalRing (Contracted (C:=C) X hr) where
  toAddCommGroup := (inferInstance : AddCommGroup (Contracted (C:=C) X hr))
  mul := contractedMul X hr a
  mul_assoc := contractedMul_assoc X hr a
  zero_mul := contractedMul_zero_left X hr a
  mul_zero := contractedMul_zero_right X hr a
  left_distrib := contractedMul_add_right X hr a
  right_distrib := contractedMul_add_left X hr a

def ContractedDepth (x : Contracted (C:=C) X hr) (d : ℕ) : Prop :=
  HasDepth x.1.val d ∧ (r < d → x.2 = 0)

theorem eraseTop_depth {p : RawPath X r} {d : ℕ} (h : HasDepth p d) :
    HasDepth (eraseTop X hr p) d := by
  intro q hq
  by_cases heq : q = topSlot hr
  · subst q
    exact topRead_eraseTop X hr p
  · change p q - topInsert X hr (topRead X hr p) q = 0
    rw [h q hq, topInsert_zero_else X hr _ heq, sub_zero]

theorem contractedDepth_one (x : Contracted (C:=C) X hr) : ContractedDepth X hr x 1 :=
  ⟨depth_one _, fun h => (Nat.not_lt_of_ge hr h).elim⟩

theorem contractedDepth_too_long {x : Contracted (C:=C) X hr}
    (h : ContractedDepth X hr x (r + 1)) : x = 0 :=
  Prod.ext (Subtype.ext (depth_too_long h.1)) (h.2 (Nat.lt_succ_self r))

theorem contractedDepth_mul (a : IntervalTensor X 0 r →ₗ[ℤ] C)
    {x y : Contracted (C:=C) X hr} {d e : ℕ}
    (hx : ContractedDepth X hr x d) (hy : ContractedDepth X hr y e) :
    ContractedDepth X hr (contractedMul X hr a x y) (d + e) := by
  have h := depth_pathMul hx.1 hy.1
  refine ⟨eraseTop_depth X hr h, ?_⟩
  intro he
  change a (topRead X hr (pathMul x.1.val y.1.val)) = 0
  have hz : topRead X hr (pathMul x.1.val y.1.val) = 0 := by
    apply h (topSlot hr)
    change r - 0 < d + e
    simpa only [Nat.sub_zero] using he
  rw [hz,map_zero]

end TerminalCollapse


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped commutatorElement

namespace InvariantsUniversality.LastLayer1581

universe u v

open scoped IntegralPathUnitization

section ActualPath

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)]
variable {r : ℕ} (hr : 0 < r)
variable {C : Type v} [AddCommGroup C]

theorem contractedDepth_zero (d : ℕ) : ContractedDepth X hr (0 : Contracted (C:=C) X hr) d :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem contractedDepth_add {d : ℕ} {x y : Contracted (C:=C) X hr}
    (hx : ContractedDepth X hr x d) (hy : ContractedDepth X hr y d) :
    ContractedDepth X hr (x+y) d := by
  constructor
  · intro q hq
    change x.1.val q + y.1.val q = 0
    rw [hx.1 q hq,hy.1 q hq,add_zero]
  · intro he
    change x.2+y.2=0
    rw [hx.2 he,hy.2 he,add_zero]

theorem contractedDepth_neg {d : ℕ} {x : Contracted (C:=C) X hr}
    (hx : ContractedDepth X hr x d) : ContractedDepth X hr (-x) d := by
  constructor
  · intro q hq
    change -(x.1.val q)=0
    rw [hx.1 q hq,neg_zero]
  · intro he
    change -x.2=0
    rw [hx.2 he,neg_zero]

variable (a : IntervalTensor X 0 r →ₗ[ℤ] C)

def actualPathDepth :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr a
    UnitDepthData (Contracted (C:=C) X hr) := by
  letI : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr a
  refine
    { layer := fun d =>
        { carrier := {x | ContractedDepth X hr x d}
          zero_mem' := contractedDepth_zero X hr d
          add_mem' := contractedDepth_add X hr
          neg_mem' := contractedDepth_neg X hr }
      descending := ?_
      layerOne := ?_
      layerMul := ?_ }
  · intro m n h x hx
    exact ⟨fun q hq => hx.1 q (lt_of_lt_of_le hq h), fun hq => hx.2 (lt_of_lt_of_le hq h)⟩
  · ext x
    exact iff_true_intro (contractedDepth_one X hr x)
  · intro d e x y hx hy
    exact contractedDepth_mul X hr a hx hy

theorem actualPathGroup_class_at_most :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr a
    lower (OnePlus (Contracted (C:=C) X hr)) r = ⊥ := by
  let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr a
  apply (actualPathDepth X hr a).lowerCentral_vanishes
  refine le_antisymm ?_ bot_le
  intro x hx
  exact AddSubgroup.mem_bot.mpr (contractedDepth_too_long X hr hx)

/-- A positive power of length n+1 in the actual contracted multiplication. -/
noncomputable def positivePathPower (x : Contracted (C:=C) X hr) : ℕ → Contracted (C:=C) X hr
  | 0 => x
  | n + 1 => contractedMul X hr a (positivePathPower x n) x

theorem positivePathPower_depth (x : Contracted (C:=C) X hr) (n : ℕ) :
    ContractedDepth X hr (positivePathPower X hr a x n) (n + 1) := by
  induction n with
  | zero => exact contractedDepth_one X hr x
  | succ n ih =>
      exact contractedDepth_mul X hr a ih (contractedDepth_one X hr x)

theorem actualPathCoordinate_nil (x : Contracted (C:=C) X hr) :
    let _ : NonUnitalRing (Contracted (C:=C) X hr) := contractedRing X hr a
    IsNilpotent (x : U (Contracted (C:=C) X hr)) := by
  let T := Contracted (C:=C) X hr
  let _ : NonUnitalRing T := contractedRing X hr a
  have hp (n : ℕ) :
      (x : U T) ^ (n + 1) = (positivePathPower X hr a x n : U T) := by
    induction n with
    | zero => simp [positivePathPower]
    | succ n ih =>
        change (x : U T) ^ ((n+1)+1) = ((positivePathPower X hr a x n * x : T) : U T)
        rw [pow_succ,ih,← Unitization.inr_mul]
  refine ⟨r + 1, ?_⟩
  rw [hp r, contractedDepth_too_long X hr (positivePathPower_depth X hr a x r), Unitization.inr_zero]

end ActualPath


end InvariantsUniversality.LastLayer1581
end

section
set_option autoImplicit false

open scoped TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v

theorem block_eq_ends {r : ℕ} (p q : Block r) (hlo : p.lo = q.lo)
    (hhi : p.hi = q.hi) : p = q := by
  cases p
  cases q
  cases hlo
  cases hhi
  rfl

section ActualCells

variable (X : ℕ → Type u) [∀ n, AddCommGroup (X n)]
variable {r : ℕ}

def pathCell (p : Block r) (x : IntervalTensor X p.lo.val p.hi.val) :
    RawPath X r := Pi.single p x

theorem pathCell_here (p : Block r) (x : IntervalTensor X p.lo.val p.hi.val) :
    pathCell X p x p = x :=
  DFunLike.congr_fun (LinearMap.proj_comp_single_same ℤ
    (fun q : Block r => IntervalTensor X q.lo.val q.hi.val) p) x

theorem pathCell_other {p q : Block r} (h : q ≠ p)
    (x : IntervalTensor X p.lo.val p.hi.val) : pathCell X p x q = 0 :=
  DFunLike.congr_fun (LinearMap.proj_comp_single_ne ℤ
    (fun s : Block r => IntervalTensor X s.lo.val s.hi.val) q p h) x

end ActualCells

section ActualWord

variable (X : ℕ → Type u) [∀ n, AddCommGroup (X n)]
variable {r : ℕ} (hr : 0 < r) {C : Type v} [AddCommGroup C]
variable (a : MultilinearMap ℤ (fun p : Segment 0 r => X p.val) C)

theorem contractWrite_pathMul (x y : RawPath X r) :
    contractedMul X hr (terminalContract X r a)
      (contractWrite X hr (terminalContract X r a) x)
      (contractWrite X hr (terminalContract X r a) y) =
        contractWrite X hr (terminalContract X r a) (pathMul x y) := by
  change contractWrite X hr (terminalContract X r a)
    (pathMul (eraseTop X hr x) (eraseTop X hr y)) = _
  rw [eraseTop_mul_left, eraseTop_mul_right]

def endpoint (r n : ℕ) (h : n ≤ r) : Fin (r+1) := ⟨n, Nat.lt_succ_of_le h⟩

def physicalEdge {n : ℕ} (hn : n < r) : Block r :=
  ⟨endpoint r n hn.le, endpoint r (n+1) hn, Nat.lt_succ_self n⟩

end ActualWord

end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

abbrev axesFor (L : Type u) : ℕ → Type u := fun _ => L →₀ ℤ

def colorBasis {L : Type u} (l : L) : L →₀ ℤ := Finsupp.single l 1

theorem colorBasis_injective {L : Type u} : Function.Injective (colorBasis (L:=L)) :=
  Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0)

theorem colorBasis_ne_zero {L : Type u} (l : L) : colorBasis l ≠ 0 := by
  intro h
  have e := congrArg (fun z : L →₀ ℤ => z l) h
  simp [colorBasis] at e

end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped BigOperators TensorProduct InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v

section LastColor

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)]
variable {C : Type u} [AddCommGroup C] {r : ℕ} (hr : 0 < r)
variable (a : IntervalTensor X 0 r →ₗ[ℤ] C)

theorem strict_width_unless_top (p : Block r) (h : p ≠ topSlot hr) :
    p.hi.val - p.lo.val < r := by
  by_contra hp
  have hh := p.hi.isLt
  have hlow : p.lo.val = 0 := by omega
  have hhigh : p.hi.val = r := by omega
  exact h (block_eq_ends _ _ (Fin.ext hlow) (Fin.ext hhigh))

/-- At maximum depth the proper coordinates really vanish; multipliclication of two
such elements therefore adds the terminal tensor coordinates. -/
theorem proper_zero_at_last_depth {z : Contracted (C:=C) X hr} (hz : ContractedDepth X hr z r) :
    z.1.val = 0 := by
  funext p
  by_cases hp : p = topSlot hr
  · subst p
    exact LinearMap.mem_ker.mp z.1.property
  · exact hz.1 p (strict_width_unless_top hr p hp)

def lastPathRead :
    let _ := contractedRing X hr a
    Additive (lower (OnePlus (Contracted (C:=C) X hr)) (r-1)) →+ C := by
  letI := contractedRing X hr a
  refine { toFun := fun x => (coordinate (Additive.toMul x).val).2
           map_zero' := rfl
           map_add' := ?_ }
  intro x y
  let p := (Additive.toMul x).val
  let q := (Additive.toMul y).val
  have hp := (actualPathDepth X hr a).lowerCentral_into (r-1) (Additive.toMul x).property
  change ContractedDepth X hr (coordinate p) ((r-1)+1) at hp
  rw [Nat.sub_add_cancel hr] at hp
  have hproper := proper_zero_at_last_depth X hr hp
  have hmul : coordinate p * coordinate q = 0 := by
    change contractWrite X hr a (pathMul (coordinate p).1.val (coordinate q).1.val) = 0
    rw [hproper,pathMul_zero_left,map_zero]
  change (coordinate (p*q)).2 = (coordinate p).2 + (coordinate q).2
  rw [coordinate_mul,hmul,add_zero]
  rfl

end LastColor

def lowRestrict {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H)
    (d : ℕ) : lower G d →* lower H d :=
  (f.comp (lower G d).subtype).codRestrict (lower H d) (fun x =>
    lower_map_le f d (Subgroup.mem_map_of_mem f x.property))

section MagnusCore

variable (I : Type u) {r : ℕ} (hr : 0 < r)

abbrev MagnusCoeff := IntervalTensor (axesFor I) 0 r

abbrev MagnusRing := Contracted (C:=MagnusCoeff I (r:=r)) (axesFor I) hr

@[instance_reducible]
def magnusRing : NonUnitalRing (MagnusRing I hr) :=
  contractedRing (axesFor I) hr LinearMap.id

def magnusRawMark (i : I) : RawPath (axesFor I) r :=
  ∑ p : Fin r, pathCell (axesFor I) (physicalEdge p.isLt)
    (PiTensorProduct.tprod ℤ (fun _ => colorBasis i))

def magnusMarkVal (i : I) : MagnusRing I hr :=
  contractWrite (axesFor I) hr LinearMap.id (magnusRawMark I i)

def magnusGenerator (i : I) :
    let _ := magnusRing I hr
    OnePlus (MagnusRing I hr) := by
  letI := magnusRing I hr
  exact onePlusOfNil (magnusMarkVal I hr i)
    (actualPathCoordinate_nil (axesFor I) hr LinearMap.id (magnusMarkVal I hr i))

/-- The genuine truncated Magnus/Toeplitz representation. Each free generator is placed
on every physical superdiagonal slot by the same actual basis unit. -/
def magnusRepresentation :
    let _ := magnusRing I hr
    FreeNil I r →* OnePlus (MagnusRing I hr) := by
  letI := magnusRing I hr
  exact nilLift (magnusGenerator I hr) (actualPathGroup_class_at_most (axesFor I) hr LinearMap.id)

/-- Natural degree-r coefficient map on the actual last layer. Its injectivity is the
remaining nontrivial Magnus–Witt obligation, deliberately NOT asserted in this slice. -/
def actualMagnusLast : Additive (lastLayer I r) →+ MagnusCoeff I (r:=r) := by
  letI := magnusRing I hr
  exact (lastPathRead (axesFor I) hr LinearMap.id).comp
    (MonoidHom.toAdditive (lowRestrict (magnusRepresentation I hr) (r-1)))

end MagnusCore

section LiteralMagnusCoordinates

variable {r : ℕ}

theorem magnusTerminal_is_id (K : Type u) :
    terminalContract (axesFor K) r (PiTensorProduct.tprod ℤ) =
      (LinearMap.id : MagnusCoeff K (r:=r) →ₗ[ℤ] MagnusCoeff K (r:=r)) := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply,terminalContract_reads,LinearMap.id_apply]

theorem coordinate_onePlusOfNil {A : Type*} [NonUnitalRing A] (x : A)
    (hx : IsNilpotent (x : U A)) : coordinate (onePlusOfNil x hx) = x := by
  change ((onePlusOfNil x hx).val : U A).snd = x
  rw [onePlusOfNil_val,Unitization.snd_add,Unitization.snd_one,Unitization.snd_inr,zero_add]

end LiteralMagnusCoordinates


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

open scoped IntegralPathUnitization

variable (I : Type u) {r : ℕ} (hr : 0 < r)

def physicalMagnusLetter (i : I) :
    let _ := magnusRing I hr
    U (MagnusRing I hr) := by
  letI := magnusRing I hr
  exact (magnusMarkVal I hr i : U (MagnusRing I hr))

def physicalMagnusWords :
    let _ := magnusRing I hr
    Lazard.WordAlgebra I →ₐ[ℤ] U (MagnusRing I hr) := by
  letI := magnusRing I hr
  exact MonoidAlgebra.lift ℤ (U (MagnusRing I hr)) (FreeMonoid I)
    (FreeMonoid.lift (physicalMagnusLetter I hr))

theorem physicalMagnusWords_letter (i : I) :
    let _ := magnusRing I hr
    physicalMagnusWords I hr (Lazard.singleWord (FreeMonoid.of i)) = physicalMagnusLetter I hr i := by
  let _ := magnusRing I hr
  rw [Lazard.singleWord,physicalMagnusWords,MonoidAlgebra.lift_single,
    FreeMonoid.lift_eval_of,one_smul]


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped BigOperators TensorProduct commutatorElement

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

section LiteralSuperdiagonal

variable (I : Type u) {r : ℕ}

theorem magnusRawMark_edge_read (i : I) (p : Fin r) :
    magnusRawMark I (r:=r) i (physicalEdge p.isLt) =
      PiTensorProduct.tprod ℤ (fun _ => colorBasis i) := by
  change (∑ q : Fin r, pathCell (axesFor I) (physicalEdge q.isLt)
    (PiTensorProduct.tprod ℤ (fun _ => colorBasis i))) (physicalEdge p.isLt) = _
  rw [Finset.sum_apply,Finset.sum_eq_single p]
  · exact pathCell_here _ _ _
  · intro q _ hqp
    have hne : physicalEdge p.isLt ≠ physicalEdge q.isLt := by
      intro e
      exact hqp (Fin.ext (congrArg (fun b : Block r => b.lo.val) e).symm)
    exact pathCell_other (axesFor I) hne _
  · intro he
    exact (he (Finset.mem_univ p)).elim

end LiteralSuperdiagonal


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped BigOperators TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

section UniqueMidpoint

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)] {r : ℕ}

/-- The coefficient at the first possible nonvanishing width is the literal product of
the two leading coefficients, not a sum with hidden width choices. -/
theorem pathMul_entry_exact_width {A B : RawPath X r} {m n : ℕ} (ha : HasDepth A m) (hb : HasDepth B n)
    {i j k : Fin (r+1)} (hij : i < j) (hjk : j < k)
    (hm : j.val-i.val = m) (hn : k.val-j.val = n) :
    pathMul A B ⟨i,k,hij.trans hjk⟩ =
      intervalConcat X hij.le hjk.le (A ⟨i,j,hij⟩) (B ⟨j,k,hjk⟩) := by
  change (∑ t : Fin (r+1), pathTerm A B ⟨i,k,hij.trans hjk⟩ t) = _
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp only [pathTerm,dite_eq_left (And.intro hij hjk)]
  · intro t _ hne
    by_cases ht : i < t ∧ t < k
    · by_cases htj : t.val < j.val
      · have hstart : i.val < t.val := ht.1
        have hsmall : t.val-i.val < m := by omega
        simp only [pathTerm,dite_eq_left ht,ha ⟨i,t,ht.1⟩ hsmall,intervalConcat_zero_left]
      · have hdiff : t.val ≠ j.val := fun he => hne (Fin.ext he)
        have hend : t.val < k.val := ht.2
        have hjk' : j.val < k.val := hjk
        have hsmall : k.val-t.val < n := by omega
        simp only [pathTerm,dite_eq_left ht,hb ⟨t,k,ht.2⟩ hsmall,intervalConcat_zero_right]
    · simp only [pathTerm,dite_eq_right ht]

end UniqueMidpoint


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped TensorProduct InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

variable (I : Type u) {r : ℕ}

def rawMagnusWord : List I → RawPath (axesFor I) r
  | [] => 0
  | [i] => magnusRawMark I i
  | i :: j :: w => pathMul (magnusRawMark I i) (rawMagnusWord (j::w))

theorem rawMagnusWord_depth (w : List I) :
    HasDepth (rawMagnusWord I (r:=r) w) w.length := by
  induction w with
  | nil =>
      intro p hp
      exact (Nat.not_lt_zero _ hp).elim
  | cons i w ih =>
      cases w with
      | nil => exact depth_one _
      | cons j w =>
          simpa only [rawMagnusWord,List.length_cons,Nat.add_comm] using
            depth_pathMul (depth_one (magnusRawMark I (r:=r) i)) ih

def wordOnInterval (w : List I) (lo hi : ℕ) (h : w.length = hi-lo) : Segment lo hi → I :=
  fun p => w.get ⟨p.val-lo,by
    have h₁ := p.property.1
    have h₂ := p.property.2
    omega⟩

/-- The product of actual uniform superdiagonal marks reads the ordered word
on every physical interval of its exact length. Every convolution has a unique midpoint. -/
theorem rawMagnusWord_entry (w : List I) (p : Block r)
    (h : w.length = p.hi.val-p.lo.val) :
    rawMagnusWord I w p =
      PiTensorProduct.tprod ℤ (fun t => colorBasis (wordOnInterval I w p.lo.val p.hi.val h t)) := by
  induction w generalizing p with
  | nil =>
      have hs := p.strict
      simp only [List.length_nil] at h
      omega
  | cons x w ih =>
      cases w with
      | nil =>
          have he : p.hi.val = p.lo.val+1 := by
            have hs := p.strict
            simp only [List.length_cons,List.length_nil] at h
            omega
          have hl : p.lo.val < r := by have hp := p.hi.isLt; omega
          have hp : physicalEdge hl = p :=
            block_eq_ends _ _ rfl (Fin.ext he.symm)
          have hg := magnusRawMark_edge_read I x ⟨p.lo.val,hl⟩
          rw [hp] at hg
          rw [rawMagnusWord,hg]
          apply congrArg (PiTensorProduct.tprod ℤ)
          funext t
          apply congrArg colorBasis
          unfold wordOnInterval
          have hlo := t.property.1
          have hhi := t.property.2
          symm
          calc
            _ = List.get [x] (0 : Fin 1) := congrArg (List.get [x]) (Fin.ext (by
              change t.val - p.lo.val = 0
              omega))
            _ = x := rfl
      | cons y w =>
          let mid : Fin (r+1) := endpoint r (p.lo.val+1) (by
            have hh := p.hi.isLt
            have hl := p.strict
            omega)
          have h₁ : p.lo < mid := Nat.lt_succ_self _
          have h₂ : mid < p.hi := by
            have h' : mid.val = p.lo.val+1 := rfl
            simp only [List.length_cons] at h
            omega
          have ht : (y::w).length = p.hi.val-mid.val := by
            have h' : mid.val = p.lo.val+1 := rfl
            simp only [List.length_cons] at h ⊢
            omega
          have hl : p.lo.val < r := by have hp := p.hi.isLt; have hs := p.strict; omega
          have hh := pathMul_entry_exact_width (axesFor I) (m:=1) (n:=(y::w).length)
            (depth_one (magnusRawMark I (r:=r) x)) (rawMagnusWord_depth I (y::w))
            h₁ h₂ (by have hm : mid.val = p.lo.val+1 := rfl; omega) ht.symm
          change pathMul (magnusRawMark I x) (rawMagnusWord I (y::w)) p = _ at hh
          let V := axesFor I
          let f : ∀ t : Segment p.lo.val mid.val, V t.val := fun _ => colorBasis x
          let g : ∀ t : Segment mid.val p.hi.val, V t.val :=
            fun t => colorBasis (wordOnInterval I (y::w) mid.val p.hi.val ht t)
          have hEdge : magnusRawMark I x (⟨p.lo,mid,h₁⟩ : Block r) =
              PiTensorProduct.tprod ℤ f :=
            magnusRawMark_edge_read I x ⟨p.lo.val,hl⟩
          have hTail : rawMagnusWord I (y::w) (⟨mid,p.hi,h₂⟩ : Block r) =
              PiTensorProduct.tprod ℤ g :=
            ih ⟨mid,p.hi,h₂⟩ ht
          have hConcat := congrArg₂ (intervalConcat V h₁.le h₂.le) hEdge hTail
          have hprod := intervalConcat_tprod V h₁.le h₂.le f g
          change pathMul (magnusRawMark I x) (rawMagnusWord I (y::w)) p = _
          refine hh.trans (hConcat.trans (hprod.trans ?_))
          apply congrArg (PiTensorProduct.tprod ℤ)
          funext t
          have hm : mid.val = p.lo.val+1 := rfl
          have ht₁ := t.property.1
          have ht₂ := t.property.2
          by_cases hh' : t.val < mid.val
          · simp only [dite_eq_left hh', f]
            apply congrArg colorBasis
            unfold wordOnInterval
            rw [show (⟨t.val-p.lo.val,_⟩ : Fin (x::y::w).length) = 0 by
              apply Fin.ext
              change t.val-p.lo.val = 0
              omega]
            exact List.get_cons_zero.symm
          · simp only [dite_eq_right hh', g]
            apply congrArg colorBasis
            unfold wordOnInterval
            let j : Fin (y::w).length := ⟨t.val-mid.val,by omega⟩
            have hlt : t.val-p.lo.val < (x::y::w).length := by omega
            have hj : j.succ = (⟨t.val-p.lo.val,hlt⟩ : Fin (x::y::w).length) := by
              apply Fin.ext
              change t.val-mid.val+1 = t.val-p.lo.val
              omega
            exact List.get_cons_succ'.symm.trans (congrArg (List.get (x::y::w)) hj)

variable (hr : 0 < r)

theorem physicalMagnusWords_nonempty_monomial (w : List I) (hw : w ≠ []) :
    let _ := magnusRing I hr
    physicalMagnusWords I hr (Lazard.singleWord (FreeMonoid.ofList w)) =
      (contractWrite (axesFor I) hr LinearMap.id (rawMagnusWord I w) : U (MagnusRing I hr)) := by
  dsimp only
  let _ := magnusRing I hr
  induction w with
  | nil => exact (hw rfl).elim
  | cons i w ih =>
      cases w with
      | nil => exact physicalMagnusWords_letter I hr i
      | cons j w =>
          have hf : Lazard.singleWord (FreeMonoid.ofList (i::j::w)) =
              Lazard.singleWord (FreeMonoid.of i) * Lazard.singleWord (FreeMonoid.ofList (j::w)) :=
            by
              change MonoidAlgebra.single (FreeMonoid.ofList (i::j::w)) (1 : ℤ) =
                MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ) *
                  MonoidAlgebra.single (FreeMonoid.ofList (j::w)) (1 : ℤ)
              rw [FreeMonoid.ofList_cons,MonoidAlgebra.single_mul_single,one_mul]
          rw [hf,map_mul,physicalMagnusWords_letter,ih (List.cons_ne_nil _ _),physicalMagnusLetter]
          let A : MagnusRing I hr := magnusMarkVal I hr i
          let B : MagnusRing I hr := contractWrite (axesFor I) hr LinearMap.id (rawMagnusWord I (j::w))
          change (A : U (MagnusRing I hr)) * (B : U (MagnusRing I hr)) = _
          refine (Unitization.inr_mul ℤ A B).symm.trans ?_
          apply congrArg (Unitization.inr : MagnusRing I hr → U (MagnusRing I hr))
          have hh := contractWrite_pathMul (axesFor I) hr
            (PiTensorProduct.tprod ℤ :
              MultilinearMap ℤ (fun p : Segment 0 r => axesFor I p.val) (MagnusCoeff I (r:=r)))
            (magnusRawMark I i) (rawMagnusWord I (j::w))
          rw [magnusTerminal_is_id I] at hh
          exact hh

def physicalTerminalRead : Lazard.WordAlgebra I →ₗ[ℤ] MagnusCoeff I (r:=r) := by
  letI := magnusRing I hr
  exact (LinearMap.snd ℤ _ _).comp ((Unitization.sndHom ℤ ℤ (MagnusRing I hr)).comp
    (physicalMagnusWords I hr).toLinearMap)

theorem physicalTerminalRead_monomial (w : List I) (h : w.length = r) :
    physicalTerminalRead I hr (Lazard.singleWord (FreeMonoid.ofList w)) =
      PiTensorProduct.tprod ℤ (fun t => colorBasis (wordOnInterval I w 0 r (by simpa only [Nat.sub_zero] using h) t)) := by
  let _ := magnusRing I hr
  have hw : w ≠ [] := by
    intro he
    rw [he,List.length_nil] at h
    omega
  change (physicalMagnusWords I hr (Lazard.singleWord (FreeMonoid.ofList w))).snd.2 = _
  rw [physicalMagnusWords_nonempty_monomial I hr w hw]
  have hl : w.length = (topSlot hr).hi.val - (topSlot hr).lo.val := by
    change w.length = r - 0
    exact h
  exact rawMagnusWord_entry I w (topSlot hr) hl


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped BigOperators TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

/-- The literal full interval has one slot for each integer in Fin r.
The indices keep their actual numerical values. -/
def fullSegmentEquivFin (r : ℕ) : Segment 0 r ≃ Fin r where
  toFun p := ⟨p.val,p.property.2⟩
  invFun p := ⟨p.val,Nat.zero_le _,p.isLt⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Fin.ext rfl

@[instance_reducible]
def fullSegmentFintype (r : ℕ) : Fintype (Segment 0 r) :=
  Fintype.ofEquiv (Fin r) (fullSegmentEquivFin r).symm

attribute [local instance] fullSegmentFintype

variable (I : Type u) {r : ℕ}

/-- Evaluate each actual terminal slot at its prescribed label and
multiply the integer values. This is the exact linear word coefficient. -/
def directTensorWordCoeff (f : Segment 0 r → I) :
    (⨂[ℤ] _t : Segment 0 r, (I →₀ ℤ)) →ₗ[ℤ] ℤ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ (Segment 0 r) ℤ).compLinearMap
    (fun t => Finsupp.lapply (f t)))

theorem directTensorWordCoeff_tprod (f : Segment 0 r → I) (g : Segment 0 r → (I →₀ ℤ)) :
    directTensorWordCoeff I f (PiTensorProduct.tprod ℤ g) = ∏ t, g t (f t) := by
  simp only [directTensorWordCoeff,PiTensorProduct.lift.tprod,MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply,Finsupp.lapply_apply]

open scoped Classical in
/-- A word has coefficient one in its own position and zero in every
other position: an actual differing numerical slot gives a zero factor. -/
theorem directTensorWordCoeff_single (f g : Segment 0 r → I) :
    directTensorWordCoeff I f
      (PiTensorProduct.tprod ℤ (fun t => Finsupp.single (g t) (1 : ℤ))) =
        if g = f then 1 else 0 := by
  rw [directTensorWordCoeff_tprod]
  by_cases h : g = f
  · subst g
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro t _
    exact Finsupp.single_eq_same
  · rw [ite_eq_right h]
    obtain ⟨t,ht⟩ : ∃ t, g t ≠ f t := not_forall.mp (fun h' => h (funext h'))
    exact Finset.prod_eq_zero (Finset.mem_univ t) (Finsupp.single_eq_of_ne (Ne.symm ht))


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped BigOperators TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

variable (I : Type u) {r : ℕ} (hr : 0 < r)

theorem wordOnFullInterval_injective {w v : List I} (hw : w.length = r) (hv : v.length = r)
    (h : wordOnInterval I w 0 r (by simpa only [Nat.sub_zero] using hw) =
      wordOnInterval I v 0 r (by simpa only [Nat.sub_zero] using hv)) : w = v := by
  apply List.ext_get (hw.trans hv.symm)
  intro i hi hj
  exact congrFun h ⟨i,Nat.zero_le _,by omega⟩

def wordColor (w : FreeMonoid I) (h : wordLength I w = r) : Segment 0 r → I :=
  wordOnInterval I (FreeMonoid.toList w) 0 r (by
    exact h)

theorem wordColor_injective {w v : FreeMonoid I}
    (hw : wordLength I w = r) (hv : wordLength I v = r) (h : wordColor I w hw = wordColor I v hv) :
    w = v :=
  FreeMonoid.toList.injective (wordOnFullInterval_injective I hw hv h)

def tensorWordCoeff (f : Segment 0 r → I) : MagnusCoeff I (r:=r) →ₗ[ℤ] ℤ :=
  directTensorWordCoeff I f

open scoped Classical in
theorem tensorWordCoeff_word (w v : FreeMonoid I)
    (hw : wordLength I w = r) (hv : wordLength I v = r) :
    tensorWordCoeff I (wordColor I v hv) (physicalTerminalRead I hr (Lazard.singleWord w)) =
      if w = v then 1 else 0 := by
  have hp := physicalTerminalRead_monomial I hr (FreeMonoid.toList w) hw
  rw [FreeMonoid.ofList_toList] at hp
  rw [hp]
  change directTensorWordCoeff I (wordColor I v hv)
    (PiTensorProduct.tprod ℤ (fun t => Finsupp.single (wordColor I w hw t) (1 : ℤ))) = _
  rw [directTensorWordCoeff_single]
  by_cases he : w = v
  · subst v
    simp
  · have hc : wordColor I w hw ≠ wordColor I v hv :=
      fun h => he (wordColor_injective I hw hv h)
    rw [ite_eq_right hc,ite_eq_right he]

/-- The actual terminal tensor recovers each coefficient of a polynomial supported
on words of the exact prescribed length. It is not a statement about abstract dimensions. -/
theorem physicalTerminalRead_coefficient {p : Lazard.WordAlgebra I}
    (hp : p ∈ exactLengthWords I r) (v : FreeMonoid I) (hv : wordLength I v = r) :
    tensorWordCoeff I (wordColor I v hv) (physicalTerminalRead I hr p) = p.coeff v := by
  classical
  let F := (tensorWordCoeff I (wordColor I v hv)).comp (physicalTerminalRead I hr)
  have hexp : ∑ w ∈ p.coeff.support, p.coeff w • Lazard.singleWord w = p := by
    simpa only [Finsupp.sum,Lazard.singleWord,MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
      using (MonoidAlgebra.sum_coeff_single p)
  change F p = p.coeff v
  conv_lhs => rw [← hexp]
  rw [map_sum]
  simp only [map_smul,F,LinearMap.comp_apply,smul_eq_mul]
  by_cases hvs : v ∈ p.coeff.support
  · rw [Finset.sum_eq_single_of_mem v hvs (fun w hw hne => ?_)]
    · rw [tensorWordCoeff_word I hr v v hv hv,ite_eq_left rfl,mul_one]
    · have hw' : wordLength I w = r := by
        by_contra h
        exact Finsupp.mem_support_iff.mp hw (hp w h)
      rw [tensorWordCoeff_word I hr w v hw' hv,ite_eq_right hne,mul_zero]
  · rw [Finsupp.notMem_support_iff.mp hvs]
    apply Finset.sum_eq_zero
    intro w hw
    have hw' : wordLength I w = r := by
      by_contra h
      exact Finsupp.mem_support_iff.mp hw (hp w h)
    have hne : w ≠ v := fun h => hvs (h ▸ hw)
    rw [tensorWordCoeff_word I hr w v hw' hv,ite_eq_right hne,mul_zero]

theorem physicalTerminalRead_length_kernel {p : Lazard.WordAlgebra I}
    (hp : p ∈ exactLengthWords I r) (hz : physicalTerminalRead I hr p = 0) : p = 0 := by
  apply MonoidAlgebra.coeff_eq_zero.mp
  ext v
  simp only [Finsupp.zero_apply]
  by_cases hv : wordLength I v = r
  · rw [← physicalTerminalRead_coefficient I hr hp v hv,hz,map_zero]
  · exact hp v hv


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped TensorProduct

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v

variable {I : Type v} {X : ℕ → Type u} [∀ n, AddCommGroup (X n)] {r : ℕ}

/-- Evaluate each actual bracket by the difference of the two ordered physical
convolutions. The input is the real raw superdiagonal marking in the Magnus instance. -/
def rawWeightedCommutator (mark : I → RawPath X r) :
    {d : ℕ} → WeightedLieTree I d → RawPath X r
  | _, .atom i => mark i
  | _, .bracket x y =>
    pathMul (rawWeightedCommutator mark x) (rawWeightedCommutator mark y) -
      pathMul (rawWeightedCommutator mark y) (rawWeightedCommutator mark x)

theorem rawWeightedCommutator_depth (mark : I → RawPath X r) {d : ℕ}
    (t : WeightedLieTree I d) : HasDepth (rawWeightedCommutator mark t) (d+1) := by
  induction t with
  | atom i => exact depth_one (mark i)
  | @bracket m n x y hx hy =>
      have hxy := depth_pathMul hx hy
      have hyx := depth_pathMul hy hx
      rw [show (m+1)+(n+1) = (m+n+1)+1 by omega] at hxy
      rw [show (n+1)+(m+1) = (m+n+1)+1 by omega] at hyx
      exact depth_pathSub hxy hyx

/-- Both signs of a weighted physical commutator have their own true cut:
the second cut need not equal the first. This is an exact tensor equality,
before any terminal contraction, free Lie algebra, or Hall–Witt proof. -/
theorem rawWeightedCommutator_entry_at_splits (mark : I → RawPath X r)
    {m n : ℕ} (t : WeightedLieTree I m) (s : WeightedLieTree I n)
    {i j k h : Fin (r+1)} (hij : i < j) (hjh : j < h) (hik : i < k) (hkh : k < h)
    (hm : j.val-i.val=m+1) (hn : h.val-j.val=n+1)
    (hn' : k.val-i.val=n+1) (hm' : h.val-k.val=m+1) :
    rawWeightedCommutator mark (.bracket t s) ⟨i,h,hij.trans hjh⟩ =
      intervalConcat X hij.le hjh.le
        (rawWeightedCommutator mark t ⟨i,j,hij⟩) (rawWeightedCommutator mark s ⟨j,h,hjh⟩) -
      intervalConcat X hik.le hkh.le
        (rawWeightedCommutator mark s ⟨i,k,hik⟩) (rawWeightedCommutator mark t ⟨k,h,hkh⟩) := by
  have ht := rawWeightedCommutator_depth mark t
  have hs := rawWeightedCommutator_depth mark s
  exact congrArg₂ (fun a b : IntervalTensor X i.val h.val => a-b)
    (pathMul_entry_exact_width X ht hs hij hjh hm hn)
    (pathMul_entry_exact_width X hs ht hik hkh hn' hm')

/-- At every physical block of the bracket's exact width the two cut
positions exist as actual finite slots. In particular this includes
the full r-slot used by the original Magnus tensor read. -/
theorem rawWeightedCommutator_entry_exact_width (mark : I → RawPath X r)
    {m n : ℕ} (t : WeightedLieTree I m) (s : WeightedLieTree I n)
    (p : Block r) (hp : p.hi.val - p.lo.val = (m+1)+(n+1)) :
    ∃ j k : Fin (r+1), ∃ h₁ : p.lo < j, ∃ h₂ : j < p.hi,
      ∃ h₃ : p.lo < k, ∃ h₄ : k < p.hi,
      j.val=p.lo.val+(m+1) ∧ k.val=p.lo.val+(n+1) ∧
      rawWeightedCommutator mark (.bracket t s) p =
        intervalConcat X h₁.le h₂.le
          (rawWeightedCommutator mark t ⟨p.lo,j,h₁⟩)
          (rawWeightedCommutator mark s ⟨j,p.hi,h₂⟩) -
        intervalConcat X h₃.le h₄.le
          (rawWeightedCommutator mark s ⟨p.lo,k,h₃⟩)
          (rawWeightedCommutator mark t ⟨k,p.hi,h₄⟩) := by
  have hj : p.lo.val+(m+1) < p.hi.val := by omega
  have hk : p.lo.val+(n+1) < p.hi.val := by omega
  let j : Fin (r+1) := ⟨p.lo.val+(m+1), lt_trans hj p.hi.isLt⟩
  let k : Fin (r+1) := ⟨p.lo.val+(n+1), lt_trans hk p.hi.isLt⟩
  have h₁ : p.lo < j := by change p.lo.val < p.lo.val+(m+1); omega
  have h₂ : j < p.hi := hj
  have h₃ : p.lo < k := by change p.lo.val < p.lo.val+(n+1); omega
  have h₄ : k < p.hi := hk
  have hm : j.val-p.lo.val=m+1 := by change p.lo.val+(m+1)-p.lo.val=m+1; omega
  have hn : p.hi.val-j.val=n+1 := by change p.hi.val-(p.lo.val+(m+1))=n+1; omega
  have hn' : k.val-p.lo.val=n+1 := by change p.lo.val+(n+1)-p.lo.val=n+1; omega
  have hm' : p.hi.val-k.val=m+1 := by change p.hi.val-(p.lo.val+(n+1))=m+1; omega
  exact ⟨j,k,h₁,h₂,h₃,h₄,rfl,rfl,
    rawWeightedCommutator_entry_at_splits mark t s h₁ h₂ h₃ h₄ hm hn hn' hm'⟩


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped BigOperators TensorProduct commutatorElement

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u v

open scoped IntegralPathUnitization

section CommLeading

variable (X : ℕ → Type u) [∀ i, AddCommGroup (X i)] {r : ℕ} (hr : 0 < r)
variable {C : Type v} [AddCommGroup C] (a : IntervalTensor X 0 r →ₗ[ℤ] C)

variable (m n : ℕ)

theorem contractedDepth_sub {d : ℕ} {x y : Contracted (C:=C) X hr}
    (hx : ContractedDepth X hr x d) (hy : ContractedDepth X hr y d) :
    ContractedDepth X hr (x-y) d := by
  rw [sub_eq_add_neg]
  exact contractedDepth_add X hr hx (contractedDepth_neg X hr hy)

/-- The commutator's quadratic leading term survives with exactly positive/negative sign.
Every other term has strictly higher physical degree, even in a noncommutative ring. -/
theorem actual_commutator_leading :
    let _ := contractedRing X hr a
    ∀ x y : OnePlus (Contracted (C:=C) X hr),
      ContractedDepth X hr (coordinate x) m → ContractedDepth X hr (coordinate y) n →
      ∃ E : Contracted (C:=C) X hr, ContractedDepth X hr E (m+n+1) ∧
        coordinate (⁅x,y⁆) = coordinate x * coordinate y - coordinate y * coordinate x + E := by
  dsimp only
  let _ := contractedRing X hr a
  intro x y hx hy
  let z := coordinate x * coordinate y - coordinate y * coordinate x
  have hrev : ContractedDepth X hr (coordinate y * coordinate x) (m+n) := by
    change ContractedDepth X hr (contractedMul X hr a (coordinate y) (coordinate x)) (m+n)
    have h := contractedDepth_mul X hr a hy hx
    rw [Nat.add_comm n m] at h
    exact h
  have hz : ContractedDepth X hr z (m+n) :=
    contractedDepth_sub X hr (contractedDepth_mul X hr a hx hy) hrev
  let E₁ := z * coordinate x⁻¹
  have he₁ : ContractedDepth X hr E₁ (m+n+1) :=
    contractedDepth_mul X hr a hz (contractedDepth_one X hr _)
  have hc : ContractedDepth X hr (z+E₁) (m+n) :=
    contractedDepth_add X hr hz
      ((actualPathDepth X hr a).descending (Nat.le_succ _) he₁)
  let E₂ := (z+E₁) * coordinate y⁻¹
  have he₂ : ContractedDepth X hr E₂ (m+n+1) :=
    contractedDepth_mul X hr a hc (contractedDepth_one X hr _)
  refine ⟨E₁+E₂,contractedDepth_add X hr he₁ he₂,?_⟩
  have h := congrArg (fun w : U (Contracted (C:=C) X hr) => w.snd) (UnitDepthData.commutator_value x y)
  change coordinate (⁅x,y⁆) =
    ((1 : U (Contracted (C:=C) X hr)) + (z : U (Contracted (C:=C) X hr)) *
      unitValue x⁻¹ * unitValue y⁻¹).snd at h
  rw [UnitDepthData.inr_mul_unitValue,UnitDepthData.inr_mul_unitValue,
    Unitization.snd_add,Unitization.snd_one,Unitization.snd_inr,zero_add] at h
  change coordinate (⁅x,y⁆) = z + (E₁+E₂)
  exact h.trans (add_assoc z E₁ E₂)

theorem actual_commutator_quadratic_at_top (hTop : m+n = r) :
    let _ := contractedRing X hr a
    ∀ x y : OnePlus (Contracted (C:=C) X hr),
      ContractedDepth X hr (coordinate x) m → ContractedDepth X hr (coordinate y) n →
      coordinate (⁅x,y⁆) = coordinate x * coordinate y - coordinate y * coordinate x := by
  dsimp only
  let _ := contractedRing X hr a
  intro x y hx hy
  obtain ⟨E,hE,he⟩ := actual_commutator_leading X hr a m n x y hx hy
  rw [hTop] at hE
  rw [he,contractedDepth_too_long X hr hE,add_zero]

end CommLeading


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped TensorProduct commutatorElement InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

variable (I : Type u) {r : ℕ} (hr : 0 < r)

def weightedMagnusGroupValue {d : ℕ} (w : WeightedLieTree I d) :
    let _ := magnusRing I hr
    OnePlus (MagnusRing I hr) := by
  letI := magnusRing I hr
  exact magnusRepresentation I hr (freeNilWeightedWord I w).val

/-- Contract the actual signed raw tensor tree, with the same identity
terminal coefficient used to define the original natural Magnus map. -/
def weightedContractedRaw {d : ℕ} (w : WeightedLieTree I d) : MagnusRing I hr :=
  contractWrite (axesFor I) hr LinearMap.id (rawWeightedCommutator (magnusRawMark I) w)

private theorem magnusContractWrite_pathMul (a b : RawPath (axesFor I) r) :
    let _ := magnusRing I hr
    contractWrite (axesFor I) hr LinearMap.id (pathMul a b) =
      contractWrite (axesFor I) hr LinearMap.id a * contractWrite (axesFor I) hr LinearMap.id b := by
  let _ := magnusRing I hr
  change contractWrite (axesFor I) hr LinearMap.id (pathMul a b) =
    contractedMul (axesFor I) hr LinearMap.id
      (contractWrite (axesFor I) hr LinearMap.id a) (contractWrite (axesFor I) hr LinearMap.id b)
  have h := contractWrite_pathMul (axesFor I) hr
    (PiTensorProduct.tprod ℤ :
      MultilinearMap ℤ (fun p : Segment 0 r => axesFor I p.val) (MagnusCoeff I (r:=r))) a b
  rw [magnusTerminal_is_id I] at h
  exact h.symm

theorem weightedContractedRaw_bracket {m n : ℕ} (t : WeightedLieTree I m) (s : WeightedLieTree I n) :
    let _ := magnusRing I hr
    weightedContractedRaw I hr (.bracket t s) =
      weightedContractedRaw I hr t * weightedContractedRaw I hr s -
      weightedContractedRaw I hr s * weightedContractedRaw I hr t := by
  let _ := magnusRing I hr
  let a : RawPath (axesFor I) r := rawWeightedCommutator (magnusRawMark I (r:=r)) t
  let b : RawPath (axesFor I) r := rawWeightedCommutator (magnusRawMark I (r:=r)) s
  change contractWrite (axesFor I) hr LinearMap.id (pathMul a b-pathMul b a) =
    contractWrite (axesFor I) hr LinearMap.id a * contractWrite (axesFor I) hr LinearMap.id b -
    contractWrite (axesFor I) hr LinearMap.id b * contractWrite (axesFor I) hr LinearMap.id a
  rw [map_sub, magnusContractWrite_pathMul I hr a b, magnusContractWrite_pathMul I hr b a]

private theorem weightedMagnusGroupValue_depth {d : ℕ} (w : WeightedLieTree I d) :
    let _ := magnusRing I hr
    ContractedDepth (axesFor I) hr (coordinate (weightedMagnusGroupValue I hr w)) (d+1) := by
  let _ := magnusRing I hr
  exact (actualPathDepth (axesFor I) hr LinearMap.id).lowerCentral_into d
    (lowRestrict (magnusRepresentation I hr) d (freeNilWeightedWord I w)).property

private theorem weightedMagnusGroupValue_atom (i : I) :
    let _ := magnusRing I hr
    weightedMagnusGroupValue I hr (.atom i) = magnusGenerator I hr i := by
  let _ := magnusRing I hr
  exact nilLift_gen _ _ _

private theorem weightedMagnusGroupValue_bracket {m n : ℕ} (x : WeightedLieTree I m)
    (y : WeightedLieTree I n) :
    let _ := magnusRing I hr
    weightedMagnusGroupValue I hr (.bracket x y) =
      ⁅weightedMagnusGroupValue I hr x,weightedMagnusGroupValue I hr y⁆ := by
  let _ := magnusRing I hr
  exact map_commutatorElement _ _ _

/-- In each weight the genuine group word and the genuine contracted raw tensor tree
agree modulo strictly higher physical path widths. Both use the same uniform Toeplitz marking. -/
theorem physicalWeightedRawMagnus_comparison {d : ℕ} (w : WeightedLieTree I d) :
    let _ := magnusRing I hr
    let a := weightedContractedRaw I hr w
    ContractedDepth (axesFor I) hr a (d+1) ∧
      ContractedDepth (axesFor I) hr (coordinate (weightedMagnusGroupValue I hr w)-a) (d+2) := by
  dsimp only
  let _ := magnusRing I hr
  induction w with
  | atom i =>
      have h : coordinate (weightedMagnusGroupValue I hr (.atom i)) =
          weightedContractedRaw I hr (.atom i) := by
        rw [weightedMagnusGroupValue_atom]
        exact coordinate_onePlusOfNil _ _
      have hz : coordinate (weightedMagnusGroupValue I hr (.atom i)) -
          weightedContractedRaw I hr (.atom i) = 0 := sub_eq_zero.mpr h
      have hdepth : ContractedDepth (axesFor I) hr
          (coordinate (weightedMagnusGroupValue I hr (.atom i)) -
            weightedContractedRaw I hr (.atom i)) 2 :=
        hz.symm ▸ contractedDepth_zero (axesFor I) hr 2
      exact ⟨contractedDepth_one (axesFor I) hr _,hdepth⟩
  | @bracket m n x y hx hy =>
      let A := coordinate (weightedMagnusGroupValue I hr x)
      let B := coordinate (weightedMagnusGroupValue I hr y)
      let P := weightedContractedRaw I hr x
      let Q := weightedContractedRaw I hr y
      let Z : MagnusRing I hr → ℕ → Prop := ContractedDepth (axesFor I) hr
      let C := (LinearMap.id : MagnusCoeff I (r:=r) →ₗ[ℤ] MagnusCoeff I (r:=r))
      have mulDepth {i j : ℕ} {u v : MagnusRing I hr} (hu : Z u i) (hv : Z v j) :
          Z (u * v) (i+j) :=
        contractedDepth_mul (axesFor I) hr C hu hv
      have ha : Z A (m+1) := weightedMagnusGroupValue_depth I hr x
      have hb : Z B (n+1) := weightedMagnusGroupValue_depth I hr y
      obtain ⟨E,hE,he⟩ := actual_commutator_leading (axesFor I) hr C (m+1) (n+1)
        (weightedMagnusGroupValue I hr x) (weightedMagnusGroupValue I hr y) ha hb
      simp only [weightedContractedRaw_bracket,weightedMagnusGroupValue_bracket]
      refine ⟨?_,?_⟩
      · have hq : Z (Q*P) ((m+1)+(n+1)) := by
          have hrev := mulDepth hy.1 hx.1
          rw [Nat.add_comm (n+1) (m+1)] at hrev
          exact hrev
        simpa only [show (m+1)+(n+1) = (m+n+1)+1 by omega] using
          contractedDepth_sub (axesFor I) hr (mulDepth hx.1 hy.1) hq
      · have hpq : Z (A*B-P*Q) ((m+n+1)+2) := by
          have hd : A*B-P*Q = (A-P)*B + P*(B-Q) := by
            rw [sub_mul,mul_sub]
            abel
          rw [hd]
          exact contractedDepth_add (axesFor I) hr
            (show Z ((A-P)*B) ((m+n+1)+2) by
              simpa only [show (m+2)+(n+1) = (m+n+1)+2 by omega] using mulDepth hx.2 hb)
            (show Z (P*(B-Q)) ((m+n+1)+2) by
              simpa only [show (m+1)+(n+2) = (m+n+1)+2 by omega] using mulDepth hx.1 hy.2)
        have hqp : Z (B*A-Q*P) ((m+n+1)+2) := by
          have hd : B*A-Q*P = (B-Q)*A + Q*(A-P) := by
            rw [sub_mul,mul_sub]
            abel
          rw [hd]
          exact contractedDepth_add (axesFor I) hr
            (show Z ((B-Q)*A) ((m+n+1)+2) by
              simpa only [show (n+2)+(m+1) = (m+n+1)+2 by omega] using mulDepth hy.2 ha)
            (show Z (Q*(A-P)) ((m+n+1)+2) by
              simpa only [show (n+1)+(m+2) = (m+n+1)+2 by omega] using mulDepth hy.1 hx.2)
        rw [he]
        have hcorr : (A*B-B*A+E)-(P*Q-Q*P) = (A*B-P*Q)-(B*A-Q*P)+E := by abel
        rw [hcorr]
        exact contractedDepth_add (axesFor I) hr (contractedDepth_sub (axesFor I) hr hpq hqp) (by
          simpa only [show (m+1)+(n+1)+1 = (m+n+1)+2 by omega] using hE)

theorem physicalWeightedRawMagnus_at_terminal (w : WeightedLieTree I (r-1)) :
    actualMagnusLast I hr (Additive.ofMul (freeNilWeightedWord I w)) =
      rawWeightedCommutator (magnusRawMark I) w (topSlot hr) := by
  let _ := magnusRing I hr
  have h := (physicalWeightedRawMagnus_comparison I hr w).2
  rw [show (r-1)+2 = r+1 by omega] at h
  have hz := contractedDepth_too_long (axesFor I) hr h
  exact congrArg Prod.snd (sub_eq_zero.mp hz)


end InvariantsUniversality.LastLayer1581
end
end

section
set_option autoImplicit false

open scoped TensorProduct InvariantsUniversality.LastLayer1581.IntegralPathUnitization

noncomputable section

namespace InvariantsUniversality.LastLayer1581

universe u

attribute [local instance 100] IntegralWordLie.associativeLieRing
attribute [local instance 10000] IntegralWordLie.associativeLieAlgebra

variable (I : Type u) {r : ℕ} (hr : 0 < r)

def physicalLieValue :
    let _ := magnusRing I hr
    IntegralFreeLie ℤ I →ₗ[ℤ] MagnusRing I hr := by
  letI := magnusRing I hr
  exact (Unitization.sndHom ℤ ℤ (MagnusRing I hr)).comp
    ((physicalMagnusWords I hr).toLinearMap.comp (Lazard.integralLieWords I).toLinearMap)

theorem physicalLieValue_of (i : I) :
    let _ := magnusRing I hr
    physicalLieValue I hr (IntegralFreeLie.of ℤ i) = magnusMarkVal I hr i := by
  let _ := magnusRing I hr
  change (physicalMagnusWords I hr (Lazard.integralLieWords I (IntegralFreeLie.of ℤ i))).snd = _
  rw [Lazard.integralLieWords_of,physicalMagnusWords_letter,physicalMagnusLetter,Unitization.snd_inr]

theorem physicalLieValue_bracket (x y : IntegralFreeLie ℤ I) :
    let _ := magnusRing I hr
    physicalLieValue I hr ⁅x,y⁆ =
      physicalLieValue I hr x * physicalLieValue I hr y -
      physicalLieValue I hr y * physicalLieValue I hr x := by
  let _ := magnusRing I hr
  let X : U (MagnusRing I hr) := physicalMagnusWords I hr (Lazard.integralLieWords I x)
  let Y : U (MagnusRing I hr) := physicalMagnusWords I hr (Lazard.integralLieWords I y)
  change (physicalMagnusWords I hr (Lazard.integralLieWords I ⁅x,y⁆)).snd =
    X.snd * Y.snd - Y.snd * X.snd
  have hLift : physicalMagnusWords I hr (Lazard.integralLieWords I ⁅x,y⁆) =
      X * Y - Y * X := by
    rw [LieHom.map_lie,Ring.lie_def,map_sub,map_mul,map_mul]
  have hSub (p q : U (MagnusRing I hr)) : (p - q).snd = p.snd - q.snd :=
    map_sub (Unitization.sndHom ℤ ℤ (MagnusRing I hr)) p q
  rw [hLift,hSub,Unitization.snd_mul X Y,Unitization.snd_mul Y X]
  abel

/-- Dock the genuine free Lie polynomial to the very same raw tensor tree
used by the physical group comparison; only this docking needs FreeLie. -/
theorem physicalLieValue_weightedRaw {d : ℕ} (w : WeightedLieTree I d) :
    let _ := magnusRing I hr
    physicalLieValue I hr (WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) w) =
      weightedContractedRaw I hr w := by
  let _ := magnusRing I hr
  induction w with
  | atom i => exact physicalLieValue_of I hr i
  | bracket x y hx hy =>
      simp only [WeightedLieTree.evaluate, physicalLieValue_bracket, hx, hy]
      exact (weightedContractedRaw_bracket I hr x y).symm

theorem physicalWeightedMagnus_comparison {d : ℕ} (w : WeightedLieTree I d) :
    let _ := magnusRing I hr
    let a := physicalLieValue I hr (WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) w)
    ContractedDepth (axesFor I) hr a (d+1) ∧
      ContractedDepth (axesFor I) hr (coordinate (weightedMagnusGroupValue I hr w)-a) (d+2) := by
  let _ := magnusRing I hr
  dsimp only
  rw [physicalLieValue_weightedRaw I hr w]
  exact physicalWeightedRawMagnus_comparison I hr w

theorem physicalWeightedMagnus_at_terminal (w : WeightedLieTree I (r-1)) :
    actualMagnusLast I hr (Additive.ofMul (freeNilWeightedWord I w)) =
      (physicalLieValue I hr (WeightedLieTree.evaluate (IntegralFreeLie.of ℤ) w)).2 := by
  let _ := magnusRing I hr
  rw [physicalLieValue_weightedRaw I hr w]
  exact physicalWeightedRawMagnus_at_terminal I hr w


end InvariantsUniversality.LastLayer1581
end
end

#print axioms InvariantsUniversality.LastLayer1581.actualMagnusLast
#print axioms InvariantsUniversality.LastLayer1581.physicalTerminalRead_length_kernel
#print axioms InvariantsUniversality.LastLayer1581.physicalWeightedMagnus_at_terminal
