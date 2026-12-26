import IU1077FiniteKernelCountability
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise

set_option autoImplicit false
open scoped Classical Pointwise
namespace IU1077
noncomputable section
open Function

variable {D E : Type} [Group D] [Group E]

abbrev Lamps (D : Type) := D →₀ ZMod 2

/-- Finite support is intrinsic to the base group. -/
@[ext] structure Wr (D : Type) where
  left : Lamps D
  right : D

namespace Wr

def translate (d : D) : Lamps D →+ Lamps D :=
  Finsupp.mapDomain.addMonoidHom (d * ·)

@[simp] theorem translate_one (x : Lamps D) : translate 1 x = x := by
  change Finsupp.mapDomain (fun a : D => 1 * a) x = x
  simp

theorem translate_mul (d e : D) (x : Lamps D) :
    translate (d * e) x = translate d (translate e x) := by
  change Finsupp.mapDomain (fun a => d * e * a) x =
    Finsupp.mapDomain (d * ·) (Finsupp.mapDomain (e * ·) x)
  rw [← Finsupp.mapDomain_comp]
  simp [mul_assoc]

@[simp] theorem translate_single (d e : D) (c : ZMod 2) :
    translate d (Finsupp.single e c) = Finsupp.single (d * e) c :=
  Finsupp.mapDomain_single

theorem translate_apply (d : D) (x : Lamps D) (a : D) :
    translate d x a = x (d⁻¹ * a) := by
  have h := Finsupp.mapDomain_apply_of_injective
    (show Injective (d * ·) from fun _ _ => mul_left_cancel) x (d⁻¹ * a)
  rw [mul_inv_cancel_left] at h
  exact h

instance : Group (Wr D) where
  mul x y := ⟨x.left + translate x.right y.left, x.right * y.right⟩
  one := ⟨0, 1⟩
  inv x := ⟨-translate x.right⁻¹ x.left, x.right⁻¹⟩
  mul_assoc x y z := by
    apply Wr.ext
    · change (x.left + translate x.right y.left) + translate (x.right * y.right) z.left =
        x.left + translate x.right (y.left + translate y.right z.left)
      rw [translate_mul, map_add, add_assoc]
    · exact mul_assoc x.right y.right z.right
  one_mul x := by
    change (⟨0 + translate 1 x.left, 1 * x.right⟩ : Wr D) = x
    rw [zero_add, translate_one, one_mul]
  mul_one x := by
    change (⟨x.left + translate x.right 0, x.right * 1⟩ : Wr D) = x
    rw [map_zero, add_zero, mul_one]
  inv_mul_cancel x := by
    change (⟨-translate x.right⁻¹ x.left + translate x.right⁻¹ x.left,
      x.right⁻¹ * x.right⟩ : Wr D) = ⟨0, 1⟩
    rw [neg_add_cancel, inv_mul_cancel]

def top : Wr D →* D where
  toFun := right
  map_one' := rfl
  map_mul' _ _ := rfl

def move : D →* Wr D where
  toFun d := ⟨0, d⟩
  map_one' := rfl
  map_mul' d e := by
    change (⟨0, d * e⟩ : Wr D) = ⟨0 + translate d 0, d * e⟩
    rw [map_zero, add_zero]

def light (x : Lamps D) : Wr D := ⟨x, 1⟩

theorem light_add (x y : Lamps D) : light (x + y) = light x * light y := by
  change (⟨x + y, 1⟩ : Wr D) = ⟨x + translate 1 y, 1 * 1⟩
  rw [translate_one, one_mul]

theorem factor (x : Wr D) : x = light x.left * move x.right := by
  change x = ⟨x.left + translate 1 0, 1 * x.right⟩
  rw [map_zero, add_zero, one_mul]

theorem conjugate_light (w : Wr D) (x : Lamps D) :
    w * light x * w⁻¹ = light (translate w.right x) := by
  change (⟨w.left + translate w.right x +
    translate (w.right * 1) (-translate w.right⁻¹ w.left),
    w.right * 1 * w.right⁻¹⟩ : Wr D) = ⟨translate w.right x, 1⟩
  rw [mul_one, map_neg, ← translate_mul, mul_inv_cancel, translate_one,
    add_comm w.left, add_assoc, add_neg_cancel, add_zero]

/-- The regular wreath quotient sums the lamps in each fibre. -/
def push (π : D →* E) : Wr D →* Wr E where
  toFun w := ⟨Finsupp.mapDomain π w.left, π w.right⟩
  map_one' := by
    change (⟨Finsupp.mapDomain π 0, π 1⟩ : Wr E) = ⟨0, 1⟩
    rw [map_one, Finsupp.mapDomain_zero]
  map_mul' x y := by
    apply Wr.ext
    · change Finsupp.mapDomain π (x.left + Finsupp.mapDomain (x.right * ·) y.left) =
        Finsupp.mapDomain π x.left +
          Finsupp.mapDomain (π x.right * ·) (Finsupp.mapDomain π y.left)
      rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      simp
    · exact map_mul π x.right y.right

theorem push_surjective (π : D →* E) (h : Surjective π) : Surjective (push π) := by
  rintro ⟨v, e⟩
  obtain ⟨x, rfl⟩ := Finsupp.mapDomain_surjective h v
  obtain ⟨d, rfl⟩ := h e
  exact ⟨⟨x, d⟩, rfl⟩

theorem fg [Group.FG D] : Group.FG (Wr D) := by
  obtain ⟨S, hgen, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG D)
  let lamp (c : ZMod 2) := light (Finsupp.single (1 : D) c)
  let T := (move '' S) ∪ Set.range lamp
  let H := Subgroup.closure T
  refine Group.fg_iff.mpr ⟨T, H.eq_top_iff'.mpr ?_,
    (hfin.image move).union (Set.finite_range lamp)⟩
  have hm (d : D) : move d ∈ H := by
    have hs : Subgroup.closure S ≤ H.comap move := by
      rw [Subgroup.closure_le]
      exact fun s h => Subgroup.subset_closure (Set.mem_union_left _ ⟨s,h,rfl⟩)
    exact hs (show d ∈ Subgroup.closure S by rw [hgen]; trivial)
  have hl (x : Lamps D) : light x ∈ H := by
    induction x using Finsupp.induction_linear with
    | zero => exact H.one_mem
    | add x y hx hy => rw [light_add]; exact H.mul_mem hx hy
    | single d c =>
      have h : lamp c ∈ H := Subgroup.subset_closure (Set.mem_union_right _ ⟨c,rfl⟩)
      have hc := H.mul_mem (H.mul_mem (hm d) h) (H.inv_mem (hm d))
      unfold lamp at hc
      rw [conjugate_light, translate_single, mul_one] at hc
      exact hc
  intro w
  rw [factor w]
  exact H.mul_mem (hl _) (hm _)

end Wr
end
end IU1077
