import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq

/-! Recover a missing Feldman coordinate across a displacement. The crop
can be any subset. The displacement may depend on every other digit, and
on the fine copy position, and can have either sign. -/
noncomputable section
open Function Equiv
namespace ToralAbC.Nested.Descent.Mixed


abbrev Clock (s M c : ℕ) := Fin (s^M*c)
variable {s M c : ℕ}

def unpack {s M c : ℕ} : Clock s M c ≃ (Fin M → Fin s) × Fin c :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finFunctionFinEquiv.symm (Equiv.refl _))

def pattern (r : Fin M) (x : Clock s M c) := (unpack x).1 r

theorem formula (r : Fin M) (x : Clock s M c) :
    (pattern r x).val = x.val / (c*s^r.val) % s := by
  rw [← Nat.div_div_eq_div_mul]
  rfl

/-- Forget exactly one Feldman digit, retaining the residual copy index. -/
def Apart (r : Fin M) (x y : Clock s M c) : Prop :=
  (unpack x).2 = (unpack y).2 ∧
    ∀ i, i ≠ r → (unpack x).1 i = (unpack y).1 i

theorem other {r q : Fin M} {x y : Clock s M c} (h : Apart r x y)
    (hne : q ≠ r) : pattern q x = pattern q y := by
  exact h.2 q hne

def place (s c : ℕ) (r : Fin M) := c*s^(r.val)

theorem expand (x : Clock s M c) :
    x.val = (unpack x).2.val +
      c * ∑ i : Fin M, ((unpack x).1 i).val * s^i.val := by
  have h := congrArg Fin.val (unpack.symm_apply_apply x).symm
  change x.val =
    (finProdFinEquiv (finFunctionFinEquiv (unpack x).1, (unpack x).2)).val at h
  rwa [finProdFinEquiv_apply_val,finFunctionFinEquiv_apply] at h

theorem balance {r : Fin M} {x y : Clock s M c} (h : Apart r x y) :
    x.val + place s c r * (pattern r y).val =
      y.val + place s c r * (pattern r x).val := by
  let f (z : Clock s M c) (i : Fin M) := ((unpack z).1 i).val * s^i.val
  let S := Finset.univ.erase r
  have he : ∑ i ∈ S, f x i = ∑ i ∈ S, f y i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [f,h.2 i (Finset.mem_erase.mp hi).1]
  have split (z : Clock s M c) :
      z.val = (unpack z).2.val + c * (∑ i ∈ S, f z i) +
        place s c r * (pattern r z).val := by
    have hz := expand z
    change z.val = (unpack z).2.val + c * ∑ i, f z i at hz
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),mul_add,← add_assoc] at hz
    rw [hz]
    unfold place
    rw [mul_assoc c (s^_),mul_comm (s^_)]
    rfl
  rw [split x,split y,h.1,he,add_right_comm]

/-- A signed displacement is specified pairwise, avoiding subtraction
at the edge of a crop. No alignment of run boundaries is assumed. -/
theorem recover {r : Fin M} {x y u v : Clock s M c} (h : Apart r x y)
    (shift : u.val + y.val = v.val + x.val)
    (seen : pattern r u = pattern r v) : x = y := by
  have hs := Nat.zero_lt_of_lt (pattern r x).isLt
  have hc := Nat.zero_lt_of_lt (unpack x).2.isLt
  have hp : 0 < place s c r := Nat.mul_pos hc (Nat.pow_pos hs)
  have hx := balance h
  have he : u.val + place s c r * (pattern r y).val =
      v.val + place s c r * (pattern r x).val := by omega
  have hd := congrArg (fun a => a / place s c r) he
  simp only [Nat.add_mul_div_left _ _ hp] at hd
  have hr : u.val / place s c r ≡ v.val / place s c r [MOD s] := by
    have hm := congrArg Fin.val seen
    rw [formula,formula] at hm
    exact hm
  have hh : (pattern r y).val ≡ (pattern r x).val [MOD s] :=
    hr.add_left_cancel (congrArg (· % s) hd)
  rw [hh.eq_of_lt_of_lt (pattern r y).isLt (pattern r x).isLt] at hx
  exact Fin.ext (Nat.add_right_cancel hx)

def changeDigit (r : Fin M) (x : Clock s M c) (i : Fin s) : Clock s M c :=
  unpack.symm (Function.update (unpack x).1 r i,(unpack x).2)

theorem changed (r : Fin M) (x : Clock s M c) (i : Fin s) :
    pattern r (changeDigit r x i) = i := by
  rw [pattern,changeDigit,apply_symm_apply]
  exact Function.update_self ..

theorem apart_of_change {r : Fin M} {x y : Clock s M c} {i j : Fin s}
    (he : changeDigit r x i = changeDigit r y j) : Apart r x y := by
  unfold changeDigit at he
  obtain ⟨ha,hb⟩ := Prod.mk.inj (unpack.symm.injective he)
  refine ⟨hb,fun w hw => ?_⟩
  simpa only [Function.update_of_ne hw] using congrFun ha w

theorem hidden_bound (r : Fin M) (E : Finset (Clock s M c))
    (target : E → Clock s M c)
    (shift : ∀ x y : E, Apart r x.val y.val →
      (target x).val + y.val.val = (target y).val + x.val.val)
    (success : ∀ x y : E, Apart r x.val y.val →
      pattern r (target x) = pattern r (target y)) :
    E.card * s ≤ (s^M*c) := by
  let f : E × Fin s → Clock s M c := fun p => changeDigit r p.1.val p.2
  have hf : Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    change changeDigit r x.val i = changeDigit r y.val j at he
    have h := apart_of_change he
    refine Prod.ext (Subtype.ext (recover h (shift x y h) (success x y h))) ?_
    exact (changed r x.val i).symm.trans ((congrArg (pattern r) he).trans (changed r y.val j))
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Clock] using
    Fintype.card_le_of_injective f hf

end ToralAbC.Nested.Descent.Mixed
