import Stalk1645

/-! A finite-arity tensor on the quotients of globally typed sections.
Equality of each input in the quotient implies simultaneous agreement
on a condition in the ultrafilter, so the operation descends. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.TensorStalk
open Cardinal IU1631 IU1632
open scoped Classical
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {a : Cardinal.{u}}
variable {T : TensorName B I a} (h : T.Laws ⊤) (U : Ultra B)

abbrev Input (i : I) := Stalk (h.inputs i).1 U
abbrev Output := Stalk h.out.1 U
abbrev Tuple := (i : I) → Input h U i

def representative (z : Tuple h U) : I → Val B a :=
  fun i => (Stalk.exists_rep (h.inputs i).1 U (z i)).choose

theorem typed (z : Tuple h U) : T.typed ⊤ (representative h U z) :=
  fun i => (Stalk.exists_rep (h.inputs i).1 U (z i)).choose_spec.1

def represents (x : I → Val B a) (z : Tuple h U) : Prop :=
  ∀ i, Stalk.map (h.inputs i).1 U (x i) = z i

theorem represents_of (z : Tuple h U) : represents h U (representative h U z) z :=
  fun i => (Stalk.exists_rep (h.inputs i).1 U (z i)).choose_spec.2

def op (z : Tuple h U) : Output h U :=
  Stalk.map h.out.1 U (T.op (representative h U z))

variable [Finite I]

theorem op_at {x : I → Val B a} {z : Tuple h U} (hx : T.typed ⊤ x) (hz : represents h U x z) :
    op h U z = Stalk.map h.out.1 U (T.op x) := by
  apply (Stalk.map_eq h.out.1 U (h.mem ⊤ le_rfl _ (typed h U z)) (h.mem ⊤ le_rfl _ hx)).mp
  let p := ⨅ i, (representative h U z i).agree (x i)
  have hp : U.holds p := by
    let _ := Fintype.ofFinite I
    let e := (Fintype.equivFin I).symm
    unfold p
    rw [← e.surjective.iInf_comp]
    apply U.finite
    intro j
    exact (Stalk.map_eq (h.inputs (e j)).1 U (typed h U z (e j)) (hx (e j))).mpr
      ((represents_of h U z (e j)).trans (hz (e j)).symm)
  exact U.up (h.congr p le_top _ _ (fun i => le_top.trans (typed h U z i))
    (fun i => le_top.trans (hx i)) (fun i => iInf_le _ i)) hp

omit [Finite I] in
theorem update {x : I → Val B a} {z : Tuple h U} (hx : T.typed ⊤ x) (hz : represents h U x z)
    {i : I} {y : Val B a} {w : Input h U i}
    (hy : (T.input i).has ⊤ y) (hw : Stalk.map (h.inputs i).1 U y = w) :
    T.typed ⊤ (Function.update x i y) ∧
      represents h U (Function.update x i y) (Function.update z i w) := by
  constructor
  · intro j
    by_cases e : j = i
    · subst j
      simpa only [Function.update_self] using hy
    · simpa only [Function.update_of_ne e] using hx j
  · intro j
    by_cases e : j = i
    · subst j
      simpa only [Function.update_self] using hw
    · simpa only [Function.update_of_ne e] using hz j

theorem add (z : Tuple h U) (i : I) (w : Input h U i) :
    op h U (Function.update z i (z i * w)) = op h U z * op h U (Function.update z i w) := by
  obtain ⟨y,hy,hw⟩ := Stalk.exists_rep (h.inputs i).1 U w
  have hx := typed h U z
  have hz := represents_of h U z
  obtain ⟨hr,hs⟩ := update h U hx hz hy hw
  have hm := (h.inputs i).1.mul_mem ⊤ le_rfl _ _ (hx i) hy
  have hk := Stalk.map_mul (h.inputs i).1 U (hx i) hy
  rw [hz i,hw] at hk
  obtain ⟨ht,hv⟩ := update h U hx hz hm hk
  have ho := h.mem ⊤ le_rfl _ hx
  have hr' := h.mem ⊤ le_rfl _ hr
  rw [op_at h U ht hv,op_at h U hx hz,op_at h U hr hs, ← Stalk.map_mul h.out.1 U ho hr']
  exact (Stalk.map_eq h.out.1 U (h.mem ⊤ le_rfl _ ht)
    (h.out.1.mul_mem ⊤ le_rfl _ _ ho hr')).mp (U.up (h.additive ⊤ le_rfl _ hx i y hy) U.top)

theorem op_one [Nonempty I] : op h U (fun _ => 1) = 1 := by
  have e := add h U (fun _ => 1) (Classical.arbitrary I) 1
  simp only [one_mul, Function.update_eq_self] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

end IU1645.TensorStalk
end

#print axioms IU1645.TensorStalk.op_at
#print axioms IU1645.TensorStalk.add
#print axioms IU1645.TensorStalk.op_one
