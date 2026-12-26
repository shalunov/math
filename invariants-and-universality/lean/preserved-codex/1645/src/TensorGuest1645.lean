import TGBits1645
import TGInput1645

/-! Tensor tests for §16.4.5. Every Boolean table, with arbitrary
dependencies among entries, is the vanishing test of an integral tensor.
The basis labels are distinct even across different input sorts. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632
open scoped Classical
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {a : Cardinal.{u}}

namespace TG
variable {X : Type u} [AddCommGroup X] (e : X ≃ Color a) (w : X)
variable (F : MultilinearMap ℤ (fun _ : I => X) (AsBoolRing B))

/-- Extend the ground tuple assignment by the interpolation from §16.3.1. -/
def operation : WeakHost B I a :=
  WeakAscent.receiver (e 0) (fun y => emit e w (F (fun i => e.symm (y i))))

theorem operation_at (u : I → X) :
    (operation e w F).run (fun i => point e (u i)) = emit e w (F u) := by
  have h := WeakAscent.receiver_ground (e 0)
    (fun y : I → Color a => emit e w (F (fun i => e.symm (y i)))) (fun i => e (u i))
  simp only [e.symm_apply_apply] at h
  exact h

theorem operation_local {q : B} {x : I → Val B a} {u : I → X}
    (h : ∀ i, At e q (x i) (u i)) : q ≤ ((operation e w F).run x).agree (emit e w (F u)) := by
  rw [← operation_at]
  exact (operation e w F).congr q x _ h

omit [AddCommGroup X] in
theorem at_update {q : B} {x : I → Val B a} {u : I → X} {y : Val B a} {t : X} (i : I)
    (h : ∀ j, At e q (x j) (u j)) (hy : At e q y t) (j : I) :
    At e q (Function.update x i y j) (Function.update u i t j) := by
  by_cases hj : j = i
  · subst j
    simpa only [Function.update_self] using hy
  · simpa only [Function.update_of_ne hj] using h j

theorem operation_add [Finite I] (hw : w + w = 0) (q : B)
    (x : I → Val B a) (i : I) (y : Val B a) :
    q ≤ ((operation e w F).run (Function.update x i ((group e).mul (x i) y))).agree
      ((group e).mul ((operation e w F).run x)
        ((operation e w F).run (Function.update x i y))) := by
  refine casesTuple e q x fun r _ u hx => casesName e r y fun s hs v hy => ?_
  have hu (j : I) := (hx j).mono hs
  have hsum := operation_local e w F (at_update e i hu ((hu i).add hy))
  rw [F.map_update_add, Function.update_eq_self] at hsum
  have hleft := operation_local e w F hu
  have hright := operation_local e w F (at_update e i hu hy)
  have hm := (laws e s).mul_congr s le_rfl _ _ _ _ le_top le_top hleft hright
  exact Test.trans hsum (Test.trans (emit_add e w hw _ _ s) (hm.trans_eq (Index.agree_symm _ _)))

def tensor : TensorName B I a where
  input _ := group e
  output := group e
  op := (operation e w F).run

theorem tensor_laws [Finite I] (hw : w + w = 0) (p : B) : (tensor e w F).Laws p where
  inputs _ := abelian e p
  out := abelian e p
  mem _ _ _ _ := le_top
  congr q _ x y _ _ he := (operation e w F).congr q x y he
  additive q _ x _ i y _ := operation_add e w F hw q x i y

end TG

open TG in
theorem tensorGuestDistinct [Finite I] [Nonempty I] (ha : ℵ₀ ≤ a)
    (A : (I → Color a) → B) :
    ∃ T : TensorName B I a, (∀ p, T.Laws p) ∧ ∃ f : Lab B I a a,
      (∀ i z, (T.input i).has ⊤ (f i z)) ∧
      (∀ i j z t, (i,z) ≠ (j,t) → (f i z).agree (f j t) = ⊥) ∧
      ∀ x, (T.op (fun i => f i (x i))).agree T.output.unit = A x := by
  obtain ⟨e⟩ := Cardinal.eq.mp (vectorSize (I := I) ha)
  let key : I × Color a := (Classical.arbitrary I, zeroColor ha)
  let w := basis key
  have hw : w ≠ 0 := (basis_spec _).2 key
  let d : (I → I × Color a) → AsBoolRing B := fun x => toBoolRing (A (fun i => (x i).2))ᶜ
  obtain ⟨F,hF⟩ := TG.extend d
  refine ⟨tensor e w F, tensor_laws e w F (twice key),
    fun i z => point e (basis (i,z)), fun _ _ => le_top, ?_, ?_⟩
  · intro i j z t ne
    exact separated ((basis_spec _).1.ne ne)
  · intro x
    let j := fun i => (i,x i)
    change ((operation e w F).run (fun i => point e (basis (j i)))).agree (point e 0) = _
    rw [operation_at, hF j, emit_zero e w hw]
    exact compl_compl (A x)

theorem tensorGuest [Finite I] [Nonempty I] (ha : ℵ₀ ≤ a) : TensorTests B I a := by
  intro q hq A
  obtain ⟨T,hT,f,hf,_,h⟩ := tensorGuestDistinct ha A
  exact ⟨q,le_rfl,hq,T,hT q,f,fun i z => le_top.trans (hf i z),
    fun x => congrArg (q ⊓ ·) (h x)⟩

end IU1645
end

#print axioms IU1645.TG.operation_add
#print axioms IU1645.TG.tensor_laws
#print axioms IU1645.tensorGuestDistinct
#print axioms IU1645.tensorGuest
