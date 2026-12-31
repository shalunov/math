import CohenInternal.Prefix
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

theorem bank_eq (A : Real M) (l : i ≤ n) (r : i ≤ m)
    (e : ∀ j, j < i → atTime M T j = atTime M U₀ j) :
    bank A T n i = bank A U₀ m i := by
  suffices ∀ k, k ≤ i → bank A T n k = bank A U₀ m k from this i (refl i)
  intro k
  apply D.ind (r:=fun j => j ≤ i → bank A T n j = bank A U₀ m j) _ _ _ k
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const i)).imp
      (Listing.Path.eqD (bankD A T n j) (bankD A U₀ m j))
  · intro _
    rw [bank_zero,bank_zero]
  intro j ih h
  have v := Sle.mp h
  rw [bank_next A T (tll v l),bank_next A U₀ (tll v r),ih (.inr v),e j v]

theorem bank_trim (A : Real M) (T : M.obj) (h : i ≤ n) :
    bank A T n i = bank A T i i := bank_eq A h (refl i) (fun _ _ => rfl)

theorem bank_push (A : Real M) (T : M.obj) (R : Real M) (l : j ≤ i) (h : i ≤ n) :
    bank A (push T i R) n j = bank A T n j := by
  have t : j ≤ n := l.elim (by intro e; rw [e];exact h) fun b => .inr (tll b h)
  apply bank_eq A t t
  intro k a
  rw [push_spec,ite_eq_right (ne_of_lt (tll a l))]

theorem good_push (R : Real M) (v : Good A W n i T) (u : i ≤ n) (l : j < i) :
    Clause A W n (push T i R) j := by
  obtain ⟨a,b⟩ := v _ l
  unfold Clause
  rw [bank_push _ _ _ (.inr l) u,push_spec,ite_eq_right (ne_of_lt l)]
  refine ⟨fun e => ⟨(a e).1,?_⟩,b⟩
  intro k p
  have t := IU823FO.trans (p.symm ▸ next k : k < j) l
  rw [bank_push _ _ _ (.inr t) u,push_spec,ite_eq_right (ne_of_lt t)]
  exact (a e).2 k p

end CohenWords.Internal
