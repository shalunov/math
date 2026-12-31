import CohenInternal.CategoryDraw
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

theorem good_fair_point (ad : AD M) (t : Good A W n i T)
    (u : Tail A n i T) (b : bit W i = 1) (l : i < n)
    (w : WeakThree (bank A T n i) R) :
    Good A W n (S i) (push T i R) := by
  intro j a
  rcases ltS.mp a with rfl|h
  · unfold Clause
    rw [bank_push _ _ _ (refl _) (.inr l),push_spec,ite_eq_left rfl]
    refine ⟨fun _ => ⟨w.random,?_⟩,fun z => (z b).elim⟩
    intro k e
    obtain rfl := e
    have v := IU823FO.trans (next _) l
    rw [bank_push _ _ _ (.inr (next _)) (.inr l),push_spec,ite_eq_right (ne_of_lt (next _))]
    rw [bank_next _ _ v] at w
    exact ((mixed_weak_iff ad (bank_above A T n k)).mp (u k rfl)) R w
  exact good_push _ t (.inr l) h

theorem good_fair (ad : AD M) (a : Alternates W n)
    (u : Full W i (Good A W n i)) (b : bit W i = 1) (l : i < n)
    (z : ∀ j, i = S j → MixFull A W j) : Full W (S i) (Good A W n (S i)) := by
  apply Full.extend _ (goodD A W n (Num.const _) (V.root M))
  apply (u.both (full_tail a b l z)).mono
  rintro T ⟨t,h⟩
  refine ⟨fun _ k => ?_,fun p => (p b).elim⟩
  exact (weak_conull ad (bank A T n i) k).sub fun _ e w =>
    e (good_fair_point ad t h b l w)

end CohenWords.Internal
