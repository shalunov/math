import CohenInternal.WeakWord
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

open Listing.Path (timeD)
theorem two_cases (h : i < S 1) : i = 0 ∨ i = 1 :=
  ((ltS.mp h).symm).imp only_index id

theorem first_join (A : Real M) (T : M.obj) :
    bank A T (S 1) 1 = join A (atTime M T 0) := by
  rw [show (1:N M) = S 0 from rfl,bank_next A T (IU823FO.trans (next 0) (next _)),bank_zero]

theorem recover_edge (m : MartinLof (join A G) R)
    (r : Recover A (join A G) G R) :
    Edge (M:=M) (degree A) (degree (join (join A G) R)) (degree (join A G)) := by
  apply fair_step (join_l _ _) m
  right
  intro V S d s t e
  exact join_le (join_l _ _) (r V S d s t ((join_r _ _).trans e))

theorem read_pair (a : bit W 0 ≠ 1) (b : bit W 1 = 1) (g : OneGeneric A (atTime M T 0))
    (m : MartinLof (join A (atTime M T 0)) (atTime M T 1))
    (r : Recover A (join A (atTime M T 0)) (atTime M T 0) (atTime M T 1)) :
    ReadsWord A W (S 1) T := by
  obtain ⟨D₀,v,e⟩ := bank_set A T (S 1)
  have p : Walk (degree A) (degree (bank A T (S 1) (S 1))) (S 1) D₀ := by
    refine ⟨v,?_,e _ (refl _),fun i u => ?_⟩
    · rw [e _ (zle _),bank_zero]
    rw [e _ (Sle.mpr u),e _ (.inr u),bank_next A T u]
    rcases two_cases u with rfl|rfl
    · rw [bank_zero]
      exact ⟨fresh (TLe.refl A) (generic_strict g),category_step (category_empty g)
        (generic_strict g) (.inl rfl)⟩
    rw [first_join]
    exact ⟨fresh (join_l _ _) (ml_strict m),recover_edge m r⟩
  refine ⟨length_eq p,fun i => ?_,fun z => ?_⟩
  · rw [letters_iff,length_eq p]
    apply and_congr_right
    intro l
    rw [label,cuts_eq p,e _ (Sle.mpr l),bank_next A T l]
    rcases two_cases l with rfl|rfl
    · rw [bank_zero]
      exact iff_of_false (no_fair (category_empty g) (generic_strict g)) a
    rw [first_join]
    exact iff_of_true (fair_exists (join_l _ _) m) b
  rw [cuts_eq p,v]
  apply exists_congr
  intro i
  exact and_congr_right fun l => by rw [e _ l]

theorem weak_pair (a : bit W 0 ≠ 1) (b : bit W 1 = 1) (g : OneGeneric A G)
    (f : ∀ k, Thin (fun r => ¬Recover A (join A G) G r) k) (w : WeakThree (join A G) R) :
    ReadsWord A W (S 1) (push (push M.empty 0 G) 1 R) := by
  apply read_pair a b
  · simpa only [push_spec,ite_eq_right (Ne.symm nz),ite_true] using g
  · simpa only [push_spec,ite_eq_right (Ne.symm nz),ite_true] using w.random
  simpa only [push_spec,ite_eq_right (Ne.symm nz),ite_true] using generic_weak f w

end CohenWords.Internal
