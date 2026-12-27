import CHProbe

/-! Simultaneous independence of any injected family of Feldman digits.
The orientation can vary with the chosen digit. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

theorem many {X : Type} [Fintype X] [DecidableEq X] [DecidableEq J]
    (k : I → J) (hk : Injective k) :
    Flat (fun z : J → X => fun i => z (k i)) := by
  classical
  apply flat_of_perms
  intro x y
  let f (j : J) := if h : ∃ i, k i = j then
    Equiv.swap (x (Classical.choose h)) (y (Classical.choose h)) else Equiv.refl _
  have hf (i : I) : f (k i) = Equiv.swap (x i) (y i) := by
    have he : ∃ i', k i' = k i := ⟨i,rfl⟩
    rw [show f (k i) = _ from dite_eq_left he,hk (Classical.choose_spec he)]
  refine ⟨piCongrRight f,fun z => ?_⟩
  change (fun i => f (k i) (z (k i))) = y ↔ _
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro i
  rw [hf,← Equiv.eq_symm_apply]
  simp

variable {s N : ℕ}

theorem scales (k : I → Fin N) (hk : Injective k) (b : I → ZMod 2) :
    Flat (fun z : Fin (span s N 1) => fun i => pattern (k i) (toggle (b i) z)) := by
  have hin : Injective (fun i => Feldman.exponent (k i)) := by
    intro i j he
    apply hk
    apply Fin.ext
    have hh := congrArg Fin.val he
    change 2*((k i).val+1) = 2*((k j).val+1) at hh
    omega
  have hf := (((many (X:=Fin s) _ hin).drop (Fin 1)).reindex unpack).rename
    (piCongrRight (fun i => toggle (n:=s) (b i)))
  have he (z : Fin (span s N 1)) (i : I) :
      pattern (k i) (toggle (b i) z) = toggle (b i) (pattern (k i) z) :=
    order_pattern _ _ _
  simp only [he]
  exact hf

theorem both_scales (f g : I → Fin N) (hf : Injective f) (hg : Injective g)
    (hd : ∀ i j, f i ≠ g j) (b c : I → ZMod 2) :
    Flat (fun z : Fin (span s N 1) =>
      ((fun i => pattern (f i) (toggle (b i) z)),fun i => pattern (g i) (toggle (c i) z))) := by
  have hk : Injective (Sum.elim f g) := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (hf he)
    · exact False.elim (hd i j he)
    · exact False.elim (hd j i he.symm)
    · exact congrArg Sum.inr (hg he)
  exact (scales (s:=s) _ hk (Sum.elim b c)).rename (sumArrowEquivProdArrow _ _ _)

end ToralAbC.Nested.Channel
