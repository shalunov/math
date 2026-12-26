import IU1635Iteration
import MBV.Factors

/-! Read the power lower bound of the actual order as a single forced
injection. At stage i we avoid the exact list of previously chosen names. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Order EastonGround EastonBV EastonBV.Name MixedNames
open DeltaCount (Stage)
variable {P : Type u} [Preorder P] {ν θ : Cardinal.{u}}
local notation "B" => PosetRO P

theorem power_separated (h : IU1635.PowerEq P ν θ) : Separated P (Stage ν) θ := by
  classical
  let T := Stage θ
  let X := Stage ν → B
  have step (i : T) (u : ∀ j : T, j < i → X) :
      ∃ z : X, ∀ j hj, IU1635.sameBits P z (u j hj) = ⊥ := by
    obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType (#(Iio i)))
    obtain ⟨z,hz⟩ := h.2 _ (DeltaCount.stage_initial_small i)
      (fun k => u (e k).val (e k).property)
    refine ⟨z,fun j hj => ?_⟩
    have he := hz (e.symm ⟨j,hj⟩)
    rw [e.apply_symm_apply] at he
    exact he
  let E : T → X := wellFounded_lt.fix (fun i u => Classical.choose (step i u))
  have eqn (i : T) : E i = Classical.choose (step i (fun j _ => E j)) := WellFounded.fix_eq _ _ _
  have neq (i j : T) (hj : j < i) : IU1635.sameBits P (E i) (E j) = ⊥ := by
    rw [eqn i]
    exact Classical.choose_spec (step i (fun k _ => E k)) j hj
  have sep (i j : T) (hj : j < i) (p : P)
      (hh : ∀ q ≤ p, ∀ x, condition q ≤ E i x ↔ condition q ≤ E j x) : False := by
    have he : condition p ≤ IU1635.sameBits P (E i) (E j) := by
      apply le_iInf
      intro x
      exact (ShelahActual.equivBool_context _ _ _).mpr
        (MixedSupport.meet_of_forces (fun q hq => hh q hq x))
    rw [neq i j hj] at he
    exact roSet_bot p ((condition_le_iff _ _).1 he)
  refine ⟨E,fun i j hij p => ?_⟩
  by_contra! bad
  rcases lt_or_gt_of_ne hij with e|e
  · exact sep j i e p (fun q hq x => (bad q hq x).symm)
  · exact sep i j e p bad

#print axioms power_separated
end MixedBV
