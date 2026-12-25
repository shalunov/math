import IUPrinted15122ActualRosterVisibleRelativeAndUnitalClopens

open Set TopologicalSpace

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

/-- An actual finitary equation of a fixed signature, at its finite
variable arity. -/
structure Equation (σ : Signature.{v}) where
  arity : ℕ
  left : Term σ (Fin arity)
  right : Term σ (Fin arity)

def ModelsEquations {σ : Signature.{v}} (T : Set (Equation σ)) (A : Type u) [AlgebraOf σ A] : Prop :=
  ∀ e ∈ T, ∀ a : Fin e.arity → A, e.left.eval a = e.right.eval a

/-- The printed variety hypothesis, not modularity of Con(A) alone. -/
def EquationsCongruenceModular {σ : Signature.{v}} (T : Set (Equation σ))
    (_carrierUniverse : Type u) : Prop :=
  ∀ (A : Type u) [AlgebraOf σ A], ModelsEquations T A → IsModularLattice (Congruence σ A)

theorem modelsEquations_prod {σ : Signature.{v}} {T : Set (Equation σ)} {A D : Type u}
    [AlgebraOf σ A] [AlgebraOf σ D] (hA : ModelsEquations T A) (hD : ModelsEquations T D) :
    ModelsEquations T (A × D) := by
  intro e he a
  exact (Term.eval_prod e.left a).trans
    ((Prod.ext (hA e he (fun i => (a i).1)) (hD e he (fun i => (a i).2))).trans
      (Term.eval_prod e.right a).symm)

namespace BooleanPower
open StonePoint Congruence

variable {σ : Signature.{v}} {A B C : Type u} [AlgebraOf σ A]
variable [BooleanAlgebra B] [BooleanAlgebra C] [Finite A]
variable [IsModularLattice (Congruence σ (A × A))]
variable [IsModularLattice (Congruence σ (A × (A × A)))]

/-- Actual visibility of every nonzero Boolean input at some one
of the fixed quotient indices, under the ordinary injective map. -/
theorem actual_nonzero_visible_at_roster_index
    (R : ActualFiniteCongruenceRoster σ A)
    (j : Hom σ (BooleanPower B A) (BooleanPower C A))
    (hj : Function.Injective j.toFun) {b : B} (hb : b ≠ ⊥) :
    ∃ (i : R.Index) (p : StonePoint C), p ∈ rosterVisible R j i b := by
  classical
  obtain ⟨p,hp⟩ := point_of_nonzero hb
  have hne : switchedPower (σ := σ) b R.z R.w ≠ baselinePower (σ := σ) R.w := by
    intro e
    have he := congrArg (fun f : BooleanPower B A => f p) e
    change ((twoCell (σ := σ) b).toFun (R.z,R.w)) p = R.w at he
    rw [twoCell_apply,(mask_true b p).mpr hp] at he
    exact R.hChosenDistinct (show R.z = R.w from he)
  have hp' : ∃ q : StonePoint C,
      j.toFun (switchedPower (σ := σ) b R.z R.w) q ≠ j.toFun (baselinePower (σ := σ) R.w) q := by
    by_contra hn
    apply hne
    apply hj
    apply LocallyConstant.ext
    intro q
    exact Classical.byContradiction (fun hq => hn ⟨q,hq⟩)
  obtain ⟨q,hq⟩ := hp'
  have hδ := actual_switch_observations_delta_related j b R.hChosenRelation q
  obtain ⟨i,hi⟩ := R.hSeparates _ _ hδ hq
  exact ⟨i,q,hi⟩

theorem unitalClopenHom_injective
    (R : ActualFiniteCongruenceRoster σ A)
    (j : Hom σ (BooleanPower B A) (BooleanPower C A))
    (hj : Function.Injective j.toFun) (u : StonePoint B) :
    Function.Injective (unitalClopenHom R j u) := by
  classical
  have hOrder (b c : B) (he : unitalClopenHom R j u b = unitalClopenHom R j u c) : b ≤ c := by
    have hd : b ⊓ cᶜ = ⊥ := by
      by_contra hne
      obtain ⟨i,p,hp⟩ := actual_nonzero_visible_at_roster_index R j hj hne
      let q := unitalPoint R j i u p
      have hm : q.mem (b ⊓ cᶜ) := (unitalPoint_mem R j i u p (b ⊓ cᶜ)).mpr (Or.inl hp)
      have hPair := (q.inf_mem b cᶜ).mp hm
      have hMem : q.mem b = q.mem c := congrArg
        (fun F : R.Index → Clopens (StonePoint C) => p ∈ F i) he
      exact ((q.compl_mem c).mp hPair.2) (hMem.mp hPair.1)
    apply inf_eq_left.mp
    simpa only [hd,sup_bot_eq] using (sup_inf_inf_compl (x := b) (y := c))
  intro b c h
  exact le_antisymm (hOrder b c h) (hOrder c b h.symm)

def rosterNumbering (R : ActualFiniteCongruenceRoster σ A) : R.Index ≃ Fin (Nat.card R.Index) :=
  Nat.equivFinOfCardPos (Nat.ne_of_gt R.index_card_pos)

def finiteTargetHom (R : ActualFiniteCongruenceRoster σ A)
    (j : Hom σ (BooleanPower B A) (BooleanPower C A)) (u : StonePoint B) :
    BoundedLatticeHom B (Fin (Nat.card R.Index) → C) where
  toFun b r := (canonicalClopenOrderIso (B := C)).symm (unitalClopenHom R j u b ((rosterNumbering R).symm r))
  map_inf' b c := by
    funext r
    change (canonicalClopenOrderIso (B := C)).symm
        (unitalClopenHom R j u (b ⊓ c) ((rosterNumbering R).symm r)) =
      (canonicalClopenOrderIso (B := C)).symm (unitalClopenHom R j u b ((rosterNumbering R).symm r)) ⊓
      (canonicalClopenOrderIso (B := C)).symm (unitalClopenHom R j u c ((rosterNumbering R).symm r))
    rw [map_inf]
    exact map_inf (canonicalClopenOrderIso (B := C)).symm _ _
  map_sup' b c := by
    funext r
    change (canonicalClopenOrderIso (B := C)).symm
        (unitalClopenHom R j u (b ⊔ c) ((rosterNumbering R).symm r)) =
      (canonicalClopenOrderIso (B := C)).symm (unitalClopenHom R j u b ((rosterNumbering R).symm r)) ⊔
      (canonicalClopenOrderIso (B := C)).symm (unitalClopenHom R j u c ((rosterNumbering R).symm r))
    rw [map_sup]
    exact map_sup (canonicalClopenOrderIso (B := C)).symm _ _
  map_top' := by
    funext r
    change (canonicalClopenOrderIso (B := C)).symm
      (unitalClopenHom R j u ⊤ ((rosterNumbering R).symm r)) = ⊤
    rw [map_top]
    exact map_top (canonicalClopenOrderIso (B := C)).symm
  map_bot' := by
    funext r
    change (canonicalClopenOrderIso (B := C)).symm
      (unitalClopenHom R j u ⊥ ((rosterNumbering R).symm r)) = ⊥
    rw [map_bot]
    exact map_bot (canonicalClopenOrderIso (B := C)).symm

theorem finiteTargetHom_injective
    (R : ActualFiniteCongruenceRoster σ A)
    (j : Hom σ (BooleanPower B A) (BooleanPower C A))
    (hj : Function.Injective j.toFun) (u : StonePoint B) :
    Function.Injective (finiteTargetHom R j u) := by
  intro b c he
  apply unitalClopenHom_injective R j hj u
  funext i
  have h := congrFun he (rosterNumbering R i)
  change (canonicalClopenOrderIso (B := C)).symm
      (unitalClopenHom R j u b ((rosterNumbering R).symm (rosterNumbering R i))) =
    (canonicalClopenOrderIso (B := C)).symm
      (unitalClopenHom R j u c ((rosterNumbering R).symm (rosterNumbering R i))) at h
  rw [Equiv.symm_apply_apply] at h
  exact (canonicalClopenOrderIso (B := C)).symm.injective h

end BooleanPower

open Congruence

/-- Printed §15.12.2, the universal detector. The one positive finite
r is taken from actual congruence quotients of A before choosing B,
C, or the ordinary embedding. The conclusion is a unital Boolean
embedding into the actual finite power C^r. -/
theorem printed_universal_detector_15_12_2
    {σ : Signature.{v}} [Finite σ.Op] {A : Type u} [Finite A] [AlgebraOf σ A]
    (T : Set (Equation σ)) (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    (hδ : ∃ a b : A, (totalCommutator (σ := σ) (A := A)).Rel a b ∧ a ≠ b) :
    ∃ r : ℕ, 0 < r ∧ ∀ (B C : Type u) [BooleanAlgebra B] [BooleanAlgebra C]
      [Nontrivial B] [Nontrivial C],
      ∀ j : Hom σ (BooleanPower B A) (BooleanPower C A), Function.Injective j.toFun →
        ∃ f : BoundedLatticeHom B (Fin r → C), Function.Injective f := by
  let R := actual_finite_congruence_roster hδ
  have hAA : ModelsEquations T (A × A) := modelsEquations_prod hA hA
  let _ : IsModularLattice (Congruence σ (A × A)) := hT (A × A) hAA
  let _ : IsModularLattice (Congruence σ (A × (A × A))) := hT (A × (A × A)) (modelsEquations_prod hA hAA)
  refine ⟨Nat.card R.Index,R.index_card_pos,?_⟩
  intro B C _ _ _ _ j hj
  obtain ⟨p,_⟩ := StonePoint.point_of_nonzero (show (⊤ : B) ≠ ⊥ from top_ne_bot)
  exact ⟨BooleanPower.finiteTargetHom R j p,BooleanPower.finiteTargetHom_injective R j hj p⟩

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.BooleanPower.actual_nonzero_visible_at_roster_index
#print axioms InvariantsUniversality.ResidualDetector.BooleanPower.finiteTargetHom_injective
#print axioms InvariantsUniversality.ResidualDetector.printed_universal_detector_15_12_2
