import IUPrinted15122ActualFiniteCongruenceQuotientRoster
import IUPrinted15122ActualStoneSwitchDeltaAndNoDoubleVisibility
import IUPrinted15122ActualStoneClopenRepresentationAndSeparation
import Mathlib.Order.Hom.BoundedLattice

open Set TopologicalSpace

namespace InvariantsUniversality.ResidualDetector.BooleanPower
open StonePoint Congruence

universe u v
noncomputable section

variable {σ : Signature.{v}} {A B C : Type u}
variable [AlgebraOf σ A] [BooleanAlgebra B] [BooleanAlgebra C]
variable [Finite A] [IsModularLattice (Congruence σ (A × (A × A)))]

def rosterVisible (R : ActualFiniteCongruenceRoster σ A)
    (j : Hom σ (BooleanPower B A) (BooleanPower C A)) (i : R.Index) (b : B) :
    Set (StonePoint C) :=
  visible j (R.projection i) b R.z R.w

theorem rosterVisible_clopen (R : ActualFiniteCongruenceRoster σ A)
    (j : Hom σ (BooleanPower B A) (BooleanPower C A)) (i : R.Index) (b : B) :
    IsClopen (rosterVisible R j i b) :=
  visible_isClopen j (R.projection i) b R.z R.w

theorem rosterVisible_bot (R : ActualFiniteCongruenceRoster σ A)
    (j : Hom σ (BooleanPower B A) (BooleanPower C A)) (i : R.Index) : rosterVisible R j i ⊥ = ∅ := by
  have h : switchedPower (σ := σ) (⊥ : B) R.z R.w = baselinePower (σ := σ) R.w := by
    apply LocallyConstant.ext
    intro p
    change ((twoCell (σ := σ) (⊥ : B)).toFun (R.z,R.w)) p = R.w
    rw [twoCell_apply,(mask_false (⊥ : B) p).mpr p.bot_notMem] <;> rfl
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  exact hp (congrArg (fun a : BooleanPower B A => (R.projection i).toFun (j.toFun a p)) h)

theorem rosterVisible_no_both (R : ActualFiniteCongruenceRoster σ A)
    (j : Hom σ (BooleanPower B A) (BooleanPower C A)) (i : R.Index)
    {b c : B} (hd : b ⊓ c = ⊥) (p : StonePoint C) :
    ¬ (p ∈ rosterVisible R j i b ∧ p ∈ rosterVisible R j i c) :=
  actual_no_double_visibility j i.val hd R.hChosenRelation
    (fun d hd => i.property.trans (R.hMin d hd)) p

theorem rosterVisible_join (R : ActualFiniteCongruenceRoster σ A)
    (j : Hom σ (BooleanPower B A) (BooleanPower C A)) (i : R.Index)
    {b c : B} (hd : b ⊓ c = ⊥) (p : StonePoint C) :
    p ∈ rosterVisible R j i (b ⊔ c) ↔ p ∈ rosterVisible R j i b ∨ p ∈ rosterVisible R j i c :=
  visible_disjoint_join_from_modular_kernel j (R.projection i) hd R.z R.w p
    (rosterVisible_no_both R j i hd p)

theorem rosterVisible_subset_top (R : ActualFiniteCongruenceRoster σ A)
    (j : Hom σ (BooleanPower B A) (BooleanPower C A)) (i : R.Index) (b : B) :
    rosterVisible R j i b ⊆ rosterVisible R j i ⊤ := by
  intro p hp
  have h := (rosterVisible_join R j i (inf_compl_eq_bot (a := b)) p).mpr (Or.inl hp)
  simpa only [sup_compl_eq_top] using h

/-- At a point visible to 1 the original tests form an actual
ultrafilter. This packages the finite-disjoint-decomposition step
of the printed relative Boolean embedding. -/
private def relativePoint (R : ActualFiniteCongruenceRoster σ A)
    (j : Hom σ (BooleanPower B A) (BooleanPower C A)) (i : R.Index)
    (p : StonePoint C) (ht : p ∈ rosterVisible R j i ⊤) : StonePoint B := by
  let P : B → Prop := fun b => p ∈ rosterVisible R j i b
  have h0 : ¬ P ⊥ := by
    change p ∉ rosterVisible R j i ⊥
    rw [rosterVisible_bot]
    exact Set.notMem_empty p
  have hNeg (b : B) : P bᶜ ↔ ¬ P b := by
    have hcv : P (b ⊔ bᶜ) := by rwa [sup_compl_eq_top]
    have hor : P b ∨ P bᶜ := (rosterVisible_join R j i (inf_compl_eq_bot (a := b)) p).mp hcv
    exact ⟨fun hc hb => rosterVisible_no_both R j i (inf_compl_eq_bot (a := b)) p ⟨hb,hc⟩,
      fun hb => hor.resolve_left hb⟩
  have hMeet (b c : B) : P (b ⊓ c) ↔ P b ∧ P c := by
    have h₁ : (b ⊓ c) ⊓ (b ⊓ cᶜ) = ⊥ := by
      calc
        _ = (b ⊓ b) ⊓ (c ⊓ cᶜ) := by ac_rfl
        _ = _ := by simp
    have h₂ : (b ⊓ c) ⊓ (bᶜ ⊓ c) = ⊥ := by
      calc
        _ = (c ⊓ c) ⊓ (b ⊓ bᶜ) := by ac_rfl
        _ = _ := by simp
    have h₃ : (b ⊓ cᶜ) ⊓ (bᶜ ⊓ c) = ⊥ := by
      calc
        _ = (b ⊓ bᶜ) ⊓ (cᶜ ⊓ c) := by ac_rfl
        _ = _ := by simp
    have hb : P b ↔ P (b ⊓ c) ∨ P (b ⊓ cᶜ) := by
      have h := rosterVisible_join R j i h₁ p
      simpa only [sup_inf_inf_compl] using h
    have hc : P c ↔ P (b ⊓ c) ∨ P (bᶜ ⊓ c) := by
      have h := rosterVisible_join R j i h₂ p
      rw [show (b ⊓ c) ⊔ (bᶜ ⊓ c) = c by
        rw [inf_comm b c,inf_comm bᶜ c,sup_inf_inf_compl]] at h
      exact h
    constructor
    · intro ha
      exact ⟨hb.mpr (Or.inl ha),hc.mpr (Or.inl ha)⟩
    · rintro ⟨ha,hc'⟩
      by_contra hn
      exact rosterVisible_no_both R j i h₃ p
        ⟨(hb.mp ha).resolve_left hn,(hc.mp hc').resolve_left hn⟩
  have hJoin (b c : B) : P (b ⊔ c) ↔ P b ∨ P c := by
    classical
    calc
      P (b ⊔ c) ↔ ¬ P (b ⊔ c)ᶜ := ((not_congr (hNeg (b ⊔ c))).trans not_not).symm
      _ ↔ P b ∨ P c := by
        rw [compl_sup,hMeet,hNeg b,hNeg c]
        by_cases hb : P b <;> by_cases hc : P c <;> simp [hb,hc]
  exact ⟨P,ht,h0,hMeet,hJoin,hNeg⟩

/-- Add exactly the complementary factor from one fixed actual
ultrafilter of B, as in the printed unitalization. -/
def unitalPoint (R : ActualFiniteCongruenceRoster σ A)
    (j : Hom σ (BooleanPower B A) (BooleanPower C A)) (i : R.Index)
    (u : StonePoint B) (p : StonePoint C) : StonePoint B := by
  classical
  exact if h : p ∈ rosterVisible R j i ⊤ then relativePoint R j i p h else u

theorem unitalPoint_mem (R : ActualFiniteCongruenceRoster σ A)
    (j : Hom σ (BooleanPower B A) (BooleanPower C A)) (i : R.Index)
    (u : StonePoint B) (p : StonePoint C) (b : B) :
    (unitalPoint R j i u p).mem b ↔
      p ∈ rosterVisible R j i b ∨ (p ∉ rosterVisible R j i ⊤ ∧ u.mem b) := by
  classical
  by_cases hp : p ∈ rosterVisible R j i ⊤
  · simp [unitalPoint,hp,relativePoint]
  · have hn : p ∉ rosterVisible R j i b := fun h => hp (rosterVisible_subset_top R j i b h)
    simp [unitalPoint,hp,hn]

def unitalClopen (R : ActualFiniteCongruenceRoster σ A)
    (j : Hom σ (BooleanPower B A) (BooleanPower C A)) (i : R.Index)
    (u : StonePoint B) (b : B) : Clopens (StonePoint C) := by
  classical
  refine ⟨{p | (unitalPoint R j i u p).mem b},?_⟩
  have he : {p | (unitalPoint R j i u p).mem b} =
      rosterVisible R j i b ∪ (if u.mem b then (rosterVisible R j i ⊤)ᶜ else ∅) := by
    apply Set.ext
    intro p
    rw [show p ∈ {p | (unitalPoint R j i u p).mem b} ↔ (unitalPoint R j i u p).mem b from Iff.rfl,
      unitalPoint_mem]
    by_cases h : u.mem b <;> simp [h]
  rw [he]
  apply (rosterVisible_clopen R j i b).union
  by_cases h : u.mem b
  · rw [ite_eq_left h]
    exact (rosterVisible_clopen R j i ⊤).compl
  · rw [ite_eq_right h]
    exact isClopen_empty

def unitalClopenHom (R : ActualFiniteCongruenceRoster σ A)
    (j : Hom σ (BooleanPower B A) (BooleanPower C A)) (u : StonePoint B) :
    BoundedLatticeHom B (R.Index → Clopens (StonePoint C)) where
  toFun b i := unitalClopen R j i u b
  map_inf' b c := funext fun i => Clopens.ext (Set.ext (fun p => (unitalPoint R j i u p).inf_mem b c))
  map_sup' b c := funext fun i => Clopens.ext (Set.ext (fun p => (unitalPoint R j i u p).sup_mem b c))
  map_top' := funext fun i => Clopens.ext (Set.eq_univ_of_forall fun p => (unitalPoint R j i u p).top_mem)
  map_bot' := funext fun i => Clopens.ext (Set.eq_empty_iff_forall_notMem.mpr fun p =>
    (unitalPoint R j i u p).bot_notMem)

end
end InvariantsUniversality.ResidualDetector.BooleanPower

#print axioms InvariantsUniversality.ResidualDetector.BooleanPower.rosterVisible_no_both
#print axioms InvariantsUniversality.ResidualDetector.BooleanPower.unitalClopenHom
