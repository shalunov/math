import LawIndex922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open TypicalConstantSelection (LightfaceDelta11 FieldInvariant)

def positiveAt (e l : ℕ) :=
  ∃ μ, LawIndex l μ ∧ ∀ w, 0 < μ (Prod.mk w ⁻¹' field e)

theorem positive_indexed : Indexed {i | Valid (left i) ∧ positiveAt (left i) (right i)} := by
  obtain ⟨R,t,h,e⟩ := measure_code
  have g : Indexed R := ⟨t,h⟩
  have f : {i | Valid (left i) ∧ positiveAt (left i) (right i)} =
      (left ⁻¹' {n | Valid n}) ∩ (right ⁻¹' {l | ∃ μ, LawIndex l μ}) ∩ R := by
    ext i
    constructor
    · rintro ⟨v,μ,hl,hp⟩
      have a := (e μ _ _ v hl).mpr hp
      exact ⟨⟨v,μ,hl⟩,by simpa [left,right] using a⟩
    rintro ⟨⟨v,μ,hl⟩,hi⟩
    exact ⟨v,μ,hl,(e μ _ _ v hl).mp (by simpa [left,right] using hi)⟩
  rw [f]
  exact ((indexed_valid.pull pl).meet (indexed_law.pull pr)).meet g

def requirement : Set ℕ := {i | left i ∈ invariantIndex ∧
    ((right i = 0 ∧ ∀ w, ¬IsMeagre (Prod.mk w ⁻¹' field (left i))) ∨
     (right i = 1 ∧ ∀ w, compactGood (field (left i)) w) ∨
     (2 ≤ right i ∧ positiveAt (left i) (right i - 2)))}

theorem requirement_code : ∃ t, coIndex requirement t := by
  have hi : Indexed invariantIndex := invariant_code
  have hc : Indexed {e | Valid e ∧ ∀ w, ¬IsMeagre (Prod.mk w ⁻¹' field e)} := category_code
  have hk : Indexed {e | Valid e ∧ ∀ w, compactGood (field e) w} := compact_code
  have n (d : ℕ) : Indexed {i | right i = d} :=
    indexed_of_computable (Primrec.eq.comp pr (Primrec.const d)).computablePred
  have m : Indexed {i | 2 ≤ right i} :=
    indexed_of_computable (Primrec.nat_le.comp (Primrec.const 2) pr).computablePred
  have p := positive_indexed.pull (Primrec₂.natPair.comp pl
    (Primrec.nat_sub.comp pr (Primrec.const 2)))
  have f := (hi.pull pl).meet (((n 0).meet (hc.pull pl)).join
    (((n 1).meet (hk.pull pl)).join (m.meet p)))
  obtain ⟨t,c,e⟩ := f
  refine ⟨t,c,fun i => Iff.trans ?_ (e i)⟩
  simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_union,Set.mem_ofPred_eq,
    requirement,invariantIndex,left,right,unpair_pair]
  tauto

theorem indexed_field {i : ℕ} (h : i ∈ requirement) :
    LightfaceDelta11 (field (left i)) ∧
    FieldInvariant TypicalConstantSelection.F (field (left i)) ∧ large (field (left i)) := by
  refine ⟨field_light_of_valid h.1.1,h.1.2,?_⟩
  rcases h.2 with ⟨_,g⟩ | ⟨_,g⟩ | ⟨_,μ,hl,g⟩
  · exact .inr (.inl g)
  · exact .inr (.inr g)
  exact .inl ⟨μ,(eff_iff_index _).mpr ⟨_,hl⟩,g⟩

theorem coverage (P : Set (W × X)) :
    LightfaceDelta11 P ∧ FieldInvariant TypicalConstantSelection.F P ∧ large P ↔
      ∃ i ∈ requirement, field (left i) = P := by
  constructor
  · rintro ⟨he,hi,hg⟩
    obtain ⟨e,h,rfl⟩ := (invariant_coverage P).mp ⟨he,hi⟩
    rcases hg with ⟨μ,hm,g⟩ | g | g
    · obtain ⟨l,hl⟩ := (eff_iff_index μ).mp hm
      refine ⟨pair e (l+2),?_⟩
      simp only [requirement,Set.mem_ofPred_eq,left,right,unpair_pair,Nat.add_sub_cancel]
      exact ⟨⟨h,.inr (.inr ⟨by omega,μ,hl,g⟩)⟩,trivial⟩
    · refine ⟨pair e 0,?_⟩
      simp only [requirement,Set.mem_ofPred_eq,left,right,unpair_pair]
      exact ⟨⟨h,.inl ⟨trivial,g⟩⟩,trivial⟩
    refine ⟨pair e 1,?_⟩
    simp only [requirement,Set.mem_ofPred_eq,left,right,unpair_pair]
    exact ⟨⟨h,.inr (.inl ⟨trivial,g⟩)⟩,trivial⟩
  rintro ⟨i,h,rfl⟩
  exact indexed_field h

theorem requested_stage {L : ℕ → Q} (hc : Chain L) (hl : ∀ i, Condition (L i))
    (hh : JPCube.Hyperarithmetic (bank L)) {i : ℕ} (hi : i ∈ requirement) :
    ∃ r y, (∀ j, Below r (L j)) ∧ answer (field (left i)) r y ∧
      onCube (left i) r y ∧
      ∀ z, ∃ m, cubeCheck.check (pref (tape (left i) (zip (tags r) y) z) m) = false := by
  obtain ⟨he,hf,hg⟩ := indexed_field hi
  obtain ⟨r,y,hr,a⟩ := stage_after_history hc hl hh he hf hg
  have u : onCube (left i) r y := fun x hx => a.2.2.2.2.2 x
    (saturation.mpr ⟨x,hx,F.refl x⟩)
  exact ⟨r,y,hr,a,u,(cube_reject hi.1.1 r y).mp u⟩

end IU922
