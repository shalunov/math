import IUGregoryActualFiniteInjectiveCollapse
import IUGregoryActualEnumerationBooleanCore

namespace InvariantsUniversality.GregoryCollapse

open Set Function EastonGround
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open scoped Classical
universe collapseU

namespace CollapseCondition
variable {D : Type collapseU}

/-- The book's original finite allSnoc compiler quantifies exactly
over stronger literal injective end-extension conditions. -/
theorem allSnoc_conditions_iff (p : CollapseCondition D) (F : CollapseCondition D→Prop) :
    (∀ k,allSnoc k (fun (w : Fin (p.width+k)→D) =>
      ∀ h : Injective w,F ⟨p.width+k,w,h⟩) p.read) ↔ ∀ q≤p,F q := by
  constructor
  · rintro h ⟨m,w,hw⟩ he
    obtain ⟨hl,ho⟩ := he
    change p.width≤m at hl
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
    exact (allSnoc_iff_extension k _ _).mp (h k) w (funext ho) hw
  · intro h k
    apply (allSnoc_iff_extension k _ _).mpr
    intro w eq hw
    exact h ⟨p.width+k,w,hw⟩
      ⟨Nat.le_add_right _ _,fun i=>congrFun eq i⟩

theorem atom_forces_iff_stronger (g : D→Cantor) (p : CollapseCondition D)
    (i b : ℕ) (v : Bool) :
    (EnumerationTest.atom i b v).forces g p.read ↔
      ∀ q≤p,∀ hi : i<q.width,g (q.read ⟨i,hi⟩) b=v := by
  refine Iff.trans ?_ (allSnoc_conditions_iff p (fun q=>∀ hi : i<q.width,g (q.read ⟨i,hi⟩) b=v))
  apply forall_congr'
  intro k
  by_cases hi : i<p.width+k
  · rw [dite_eq_left hi]
    exact allSnoc_congr k _ _ (fun w=>⟨fun h hw _=>h hw,fun h hw=>h hw hi⟩) _
  · rw [dite_eq_right hi]
    exact (iff_true_intro
      ((allSnoc_iff_extension k _ _).mpr fun _ _ _ h=>False.elim (hi h))).symm

theorem neg_forces_iff_stronger (g : D→Cantor) (p : CollapseCondition D)
    (c : EnumerationTest) :
    (EnumerationTest.neg c).forces g p.read ↔ ∀ q≤p,¬c.forces g q.read :=
  allSnoc_conditions_iff p (fun q=>¬c.forces g q.read)

theorem roSet_compl_iff_stronger (C : PosetRO (CollapseCondition D))
    (p : CollapseCondition D) :
    p∈roSet Cᶜ ↔ ∀ q≤p,q∉roSet C := by
  change p∈((C : LowerSet (CollapseCondition D))ᶜ) ↔ ∀ q≤p,q∉(C : LowerSet (CollapseCondition D))
  exact lower_mem_hnot _ _

theorem groundSignedBit_exact_of_old (g : D→Cantor) {p : CollapseCondition D}
    {i b : ℕ} (hi : i<p.width) (v : Bool) :
    p∈roSet (if v then groundBitEvent g i b else (groundBitEvent g i b)ᶜ) ↔
      g (p.read ⟨i,hi⟩) b=v := by
  cases v
  · rw [show (if false then groundBitEvent g i b else (groundBitEvent g i b)ᶜ)=
      (groundBitEvent g i b)ᶜ from rfl,roSet_compl_iff_stronger]
    constructor
    · intro h
      cases v : g (p.read ⟨i,hi⟩) b
      · rfl
      · exact (h p le_rfl ((groundBitEvent_exact_of_old g hi).mpr v)).elim
    · intro h q hqp hv
      obtain ⟨hq,e⟩ := old_slot hqp i hi
      have eq := (groundBitEvent_exact_of_old g hq).mp hv
      rw [e,h] at eq
      exact Bool.false_ne_true eq
  · exact groundBitEvent_exact_of_old g hi

/-- Literal equivalence of the existing book Borel compiler with
Boolean-valued truth in the regular-open completion of actual P(S). -/
theorem actualCollapse_borel_forcing_exact [Infinite D] (g : D→Cantor)
    (c : EnumerationTest) (p : CollapseCondition D) :
    p∈roSet (enumerationBooleanValue (groundBitEvent g) c) ↔ c.forces g p.read := by
  induction c generalizing p with
  | atom i b v =>
    let C := if v then groundBitEvent g i b else (groundBitEvent g i b)ᶜ
    change p∈roSet C ↔ _
    rw [atom_forces_iff_stronger]
    constructor
    · intro h q hqp hi
      exact (groundSignedBit_exact_of_old g hi v).mp ((C : LowerSet (CollapseCondition D)).lower hqp h)
    · intro h
      apply (regularize_roSet C p).mp
      intro q hqp
      obtain ⟨r,hrq,hi⟩ := dense_width i q
      exact ⟨r,hrq,(groundSignedBit_exact_of_old g hi v).mpr (h r (hrq.trans hqp) hi)⟩
  | neg c ih =>
    change p∈roSet (enumerationBooleanValue (groundBitEvent g) c)ᶜ ↔ _
    rw [roSet_compl_iff_stronger,neg_forces_iff_stronger]
    exact forall_congr' fun q=>forall_congr' fun _=>not_congr (ih q)
  | conjunction cs ih =>
    change p∈roSet (⨅ i,enumerationBooleanValue (groundBitEvent g) (cs i)) ↔
      ∀ i,(cs i).forces g p.read
    have each :
        p∈roSet (⨅ i,enumerationBooleanValue (groundBitEvent g) (cs i)) ↔
          ∀ i,p∈roSet (enumerationBooleanValue (groundBitEvent g) (cs i)) := by
      simp only [←condition_le_iff,le_iInf_iff]
    exact each.trans (forall_congr' fun i=>ih i p)

end CollapseCondition

#print axioms CollapseCondition.atom_forces_iff_stronger
#print axioms CollapseCondition.actualCollapse_borel_forcing_exact

end InvariantsUniversality.GregoryCollapse
