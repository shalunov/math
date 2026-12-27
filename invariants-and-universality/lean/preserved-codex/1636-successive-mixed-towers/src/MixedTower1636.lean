import MixedLocal1636

/-! Directed families indexed by θ. These are towers under
embeddability, with no choice of commuting transition maps asserted. -/
noncomputable section
namespace IU.Model1636.Mixed
open Cardinal Order Set IU1631 IU1632 IU1645 EastonGround DeltaCount
abbrev T := Stage theta

theorem successor : succ lam = theta := by rw [lam,theta,succ_aleph]; rfl

theorem regular : theta.IsRegular := successor ▸ isRegular_succ uncountable_lam.le

theorem bounded {J : Type} (hj : #J ≤ lam) (f : J → T) : ∃ z, ∀ j, f j ≤ z := by
  have h : #(range f) < Order.cof T :=
    (mk_range_le.trans hj).trans_lt (lam_lt_theta.trans_eq (stage_cof regular).symm)
  obtain ⟨z,hz⟩ : BddAbove (range f) :=
    BddAbove.of_not_isCofinal fun hu => h.not_ge (cof_le hu)
  exact ⟨z,fun j => hz (mem_range_self _)⟩

/-- Every earlier host and every earlier item on the covering list
embeds into a single next host. There are at most Λ such tasks. -/
theorem increasing {X : Type} (good : X → Prop) (fit : X → X → Prop)
    (g : T → X) (hg : ∀ i, good (g i))
    (jointly : ∀ {J : Type}, #J ≤ lam → ∀ G : J → X, (∀ j, good (G j)) →
      ∃ H, good H ∧ ∀ j, fit (G j) H) :
    ∃ H : T → X, (∀ i, good (H i)) ∧
      ∀ i j, i < j → fit (H i) (H j) ∧ fit (g i) (H j) := by
  let Y := {x : X // good x}
  have step (j : T) (prev : ∀ i : T, i < j → Y) :
      ∃ r : Y, ∀ i (hi : i < j), fit (prev i hi).val r.val ∧ fit (g i) r.val := by
    have sz : #(Iio j) ≤ lam := lt_succ_iff.mp ((stage_initial_small j).trans_eq successor.symm)
    let input : Iio j ⊕ Iio j → Y := Sum.elim (fun i => prev i i.property)
      (fun i => ⟨g i,hg i⟩)
    have hs : #(Iio j ⊕ Iio j) ≤ lam := by
      rw [mk_sum,lift_id]
      exact (add_le_add sz sz).trans_eq (add_eq_self uncountable_lam.le)
    obtain ⟨h,hh,hf⟩ := jointly hs (fun i => (input i).val) (fun i => (input i).property)
    exact ⟨⟨h,hh⟩,fun i hi => ⟨hf (.inl ⟨i,hi⟩),hf (.inr ⟨i,hi⟩)⟩⟩
  let h : T → Y := wellFounded_lt.fix (fun j prev => (step j prev).choose)
  refine ⟨fun i => (h i).val,fun i => (h i).property,fun i j hij => ?_⟩
  change fit (h i).val (h j).val ∧ fit (g i) (h j).val
  rw [show h j = (step j (fun i _ => h i)).choose from WellFounded.fix_eq _ _ _]
  exact (step j (fun i _ => h i)).choose_spec i hij

/-- Effective codes need only distinguish the operations on checked
inputs. They can severely undercount the set of raw structures. -/
theorem list {X C : Type} (hs : #C ≤ theta) (good : X → Prop)
    (ex : ∃ x, good x) (record : X → C) :
    ∃ g : T → X, (∀ i, good (g i)) ∧ ∀ x, good x → ∃ i, record x = record (g i) := by
  let f (x : {x // good x}) := record x.val
  obtain ⟨x,hx⟩ := ex
  let : Nonempty (Subtype (range f)) := ⟨⟨record x,⟨⟨x,hx⟩,rfl⟩⟩⟩
  obtain ⟨l,hl⟩ := IU1635.list_of_bound ((mk_subtype_le (range f)).trans hs)
  choose g hg using fun i => (l i).property
  refine ⟨fun i => (g i).val,fun i => (g i).property,fun y hy => ?_⟩
  obtain ⟨i,hi⟩ := hl ⟨_,⟨⟨y,hy⟩,rfl⟩⟩
  exact ⟨i,((hg i).trans (congrArg Subtype.val hi)).symm⟩

end IU.Model1636.Mixed
