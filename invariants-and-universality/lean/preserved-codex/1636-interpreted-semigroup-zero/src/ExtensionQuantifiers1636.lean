import ExtensionCore1636

/-! Bounded quantification over all members, including mixed ones.
The ground indices only compute a Boolean join or meet. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {p : A}
    {x y z t : Name A} {f g : Name A → A}

theorem reflN : p ≤ beq x x := le_top.trans (beq_refl _).ge
theorem revN (h : p ≤ beq x y) : p ≤ beq y x := h.trans_eq (beq_symm _ _)
theorem transN (h : p ≤ beq x y) (e : p ≤ beq y z) : p ≤ beq x z :=
  (le_inf h e).trans (beq_trans _ _ _)
theorem subN (h : p ≤ beq x y) : p ≤ sub x y := by rw [beq_iff] at h;exact h.trans inf_le_left
theorem member (he : p ≤ beq x y) (h : p ≤ mem x z) : p ≤ mem y z :=
  (le_inf he h).trans (mem_congr_item _ _ _)
theorem member' (he : p ≤ beq y z) (h : p ≤ mem x y) : p ≤ mem x z :=
  (le_inf le_rfl h).trans (mem_congr_set (subN he))
theorem paired (he : p ≤ beq x y) (hf : p ≤ beq z t) : p ≤ beq (pair x z) (pair y t) :=
  by rw [canonicalPair_beq_eq];exact le_inf he hf

theorem Stable.move (h : Stable f) (he : p ≤ beq x y) (hx : p ≤ f x) : p ≤ f y :=
  (le_inf he hx).trans (h x y)
theorem Stable.cut (h : Stable f) (he : p ≤ beq x y) : p ⊓ f x = p ⊓ f y :=
  le_antisymm (le_inf inf_le_left (h.move (inf_le_left.trans he) inf_le_right))
    (le_inf inf_le_left (h.move (inf_le_left.trans (revN he)) inf_le_right))
theorem Stable.imp (hf : Stable f) (hg : Stable g) : Stable (fun x => f x ⇨ g x) := by
  intro x y
  apply le_himp_iff.mpr
  have e : beq x y ⊓ (f x ⇨ g x) ⊓ f y ≤ beq x y := inf_le_left.trans inf_le_left
  exact hg.move e ((le_inf (inf_le_left.trans inf_le_right)
    (hf.move (revN e) inf_le_right)).trans himp_inf_le)
theorem Stable.const (p : A) : Stable (fun _ => p) := fun _ _ => inf_le_right
theorem Stable.inside (x : Name A) : Stable (fun y => mem y x) := fun a b => mem_congr_item a b x
theorem Stable.has (x : Name A) : Stable (fun y => mem x y) :=
  fun _ _ => mem_congr_set (subN le_rfl)
theorem Stable.eq (x : Name A) : Stable (fun y => beq y x) :=
  fun _ _ => transN (revN inf_le_left) inf_le_right
theorem Stable.eq' (x : Name A) : Stable (fun y => beq x y) :=
  fun _ _ => transN inf_le_right inf_le_left

theorem bExists (X : Name A) (h : Stable f) :
    (⨆ x : Name A, mem x X ⊓ f x) = ⨆ i, X.weight i ⊓ f (X.item i) := by
  apply le_antisymm
  · refine iSup_le fun a => ?_
    rw [mem,iSup_inf_eq]
    exact iSup_le fun i => le_iSup_of_le i
      (le_inf (inf_le_left.trans inf_le_left) (h.move (inf_le_left.trans inf_le_right) inf_le_right))
  · exact iSup_le fun i => le_iSup_of_le (X.item i) (inf_le_inf_right _ (entry_mem _ _))

theorem bAll (X : Name A) (h : Stable f) :
    (⨅ x : Name A, mem x X ⇨ f x) = ⨅ i, X.weight i ⇨ f (X.item i) := by
  apply le_antisymm
  · exact le_iInf fun i => le_himp_iff.mpr
      ((inf_le_inf (iInf_le _ (X.item i)) (entry_mem _ _)).trans himp_inf_le)
  · refine le_iInf fun a => le_himp_iff.mpr ?_
    rw [mem,inf_iSup_eq]
    exact iSup_le fun i => h.move (revN (inf_le_right.trans inf_le_right))
      ((inf_le_inf (iInf_le _ i) inf_le_left).trans himp_inf_le)

variable (U : Ultra A)
theorem exists_mem (X : Name A) (h : Stable f) {Q : Obj U → Prop}
    (e : ∀ x, Q (obj U x) ↔ U.holds (f x)) :
    (∃ x ∈ obj U X, Q x) ↔ U.holds (⨆ i, X.weight i ⊓ f (X.item i)) := by
  rw [← bExists X h,witness U (predicate_inf (Stable.inside X) h)]
  constructor
  · rintro ⟨x,hx,hq⟩
    obtain ⟨a,rfl⟩ := onto U x
    exact ⟨a,U.meet hx ((e a).mp hq)⟩
  · rintro ⟨a,ha⟩
    obtain ⟨hx,hq⟩ := (both U).mp ha
    exact ⟨obj U a,hx,(e a).mpr hq⟩

theorem forall_mem (X : Name A) (h : Stable f) {Q : Obj U → Prop}
    (e : ∀ x, Q (obj U x) ↔ U.holds (f x)) :
    (∀ x ∈ obj U X, Q x) ↔ U.holds (⨅ i, X.weight i ⇨ f (X.item i)) := by
  rw [← bAll X h,all_names U ((Stable.inside X).imp h)]
  constructor
  · exact fun hx a => (implies U).mpr fun ha => (e a).mp (hx _ ha)
  · intro hx x
    obtain ⟨a,rfl⟩ := onto U x
    exact fun ha => (e a).mpr ((implies U).mp (hx a) ha)

def Sub {U : Ultra A} (a b : Obj U) : Prop := ∀ x ∈ a, x ∈ b

theorem sub_obj (x y : Name A) : Sub (obj U x) (obj U y) ↔ U.holds (sub x y) :=
  forall_mem U x (Stable.inside y) (Q := fun a => a ∈ obj U y) (fun _ => Iff.rfl)

theorem ext {a b : Obj U} (h : ∀ t : Obj U, t ∈ a ↔ t ∈ b) : a = b := by
  obtain ⟨x,rfl⟩ := onto U a
  obtain ⟨y,rfl⟩ := onto U b
  rw [eq_obj,beq_iff,both,← sub_obj,← sub_obj]
  exact ⟨fun t => (h t).mp,fun t => (h t).mpr⟩

end IU.Model1636.Extension
