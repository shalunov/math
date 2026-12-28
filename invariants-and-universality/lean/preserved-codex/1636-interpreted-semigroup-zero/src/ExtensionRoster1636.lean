import ExtensionFSigma1636

/-! Internal bijections from checked ordinals. Membership at a moving
ordinal or a moving value uses a genuine mixed witness in the model. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632 IU1633 IU1633.Names Steps
open scoped Classical
variable {A I : Type} [CompleteBooleanAlgebra A] (U : Ultra A)
    {X Y : Name A} {r s : I → Name A}

structure Listing (X : Name A) (r : I → Name A) : Prop where
  covers : ∀ x, mem x X = ⨆ i, beq x (r i)
  apart : ∀ i j, i ≠ j → beq (r i) (r j) = ⊥

theorem Listing.entry (h : Listing X r) (i : I) {p : A} : p ≤ mem (r i) X := by
  rw [h.covers];exact le_iSup_of_le i reflN

def zipName (r s : I → Name A) := listName (fun i => pair (r i) (s i))

theorem zip_at (r s : I → Name A) (x y : Name A) :
    mem (pair x y) (zipName r s) = ⨆ i, beq x (r i) ⊓ beq y (s i) := by
  simp only [zipName,list_mem,canonicalPair_beq_eq]

theorem zip_one (r s : I → Name A) (i : I) (x y : Name A) {p : A}
    (hx : p ≤ beq x (r i)) (hy : p ≤ beq y (s i)) : p ≤ mem (pair x y) (zipName r s) := by
  rw [zip_at];exact le_iSup_of_le i (le_inf hx hy)

theorem zip_single (h : Listing X r) (s : I → Name A) (x y z : Name A) :
    mem (pair x y) (zipName r s) ⊓ mem (pair x z) (zipName r s) ≤ beq y z := by
  rw [zip_at,zip_at,iSup_inf_eq]
  refine iSup_le fun i => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun j => ?_
  by_cases e : i = j
  · subst j
    exact transN (inf_le_left.trans inf_le_right) (revN (inf_le_right.trans inf_le_right))
  · exact (transN (revN (inf_le_left.trans inf_le_left)) (inf_le_right.trans inf_le_left)).trans
      ((h.apart i j e).le.trans bot_le)

theorem zip_equiv (h : Listing X r) (k : Listing Y s) : Equip (obj U X) (obj U Y) := by
  let g := zipName r s
  obtain ⟨G,hG⟩ := separate U (Stable.inside g) (product (obj U X) (obj U Y))
    (Q := fun z => z ∈ obj U g) (fun _ => Iff.rfl)
  have edge (a b : Obj U) : Edge G a b ↔ (a ∈ obj U X ∧ b ∈ obj U Y) ∧ Edge (obj U g) a b := by
    rw [Edge,hG,pair_iff];rfl
  have arr : Arr G (obj U X) (obj U Y) := by
    refine ⟨fun z hz => ((hG z).mp hz).1,?_⟩
    intro a ha
    obtain ⟨x,rfl⟩ := onto U a
    have hm : mem x X ≤ ⨆ y, mem y Y ⊓ mem (pair x y) g := by
      rw [h.covers]
      exact iSup_le fun i => le_iSup_of_le (s i) (le_inf (k.entry _) (zip_one _ _ i _ _ le_rfl reflN))
    obtain ⟨y,hy⟩ := (witness U ((Stable.inside Y).and (stable_edge g x))).mp (U.up hm ha)
    obtain ⟨ht,he⟩ := (both U).mp hy
    refine ⟨obj U y,⟨ht,(edge _ _).mpr ⟨⟨ha,ht⟩,(edge_obj U ..).mpr he⟩⟩,?_⟩
    rintro b ⟨_,hb⟩
    obtain ⟨z,rfl⟩ := onto U b
    exact (eq_obj U).mpr (U.up (zip_single h s x z y)
      (U.meet ((edge_obj U ..).mp ((edge _ _).mp hb).2) he))
  refine ⟨G,⟨arr,?_⟩,⟨arr,?_⟩⟩
  · intro b hb
    obtain ⟨y,rfl⟩ := onto U b
    have hm : mem y Y ≤ ⨆ x, mem x X ⊓ mem (pair x y) g := by
      rw [k.covers]
      exact iSup_le fun i => le_iSup_of_le (r i) (le_inf (h.entry _) (zip_one _ _ i _ _ reflN le_rfl))
    obtain ⟨x,hx⟩ := (witness U ((Stable.inside X).and (stable_edge' g y))).mp (U.up hm hb)
    obtain ⟨ht,he⟩ := (both U).mp hx
    exact ⟨obj U x,ht,(edge _ _).mpr ⟨⟨ht,hb⟩,(edge_obj U ..).mpr he⟩⟩
  · intro a _ b _ c ha hb
    obtain ⟨x,rfl⟩ := onto U a
    obtain ⟨y,rfl⟩ := onto U b
    obtain ⟨z,rfl⟩ := onto U c
    have rev (w : Name A) (hw : Edge G (obj U w) (obj U z)) :
        U.holds (mem (pair z w) (zipName s r)) := by
      have he := (edge_obj U ..).mp ((edge _ _).mp hw).2
      rw [zip_at]
      rw [show g = zipName r s from rfl,zip_at] at he
      exact U.up (iSup_mono fun _ => (inf_comm _ _).le) he
    exact (eq_obj U).mpr (U.up (zip_single k r z x y) (U.meet (rev x ha) (rev y hb)))

def ordinal (U : Ultra A) (a : Ordinal.{0}) := obj U (check (ordPreset a))
def card (U : Ultra A) (κ : Cardinal.{0}) := ordinal U κ.ord

theorem ordinal_list (a : Ordinal.{0}) :
    Listing (check (ordPreset a) : Name A) (fun i => check (ordLabel a i)) := by
  refine ⟨fun x => ?_,fun i j h => ?_⟩
  · rw [check_ordPreset];exact list_mem _ _
  · rw [check_beq,ite_eq_right];exact fun he => h (ordLabel_inj a i j he)

theorem real_equip {r : Labels → RealName A} (hr : Bijection r) :
    Equip (card U lam) (reals U) := by
  rw [reals,naturals,basis,power_obj]
  refine zip_equiv U (ordinal_list _) (s := fun i => real (r i)) ⟨?_,?_⟩
  · intro x
    rw [power_at]
    apply le_antisymm
    · have ht := hr.2 (stream x)
      rw [← inf_top_eq (a := sub x _),← ht,inf_iSup_eq]
      exact iSup_le fun i => le_iSup_of_le i
        (transN (normalize_real inf_le_left) (real_eq.mpr (RealCount.below.mp inf_le_right)))
    · refine iSup_le fun i => le_iInf fun j => le_himp_iff.mpr ?_
      exact (sub_apply (subN le_rfl) j).trans ((top_inf_eq _).ge.trans
        (mem_congr_set (subset_typed _).ge))
  · intro i j h; exact hr.1 i j h _ (real_eq.mp le_rfl)
end IU.Model1636.Extension
