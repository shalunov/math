import ExtensionFoundation1636

/-! Choice from arbitrary nonempty sets. Overlapping names for the
same set use only the first available representative. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

def first (X : Name A) (i : X.idx) :=
  X.weight i ⊓ (⨆ j : {j // WellOrderingRel j i},
    X.weight j.val ⊓ beq (X.item i) (X.item j.val))ᶜ

theorem first_cover (X x : Name A) :
    mem x X ≤ ⨆ i, first X i ⊓ beq x (X.item i) := by
  refine iSup_le fun i => ?_
  induction i using (IsWellOrder.wf (r := WellOrderingRel)).induction with
  | h i ih =>
    let b := ⨆ j : {j // WellOrderingRel j i}, X.weight j.val ⊓ beq (X.item i) (X.item j.val)
    refine IU1645.Pad.split b ?_
      (le_iSup_of_le i (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
        (inf_le_left.trans inf_le_right)))
    dsimp only [b]
    rw [inf_iSup_eq]
    exact iSup_le fun j => (le_inf (inf_le_right.trans inf_le_left)
      (transN (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))).trans
        (ih j.val j.property)

theorem first_excludes {X : Name A} {i j : X.idx} {p : A}
    (hi : p ≤ first X i) (hj : p ≤ first X j) (he : p ≤ beq (X.item i) (X.item j))
    (hlt : WellOrderingRel j i) : p ≤ ⊥ := by
  have hl := le_iSup_of_le (f := fun k : {j // WellOrderingRel j i} =>
    X.weight k.val ⊓ beq (X.item i) (X.item k.val)) ⟨j,hlt⟩
      (le_inf (hj.trans inf_le_left) he)
  exact (le_inf hl (hi.trans inf_le_right)).trans inf_compl_eq_bot.le

def choices (X : Name A) (f : X.idx → Name A) : Name A :=
  .sup X.idx (fun i => pair (X.item i) (f i)) (first X)

theorem choices_at (X : Name A) (f : X.idx → Name A) (x y : Name A) :
    mem (pair x y) (choices X f) = ⨆ i, first X i ⊓ (beq x (X.item i) ⊓ beq y (f i)) := by
  simp only [mem,choices,idx,weight,item,canonicalPair_beq_eq]

theorem choices_single (X : Name A) (f : X.idx → Name A) (x y z : Name A) :
    mem (pair x y) (choices X f) ⊓ mem (pair x z) (choices X f) ≤ beq y z := by
  rw [choices_at,choices_at,iSup_inf_eq]
  refine iSup_le fun i => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun j => ?_
  let p := first X i ⊓ (beq x (X.item i) ⊓ beq y (f i)) ⊓
    (first X j ⊓ (beq x (X.item j) ⊓ beq z (f j)))
  have hi : p ≤ first X i := inf_le_left.trans inf_le_left
  have hj : p ≤ first X j := inf_le_right.trans inf_le_left
  have he : p ≤ beq (X.item i) (X.item j) :=
    transN (revN (inf_le_left.trans (inf_le_right.trans inf_le_left)))
      (inf_le_right.trans (inf_le_right.trans inf_le_left))
  rcases trichotomous (r := WellOrderingRel) i j with lt|rfl|gt
  · exact (first_excludes hj hi (revN he) lt).trans bot_le
  · exact transN (inf_le_left.trans (inf_le_right.trans inf_le_right))
      (revN (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  · exact (first_excludes hi hj he gt).trans bot_le

theorem choices_value (X : Name A) (f : X.idx → Name A)
    (hf : ∀ i, mem (f i) (X.item i) = ⨆ t, mem t (X.item i)) (x z : Name A) :
    mem x X ⊓ mem z x ≤ ⨆ y, mem y x ⊓ mem (pair x y) (choices X f) := by
  refine (inf_le_inf_right _ (first_cover X x)).trans ?_
  rw [iSup_inf_eq]
  refine iSup_le fun i => le_iSup_of_le (f i) (le_inf ?_ ?_)
  · refine member' (revN (inf_le_left.trans inf_le_right)) ?_
    rw [hf]
    exact le_iSup_of_le z (member' (inf_le_left.trans inf_le_right) inf_le_right)
  · rw [choices_at]
    exact le_iSup_of_le i (le_inf (inf_le_left.trans inf_le_left)
      (le_inf (inf_le_left.trans inf_le_right) reflN))

theorem choice (a : Obj U) (h : ∀ x ∈ a, ∃ y, y ∈ x) :
    ∃ b G : Obj U, Arr G a b ∧ ∀ x ∈ a, ∃ y ∈ x, Edge G x y := by
  obtain ⟨X,rfl⟩ := onto U a
  obtain ⟨b,hb⟩ := union_set U (obj U X)
  choose f hf using fun i : X.idx => Raw.maximum _ (Stable.inside (X.item i))
  let g := choices X f
  obtain ⟨G,hG⟩ := separate U (Stable.inside g) (product (obj U X) b)
    (Q := fun z => z ∈ obj U g) (fun _ => Iff.rfl)
  have hh (x : Obj U) (hx : x ∈ obj U X) : ∃ y ∈ x, Edge G x y := by
    obtain ⟨t,rfl⟩ := onto U x
    obtain ⟨w,hw⟩ := h _ hx
    obtain ⟨z,rfl⟩ := onto U w
    obtain ⟨y,hy⟩ := (witness U ((Stable.inside t).and (stable_edge g t))).mp
      (U.up (choices_value X f hf t z) (U.meet hx hw))
    obtain ⟨ht,he⟩ := (both U).mp hy
    refine ⟨obj U y,ht,?_⟩
    rw [Edge,hG,pair_iff,opair_at,mem_obj]
    exact ⟨⟨hx,(hb _).mpr ⟨_,hx,ht⟩⟩,he⟩
  refine ⟨b,G,⟨fun z hz => ((hG z).mp hz).1,?_⟩,hh⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := hh x hx
  refine ⟨y,⟨(hb _).mpr ⟨_,hx,hy⟩,he⟩,?_⟩
  rintro z ⟨_,hz⟩
  obtain ⟨t,rfl⟩ := onto U x
  obtain ⟨s,rfl⟩ := onto U y
  obtain ⟨r,rfl⟩ := onto U z
  exact (eq_obj U).mpr (U.up (choices_single X f t r s)
    (U.meet ((edge_obj U ..).mp ((hG _).mp hz).2) ((edge_obj U ..).mp ((hG _).mp he).2)))
end IU.Model1636.Extension
