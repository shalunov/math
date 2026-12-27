module

public import IUUniversalPalette
public import Mathlib.SetTheory.ZFC.Rank
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.Logic.Equiv.List

/-!
# Universal colors, §3.3.1, lines 400–414

The Borel readout takes the first differing rank in the membership closures
of actual roots. The final local result takes the unary alternatives as input.
No arbitrary-host copy theorem is used.
-/

@[expose] public section

namespace InvariantsUniversality.Layer

/-! ## Pointed membership graphs, their pure values and root-inclusive closure -/

section
open Set

abbrev V := ZFSet.{0}
abbrev Raw := ℕ → ℕ → Bool

def Interprets (g : Raw) (f : ℕ → V) : Prop :=
  ∀ i a, a ∈ f i ↔ ∃ j, g i j = true ∧ f j = a

def Valid (β : Ordinal.{0}) (g : Raw) : Prop :=
  ∃ f, Interprets g f ∧ ∀ i, (f i).rank < β

abbrev Code (β : Ordinal.{0}) := {g : Raw // Valid β g}

variable {β : Ordinal.{0}}
noncomputable def val (c : Code β) : ℕ → V := c.property.choose
noncomputable def root (c : Code β) := val c 0

theorem interp (c : Code β) : Interprets c.val (val c) := c.property.choose_spec.1

theorem val_lt (c : Code β) (i : ℕ) : (val c i).rank < β := c.property.choose_spec.2 i

def tc (y : V) : Set V := {a | Relation.ReflTransGen (fun u v : V => v ∈ u) y a}

def layer (y : V) (ξ : Ordinal.{0}) : Set V := {a | a ∈ tc y ∧ a.rank = ξ}

variable {T I : Type*} [MeasurableSpace T] [Countable I] {P : T → I → Prop}

theorem mAll (h : ∀ i, MeasurableSet {t | P t i}) : MeasurableSet {t | ∀ i, P t i} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter h

theorem mEx (h : ∀ i, MeasurableSet {t | P t i}) : MeasurableSet {t | ∃ i, P t i} := by
  rw [ofPred_exists]
  exact MeasurableSet.iUnion h

def reaches (g : Raw) (i : ℕ) : Prop :=
  Relation.ReflTransGen (fun u v => g u v = true) 0 i

theorem tc_iff (c : Code β) (a : V) :
    a ∈ tc (root c) ↔ ∃ i, reaches c.val i ∧ val c i = a := by
  constructor
  · intro h
    change Relation.ReflTransGen _ _ _ at h
    induction h with
    | refl => exact ⟨0, .refl, rfl⟩
    | tail _ h ih =>
      obtain ⟨i, hi, rfl⟩ := ih
      obtain ⟨j, hj, he⟩ := (interp c i _).mp h
      exact ⟨j, hi.tail hj, he⟩
  · rintro ⟨i, hi, rfl⟩
    unfold reaches at hi
    induction hi with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact Relation.ReflTransGen.tail ih ((interp c _ _).mpr ⟨_, h, rfl⟩)

theorem tc_countable (c : Code β) : (tc (root c)).Countable := by
  apply (countable_range (val c)).mono
  intro a ha
  obtain ⟨i, _, hi⟩ := (tc_iff c a).mp ha
  exact ⟨i, hi⟩

theorem interp_unique {g : Raw} {f d : ℕ → V} (hf : Interprets g f) (hd : Interprets g d) :
    f = d := by
  funext i
  induction i using (InvImage.wf (fun j => (f j).rank) wellFounded_lt).induction with
  | h i ih =>
    apply ZFSet.ext
    intro a
    rw [hf, hd]
    refine exists_congr fun j => and_congr_right fun he => ?_
    rw [ih j (ZFSet.rank_lt_of_mem ((hf i _).mpr ⟨j, he, rfl⟩))]

end

/-! ## The raw Borel domain at an arbitrary countable ordinal bound -/

section
/-- A node enters below β if all its children enter below one common α < β. -/
inductive Staged (g : Raw) : Ordinal.{0} → ℕ → Prop where
  | step {β i} (α : Set.Iio β) (h : ∀ j, g i j = true → Staged g α.val j) : Staged g β i

theorem staged_iff {g : Raw} {β : Ordinal.{0}} {i : ℕ} :
    Staged g β i ↔ ∃ α : Set.Iio β, ∀ j, g i j = true → Staged g α.val j := by
  constructor
  · rintro ⟨α, h⟩
    exact ⟨α, h⟩
  · rintro ⟨α, h⟩
    exact .step α h

theorem staged_acc {g : Raw} {β : Ordinal.{0}} {i : ℕ} (h : Staged g β i) :
    Acc (fun j i => g i j = true) i := by
  induction h with
  | step _ _ ih => exact Acc.intro _ ih

theorem staged_rank {g : Raw} {f : ℕ → V} (hf : Interprets g f)
    (β : Ordinal.{0}) (i : ℕ) : Staged g β i ↔ (f i).rank < β := by
  induction β using WellFoundedLT.induction generalizing i with
  | ind β ih =>
    rw [staged_iff]
    constructor
    · rintro ⟨α, h⟩
      refine lt_of_le_of_lt (ZFSet.rank_le_iff.mpr ?_) α.property
      intro a ha
      obtain ⟨j, hj, rfl⟩ := (hf i a).mp ha
      exact (ih α.val α.property j).mp (h j hj)
    · intro h
      refine ⟨⟨_, h⟩, fun j hj => (ih _ h j).mpr ?_⟩
      exact ZFSet.rank_lt_of_mem ((hf i _).mpr ⟨j, hj, rfl⟩)

theorem valid_iff_staged {g : Raw} {β : Ordinal.{0}} :
    Valid β g ↔ ∀ i, Staged g β i := by
  constructor
  · rintro ⟨f, hf, hβ⟩ i
    exact (staged_rank hf β i).mpr (hβ i)
  · intro h
    have hw : WellFounded (fun j i => g i j = true) :=
      .intro fun i => staged_acc (h i)
    let f : ℕ → V := hw.fix (C := fun _ => V) fun i recu =>
      ZFSet.range fun j : {j // g i j = true} => recu j.val j.property
    have hf : Interprets g f := by
      intro i a
      have e : f i = ZFSet.range (fun j : {j // g i j = true} => f j.val) :=
        WellFounded.fix_eq _ _ _
      rw [e, ZFSet.mem_range]
      exact ⟨fun ⟨j, hj⟩ => ⟨j.val, j.property, hj⟩, fun ⟨j, hj, he⟩ => ⟨⟨j, hj⟩, he⟩⟩
    exact ⟨f, hf, fun i => (staged_rank hf β i).mp (h i)⟩

theorem staged_borel (β : Ordinal.{0}) [hβ : Countable (Set.Iio β)] (i : ℕ) :
    MeasurableSet {g : Raw | Staged g β i} := by
  revert hβ i
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hβ i
    simp only [staged_iff (β := β)]
    refine mEx fun α => mAll fun j => MeasurableSet.imp ?_ ?_
    · exact measurableSet_eq_fun ((measurable_pi_apply j).comp (measurable_pi_apply i))
        measurable_const
    · have : Countable (Set.Iio α.val) := Set.countable_coe_iff.mpr
        ((Set.countable_coe_iff.mp hβ).mono (Set.Iio_subset_Iio α.property.le))
      exact ih α.val α.property j

theorem valid_borel (β : Ordinal.{0}) [Countable (Set.Iio β)] :
    MeasurableSet {g : Raw | Valid β g} := by
  simp only [valid_iff_staged]
  exact mAll (staged_borel β)

theorem rank_le_borel {β : Ordinal.{0}} [hβ : Countable (Set.Iio β)]
    (ξ : Set.Iio β) (i : ℕ) : MeasurableSet {c : Code β | (val c i).rank ≤ ξ.val} := by
  have : Countable (Set.Iio (Order.succ ξ.val)) := Set.countable_coe_iff.mpr
    ((Set.countable_coe_iff.mp hβ).mono (Set.Iio_subset_Iio (Order.succ_le_iff.mpr ξ.property)))
  have e (c : Code β) : (val c i).rank ≤ ξ.val ↔ Staged c.val (Order.succ ξ.val) i :=
    Order.lt_succ_iff.symm.trans (staged_rank (interp c) _ _).symm
  simp only [e]
  exact (staged_borel _ i).preimage measurable_subtype_coe

/-- A natural-number code exists exactly for a root of bounded rank with
countable transitive closure. Repeated indices allow finite closures too. -/
theorem code_iff {β : Ordinal.{0}} (y : V) :
    (∃ c : Code β, root c = y) ↔ (tc y).Countable ∧ y.rank < β := by
  classical
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨tc_countable c, val_lt c 0⟩
  · rintro ⟨hc, hy⟩
    have hroot : y ∈ tc y := Relation.ReflTransGen.refl
    obtain ⟨e, he⟩ := hc.exists_eq_range ⟨y, hroot⟩
    let f : ℕ → V := fun i => Nat.casesOn i y e
    have hf (i : ℕ) : f i ∈ tc y := by
      cases i with
      | zero => exact hroot
      | succ j => rw [he]; exact ⟨j, rfl⟩
    let g : Raw := fun i j => decide (f j ∈ f i)
    have hi : Interprets g f := by
      intro i a
      simp only [g, decide_eq_true_eq]
      constructor
      · intro ha
        have h : a ∈ tc y := Relation.ReflTransGen.tail (hf i) ha
        rw [he] at h
        obtain ⟨j, rfl⟩ := h
        exact ⟨j + 1, ha, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact hj
    have hlt (a : V) (ha : a ∈ tc y) : a.rank < β := by
      change Relation.ReflTransGen _ _ _ at ha
      induction ha with
      | refl => exact hy
      | tail _ h ih => exact (ZFSet.rank_lt_of_mem h).trans ih
    let c : Code β := ⟨g, f, hi, fun i => hlt _ (hf i)⟩
    exact ⟨c, congrFun (interp_unique (interp c) hi) 0⟩

end

/-! ## Membership trees on finite paths, newest edge first -/

section
abbrev Tree := List ℕ → Bool

def IsTree (t : Tree) : Prop :=
  t [] = true ∧ ∀ (u : List ℕ) (k : ℕ), t (k :: u) = true → t u = true

theorem isTree_borel : MeasurableSet {t : Tree | IsTree t} := by
  have hm (u : List ℕ) : MeasurableSet {t : Tree | t u = true} :=
    measurableSet_eq_fun (measurable_pi_apply u) measurable_const
  exact (hm []).inter (mAll fun u => mAll fun k => (hm (k :: u)).imp (hm u))

def path : ℕ ≃ List ℕ := Equiv.listNatEquivNat.symm

theorem path_zero : path 0 = [] := Equiv.listNatEquivNat.symm_apply_eq.mpr rfl

def treeRaw (t : Tree) : Raw := fun i j =>
  if path j ≠ [] ∧ (path j).tail = path i then t (path j) else false

theorem tree_edge (t : Tree) (i j : ℕ) :
    treeRaw t i j = true ↔ t (path j) = true ∧ ∃ k, path j = k :: path i := by
  unfold treeRaw
  cases path j <;> simp [and_comm]

theorem treeRaw_measurable : Measurable treeRaw := by
  refine .of_eval fun i => .of_eval fun j => ?_
  unfold treeRaw
  split
  · exact measurable_pi_apply _
  · exact measurable_const

/-- No constraints are imposed on the values assigned to absent paths. -/
def TreeInterprets (t : Tree) (f : List ℕ → V) : Prop :=
  ∀ u, t u = true → ∀ a, a ∈ f u ↔ ∃ k, t (k :: u) = true ∧ f (k :: u) = a

variable {t : Tree} {f : List ℕ → V} {β : Ordinal.{0}}

def treeValues (t : Tree) (f : List ℕ → V) (i : ℕ) : V :=
  if t (path i) then f (path i) else ∅

theorem tree_interp (ht : IsTree t) (hf : TreeInterprets t f) :
    Interprets (treeRaw t) (treeValues t f) := by
  intro i a
  constructor
  · intro ha
    by_cases hi : t (path i) = true
    · rw [treeValues, ite_eq_left hi] at ha
      obtain ⟨k, hk, rfl⟩ := (hf _ hi a).mp ha
      refine ⟨path.symm (k :: path i), ?_, ?_⟩ <;> simp [tree_edge, treeValues, hk]
    · simp [treeValues, hi] at ha
  · rintro ⟨j, hij, rfl⟩
    obtain ⟨hj, k, hk⟩ := (tree_edge _ _ _).mp hij
    rw [hk] at hj
    have hi := ht.2 _ _ hj
    simp only [treeValues, hk, hj, hi, ite_true]
    exact (hf _ hi _).mpr ⟨k, hj, rfl⟩

/-- A rank bound at the root already bounds every present path. -/
theorem tree_valid (ht : IsTree t) (hf : TreeInterprets t f) (hb : (f []).rank < β) :
    Valid β (treeRaw t) := by
  have h (u : List ℕ) (hu : t u = true) : (f u).rank < β := by
    induction u with
    | nil => exact hb
    | cons k u ih =>
      have hp := ht.2 _ _ hu
      have hm := (hf u hp _).mpr ⟨k, hu, rfl⟩
      exact (ZFSet.rank_lt_of_mem hm).trans (ih hp)
  refine ⟨_, tree_interp ht hf, fun i => ?_⟩
  unfold treeValues
  split
  · exact h _ ‹_›
  · rw [ZFSet.rank_empty]
    exact lt_of_le_of_lt bot_le hb

theorem tree_valid_iff (ht : IsTree t) :
    Valid β (treeRaw t) ↔ ∃ f, TreeInterprets t f ∧ (f []).rank < β := by
  constructor
  · rintro ⟨d, hd, hb⟩
    refine ⟨fun u => d (path.symm u), ?_, hb _⟩
    intro u _ a
    rw [hd]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hp, k, hk⟩ := (tree_edge _ _ _).mp hj
      rw [Equiv.apply_symm_apply] at hk
      exact ⟨k, hk ▸ hp, by simp [← hk]⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨path.symm (k :: u), by simp [tree_edge, hk], rfl⟩
  · rintro ⟨_, hf, hb⟩
    exact tree_valid ht hf hb

abbrev MembershipTree (β : Ordinal.{0}) := {t : Tree // IsTree t ∧ Valid β (treeRaw t)}

def treeCode (a : MembershipTree β) : Code β := ⟨treeRaw a.val, a.property.2⟩

theorem treeCode_measurable (β : Ordinal.{0}) : Measurable (treeCode (β := β)) :=
  (treeRaw_measurable.comp measurable_subtype_coe).subtype_mk

theorem root_treeCode (a : MembershipTree β) (hf : TreeInterprets a.val f) :
    root (treeCode a) = f [] := by
  unfold root
  rw [interp_unique (interp (treeCode a)) (tree_interp a.property.1 hf)]
  simp [treeValues, path_zero, a.property.1.1]

end

/-! ## Measurable unfolding and exact coverage of bounded HC roots -/

section
/-- The tree of finite walks starting at vertex zero. A nonempty walk
records its last vertex at the head of the list. -/
def unravel (g : Raw) : Tree
  | [] => true
  | k :: u => unravel g u && g (u.headD 0) k

theorem unravel_measurable : Measurable unravel := by
  refine .of_eval fun u => ?_
  induction u with
  | nil => exact measurable_const
  | cons k u ih =>
    apply measurable_to_bool
    have he : Measurable fun g : Raw => g (u.headD 0) k :=
      (measurable_pi_apply k).comp (measurable_pi_apply _)
    change MeasurableSet {g : Raw | unravel g (k :: u) = true}
    simp only [unravel, Bool.and_eq_true]
    exact (ih (measurableSet_singleton true)).inter (he (measurableSet_singleton true))

theorem unravel_isTree (g : Raw) : IsTree (unravel g) :=
  ⟨rfl, fun _ _ h => (Bool.and_eq_true _ _ |>.mp h).1⟩

variable {β : Ordinal.{0}}

theorem unravel_interp (c : Code β) :
    TreeInterprets (unravel c.val) (fun u => val c (u.headD 0)) := by
  intro u hu a
  simpa [unravel, hu] using interp c (u.headD 0) a

def unravelCode (c : Code β) : MembershipTree β :=
  ⟨unravel c.val, unravel_isTree c.val,
    tree_valid (unravel_isTree c.val) (unravel_interp c) (val_lt c 0)⟩

theorem unravelCode_measurable (β : Ordinal.{0}) : Measurable (unravelCode (β := β)) :=
  (unravel_measurable.comp measurable_subtype_coe).subtype_mk

theorem root_unravelCode (c : Code β) : root (treeCode (unravelCode c)) = root c :=
  root_treeCode (unravelCode c) (unravel_interp c)

theorem tree_iff {β : Ordinal.{0}} (y : V) :
    (∃ t : MembershipTree β, root (treeCode t) = y) ↔ (tc y).Countable ∧ y.rank < β := by
  rw [← code_iff]
  constructor
  · exact fun ⟨t, ht⟩ => ⟨treeCode t, ht⟩
  · exact fun ⟨c, hc⟩ => ⟨unravelCode c, (root_unravelCode c).trans hc⟩

end

/-! ## Hereditary countability and ranks on the public HC subtype -/

section
open Set

/-- The right side unfolds the public GregoryFragment.ZFHereditaryCountable predicate. -/
theorem tc_countable_iff (y : V) :
    (tc y).Countable ↔ y.Hereditarily (fun z => (z : Set V).Countable) := by
  induction y using ZFSet.inductionOn with
  | _ y ih =>
    rw [ZFSet.hereditarily_iff]
    constructor
    · intro h
      refine ⟨h.mono fun _ hm => Relation.ReflTransGen.single hm, fun z hz => (ih z hz).mp ?_⟩
      exact h.mono fun _ h' => Relation.ReflTransGen.head hz h'
    · rintro ⟨h, hs⟩
      have hu : (⋃ z ∈ (y : Set V), tc z).Countable :=
        h.biUnion fun z hz => (ih z hz).mpr (hs z hz)
      apply (hu.insert y).mono
      intro z hz
      rcases Relation.ReflTransGen.cases_head hz with rfl | ⟨a, ha, hz⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨a, ha, hz⟩)

theorem hc_tree {β : Ordinal.{0}} (y : V) :
    (∃ t : MembershipTree β, root (treeCode t) = y) ↔
      y.Hereditarily (fun z => (z : Set V).Countable) ∧ y.rank < β := by
  rw [tree_iff, tc_countable_iff]

/-- On a membership-closed subtype, in particular the public HC subtype,
the lifted ZF rank is the well-founded rank of the restricted membership relation. -/
theorem rank_subtype {P : V → Prop} (h : ∀ a, P a → ∀ b ∈ a, P b)
    [WellFounded (fun b a : Subtype P => b.val ∈ a.val)] (a : Subtype P) :
    Ordinal.lift.{1,0} a.val.rank =
      WellFounded.rank (fun b a : Subtype P => b.val ∈ a.val) a := by
  induction a using (InvImage.wf (fun x : Subtype P => x.val.rank) wellFounded_lt).induction with
  | h a ih =>
    rw [WellFounded.rank_eq]
    apply (le_of_forall_lt _).antisymm (Ordinal.iSup_le _)
    · intro t
      rw [Ordinal.lt_lift_iff]
      rintro ⟨o, ho, rfl⟩
      obtain ⟨b, hb, he⟩ := ZFSet.lt_rank_iff.mp ho
      let z : Subtype P := ⟨b, h a a.property b hb⟩
      rw [Ordinal.lt_iSup_iff]
      refine ⟨⟨z,hb⟩, ?_⟩
      rw [← ih z (ZFSet.rank_lt_of_mem hb)]
      simpa [z] using he
    · intro b
      rw [← ih b.val (ZFSet.rank_lt_of_mem b.property)]
      simpa using ZFSet.rank_lt_of_mem b.property

end

/-! ## Occurrence shapes for arbitrary sets, including finite and empty layers -/

section
open InvariantsUniversality.Palette Set

variable {n : ℕ} {V : Type*}

def column (x : Fin n → Set V) (r : V) : Set (Fin n) := {i | r ∈ x i}

def closedShape (x : Fin n → Set V) : Family n :=
  {s | s = ∅ ∨ ∃ D : Set V, s = {i | ∀ r ∈ D, i ∈ column x r}}

theorem closedShape_source (x : Fin n → X) :
    closedShape (fun i => (x i).val) = shape x := rfl

theorem column_mem (x : Fin n → Set V) (r : V) : column x r ∈ closedShape x :=
  Or.inr ⟨{r}, by simp⟩

theorem closedShape_good {x : Fin n → Set V} (h : Function.Injective x) :
    Good (closedShape x) := by
  refine ⟨Or.inl rfl, Or.inr ⟨∅, by simp⟩, ?_, ?_⟩
  · rintro s (rfl | ⟨D, rfl⟩) t ht
    · exact Or.inl (empty_inter _)
    rcases ht with rfl | ⟨E, rfl⟩
    · exact Or.inl (inter_empty _)
    exact Or.inr ⟨D ∪ E, by ext; simp only [mem_inter_iff, mem_ofPred_eq, forall_mem_union]⟩
  · exact fun i j e => h (Set.ext fun r => e _ (column_mem x r))

theorem full_good (n : ℕ) : Good (Set.univ : Family n) := by
  refine ⟨mem_univ _, mem_univ _, fun _ _ _ _ => mem_univ _, fun i j e => ?_⟩
  exact (mem_singleton_iff.mp ((e {i} (mem_univ _)).mp (mem_singleton i))).symm

/-- A nonempty set is closed exactly when it is the intersection of the
occupied columns containing it. This only tests nonempty columns. -/
theorem mem_closedShape_iff (x : Fin n → Set V) {s : Set (Fin n)} (hs : s ≠ ∅) :
    s ∈ closedShape x ↔
      ∀ i, (∀ p : {p : Set (Fin n) // s ⊆ p},
        (∃ r, column x r = p.val) → i ∈ p.val) → i ∈ s := by
  constructor
  · rintro (h | ⟨D, rfl⟩) i hi
    · exact (hs h).elim
    exact fun r hr => hi ⟨column x r, fun _ h => h r hr⟩ ⟨r, rfl⟩
  · intro h
    refine Or.inr ⟨{r | s ⊆ column x r}, Set.ext fun i => ⟨fun hi _ hr => hr hi, ?_⟩⟩
    intro hi
    apply h i
    rintro ⟨p, hp⟩ ⟨r, e⟩
    change column x r = p at e
    subst p
    exact hi r hp

theorem closedShape_borel {T : Type*} [MeasurableSpace T] (x : T → Fin n → Set V)
    (ht : ∀ s : Set (Fin n), s ≠ ∅ → MeasurableSet {t | ∃ r, column (x t) r = s})
    (s : Set (Fin n)) : MeasurableSet {t | s ∈ closedShape (x t)} := by
  by_cases hs : s = ∅
  · simp [hs, closedShape]
  simp only [mem_closedShape_iff _ hs, ofPred_forall]
  refine .iInter fun i => MeasurableSet.imp ?_ (.const _)
  rw [ofPred_forall]
  exact .iInter fun p =>
    (ht p.val ((nonempty_iff_ne_empty.mpr hs).mono p.property).ne_empty).imp (.const _)

/-- Coding the nodes injectively on their union preserves the closed shape,
even if the larger ambient space introduces an unoccupied point. -/
theorem closedShape_image {W : Type*} (x : Fin n → Set V) {f : V → W}
    (hf : Set.InjOn f (⋃ i, x i)) :
    closedShape (fun i => f '' x i) = closedShape x := by
  have hc (r : V) (hr : r ∈ ⋃ i, x i) :
      column (fun i => f '' x i) (f r) = column x r := by
    ext i
    refine ⟨?_, fun h => ⟨r, h, rfl⟩⟩
    rintro ⟨u, hu, he⟩
    exact hf (mem_iUnion.mpr ⟨i, hu⟩) hr he ▸ hu
  ext s
  by_cases hs : s = ∅
  · simp [hs, closedShape]
  have test (p : {p : Set (Fin n) // s ⊆ p}) :
      (∃ u, column (fun i => f '' x i) u = p.val) ↔ ∃ r, column x r = p.val := by
    obtain ⟨i, hi⟩ := (nonempty_iff_ne_empty.mpr hs).mono p.property
    constructor
    · rintro ⟨u, hu⟩
      rw [← hu] at hi
      obtain ⟨r, hr, rfl⟩ := hi
      exact ⟨r, (hc r (mem_iUnion.mpr ⟨i, hr⟩)).symm.trans hu⟩
    · rintro ⟨r, hr⟩
      rw [← hr] at hi
      exact ⟨f r, (hc r (mem_iUnion.mpr ⟨i, hi⟩)).trans hr⟩
  simp only [mem_closedShape_iff _ hs, test]

end

/-! ## Stopping at the first difference, including the fallback cases -/

section
open InvariantsUniversality.Palette Set

variable {n : ℕ} {β : Ordinal.{0}}

def slice (x : Fin n → V) (ξ : Ordinal.{0}) : Fin n → Set V := fun i => layer (x i) ξ

def differing (β : Ordinal.{0}) (x : Fin n → V) : Set (Iio β) :=
  {ξ | ¬ ∀ i j, slice x ξ.val i = slice x ξ.val j}

/-- Stop at the first difference even if its slice contains repetitions. -/
noncomputable def readout (β : Ordinal.{0}) (x : Fin n → V) : Color n := by
  classical
  exact if h : (differing β x).Nonempty then
    let ξ := wellFounded_lt.min (differing β x) h
    if hi : Function.Injective (slice x ξ.val) then
      ⟨closedShape (slice x ξ.val), closedShape_good hi⟩
    else ⟨univ, full_good n⟩
  else ⟨univ, full_good n⟩

theorem readout_of_no_difference {x : Fin n → V}
    (h : ∀ ξ : Iio β, ∀ i j, slice x ξ.val i = slice x ξ.val j) :
    (readout β x).val = univ := by
  have he : ¬(differing β x).Nonempty := fun ⟨ξ, hξ⟩ => hξ (h ξ)
  simp [readout, he]

theorem readout_unary (β : Ordinal.{0}) (x : Fin 1 → V) : (readout β x).val = univ :=
  readout_of_no_difference fun ξ i j => congrArg (slice x ξ.val) (Subsingleton.elim i j)

theorem readout_first {x : Fin n → V} {ξ : Iio β}
    (hd : ¬ ∀ i j, slice x ξ.val i = slice x ξ.val j)
    (hl : ∀ η : Iio β, η < ξ → ∀ i j, slice x η.val i = slice x η.val j) :
    (readout β x).val =
      open Classical in
      if Function.Injective (slice x ξ.val) then closedShape (slice x ξ.val) else univ := by
  have he : (differing β x).Nonempty := ⟨ξ, hd⟩
  have hm : wellFounded_lt.min (differing β x) he = ξ := by
    apply le_antisymm (WellFoundedLT.min_le (show ξ ∈ differing β x from hd))
    exact le_of_not_gt fun h => (wellFounded_lt.min_mem _ he) (hl _ h)
  by_cases hi : Function.Injective (slice x ξ.val) <;> simp [readout, he, hm, hi]

theorem readout_of_first {x : Fin n → V} {ξ : Iio β}
    (hd : ¬ ∀ i j, slice x ξ.val i = slice x ξ.val j)
    (hl : ∀ η : Iio β, η < ξ → ∀ i j, slice x η.val i = slice x η.val j)
    (hi : Function.Injective (slice x ξ.val)) :
    (readout β x).val = closedShape (slice x ξ.val) := by
  rw [readout_first hd hl, ite_eq_left hi]

/-- This form applies to the first injective layer also in arity zero or one. -/
theorem readout_of_injective {x : Fin n → V} {ξ : Iio β}
    (hl : ∀ η : Iio β, η < ξ → ∀ i j, slice x η.val i = slice x η.val j)
    (hi : Function.Injective (slice x ξ.val)) :
    (readout β x).val = closedShape (slice x ξ.val) := by
  by_cases he : ∀ i j, slice x ξ.val i = slice x ξ.val j
  · have h : ∀ i j : Fin n, i = j := fun i j => hi (he i j)
    rw [readout_of_no_difference (x := x) (β := β)
      (fun η i j => congrArg (slice x η.val) (h i j))]
    symm
    apply eq_univ_of_forall
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hs⟩
    · exact (closedShape_good hi).1
    rw [show s = univ from eq_univ_of_forall fun j => h i j ▸ hs]
    exact (closedShape_good hi).2.1
  · exact readout_of_first he hl hi

theorem readout_of_repetition {x : Fin n → V} {ξ : Iio β}
    (hd : ¬ ∀ i j, slice x ξ.val i = slice x ξ.val j)
    (hl : ∀ η : Iio β, η < ξ → ∀ i j, slice x η.val i = slice x η.val j)
    (hi : ¬ Function.Injective (slice x ξ.val)) :
    (readout β x).val = univ := by
  rw [readout_first hd hl, ite_eq_right hi]

theorem mem_readout_iff (x : Fin n → V) (s : Set (Fin n)) :
    s ∈ (readout β x).val ↔
      ∀ ξ : Iio β, (¬ ∀ i j, slice x ξ.val i = slice x ξ.val j) →
        (∀ η : Iio β, η < ξ → ∀ i j, slice x η.val i = slice x η.val j) →
        Function.Injective (slice x ξ.val) → s ∈ closedShape (slice x ξ.val) := by
  constructor
  · intro h ξ hd hl hi
    rwa [readout_of_first hd hl hi] at h
  intro h
  by_cases he : (differing β x).Nonempty
  · obtain ⟨ξ, hd, hmin⟩ := wellFounded_lt.has_min _ he
    have hl : ∀ η : Iio β, η < ξ → ∀ i j, slice x η.val i = slice x η.val j :=
      fun η hη => by_contra fun hn => hmin η hn hη
    rw [readout_first (ξ := ξ) (x := x) hd hl]
    split
    · exact h ξ hd hl ‹_›
    · exact mem_univ _
  · rw [readout_of_no_difference (x := x) (β := β)
      (fun ξ => by_contra fun hd => he ⟨ξ, hd⟩)]
    exact mem_univ _

theorem readout_borel {T : Type*} [MeasurableSpace T] {β : Ordinal.{0}}
    [Countable (Set.Iio β)] {n : ℕ} (x : T → Fin n → V)
    (he : ∀ (ξ : Set.Iio β) i j, MeasurableSet {t | slice (x t) ξ.val i = slice (x t) ξ.val j})
    (hs : ∀ (ξ : Set.Iio β) (s : Set (Fin n)),
      MeasurableSet {t | s ∈ closedShape (slice (x t) ξ.val)})
    (s : Set (Fin n)) : MeasurableSet {t | s ∈ (readout β (x t)).val} := by
  have heq (ξ : Iio β) :
      MeasurableSet {t | ∀ i j, slice (x t) ξ.val i = slice (x t) ξ.val j} :=
    mAll fun i => mAll (he ξ i)
  have hinj (ξ : Iio β) : MeasurableSet {t | Function.Injective (slice (x t) ξ.val)} := by
    change MeasurableSet {t | ∀ i j, slice (x t) ξ.val i = slice (x t) ξ.val j → i = j}
    exact mAll fun i => mAll fun j => (he ξ i j).imp (.const _)
  simp only [mem_readout_iff]
  refine mAll fun ξ => MeasurableSet.imp ?_ (MeasurableSet.imp ?_ ((hinj ξ).imp (hs ξ s)))
  · exact (heq ξ).compl
  · exact mAll fun η => MeasurableSet.imp (.const _) (heq η)

end

/-! ## Matching child values at lower ranks and locating a column by a node -/

section
open Set

variable {β : Ordinal.{0}} {T : Type*} [MeasurableSpace T]

theorem edge_test {x : T → Code β} (hx : Measurable x) (i j : ℕ) :
    MeasurableSet {t | (x t).val i j = true} :=
  measurableSet_eq_fun ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
    (measurable_subtype_coe.comp hx))) measurable_const

def steps (g : Raw) : ℕ → ℕ → Prop
  | 0, j => j = 0
  | k+1, j => ∃ i, steps g k i ∧ g i j = true

theorem reaches_iff (g : Raw) (j : ℕ) : reaches g j ↔ ∃ k, steps g k j := by
  constructor
  · intro h
    unfold reaches at h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ he ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k+1, _, hk, he⟩
  · rintro ⟨k, hk⟩
    induction k generalizing j with
    | zero =>
      change j = 0 at hk
      exact hk.symm ▸ (show reaches g 0 from .refl)
    | succ k ih =>
      obtain ⟨i, h, e⟩ := hk
      exact (ih i h).tail e

theorem reach_test {x : T → Code β} (hx : Measurable x) (j : ℕ) :
    MeasurableSet {t | reaches (x t).val j} := by
  simp only [reaches_iff]
  apply mEx
  intro k
  induction k generalizing j with
  | zero => exact .const _
  | succ k ih =>
    simp only [steps]
    exact mEx fun i => (ih i).inter (edge_test hx i j)

def matchDown (ξ : Iio β) (x y : Code β) (i j : ℕ) : Prop :=
  ∀ a, x.val i a = true → ∃ b, y.val j b = true ∧
    ∃ η : Iio ξ, (val x a).rank ≤ η.val.val ∧ val x a = val y b

theorem match_iff (ξ : Iio β) (x y : Code β) (i j : ℕ) :
    matchDown ξ x y i j ↔ (val x i).rank ≤ ξ.val ∧ val x i ⊆ val y j := by
  constructor
  · intro h
    constructor
    · apply ZFSet.rank_le_iff.mpr
      intro z hz
      obtain ⟨a, ha, rfl⟩ := (interp x _ _).mp hz
      obtain ⟨_, _, η, hη, _⟩ := h a ha
      exact hη.trans_lt η.property
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := (interp x _ _).mp hz
      obtain ⟨b, hb, _, _, he⟩ := h a ha
      exact (interp y _ _).mpr ⟨b, hb, he.symm⟩
  · rintro ⟨h, hs⟩ a ha
    have hm := (interp x i _).mpr ⟨a, ha, rfl⟩
    obtain ⟨b, hb, he⟩ := (interp y _ _).mp (hs hm)
    have hr := ZFSet.rank_le_iff.mp h hm
    exact ⟨b, hb, ⟨⟨_, val_lt x a⟩, hr⟩, le_rfl, he.symm⟩

variable [Countable (Iio β)]

theorem same_bounded (ξ : Iio β) {x y : T → Code β} (hx : Measurable x) (hy : Measurable y)
    (i j : ℕ) : MeasurableSet {t | (val (x t) i).rank ≤ ξ.val ∧ val (x t) i = val (y t) j} := by
  induction ξ using WellFoundedLT.induction generalizing x y i j with
  | ind ξ ih =>
    have test {u v : T → Code β} (hu : Measurable u) (hv : Measurable v) (a b : ℕ) :
        MeasurableSet {t | matchDown ξ (u t) (v t) a b} := by
      unfold matchDown
      refine mAll fun c => (edge_test hu a c).imp (mEx fun d => ?_)
      exact (edge_test hv b d).inter (mEx fun η => ih η.val η.property hu hv c d)
    apply ((test hx hy i j).inter (test hy hx j i)).congr
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, match_iff]
    constructor
    · exact fun h => ⟨h.1.1, ZFSet.ext fun _ => ⟨fun ha => h.1.2 ha, fun ha => h.2.2 ha⟩⟩
    · rintro ⟨hr, he⟩
      rw [← he]
      exact ⟨⟨hr, fun _ h => h⟩, hr, fun _ h => h⟩

theorem equality_test {x y : T → Code β} (hx : Measurable x) (hy : Measurable y)
    (i j : ℕ) : MeasurableSet {t | val (x t) i = val (y t) j} := by
  apply (mEx fun ξ => same_bounded ξ hx hy i j).congr
  exact Set.ext fun t => ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨⟨_, val_lt (x t) i⟩, le_rfl, h⟩⟩

theorem member_test {x y : T → Code β} (hx : Measurable x) (hy : Measurable y)
    (i j : ℕ) : MeasurableSet {t | val (x t) i ∈ val (y t) j} := by
  simp only [interp (y _) j]
  exact mEx fun k => (edge_test hy j k).inter (equality_test hy hx k i)

theorem rank_test {x : T → Code β} (hx : Measurable x) (ξ : Iio β) (i : ℕ) :
    MeasurableSet {t | (val (x t) i).rank = ξ.val} := by
  have e (t) : (val (x t) i).rank = ξ.val ↔ (val (x t) i).rank ≤ ξ.val ∧
      ¬ ∃ η : Iio ξ, (val (x t) i).rank ≤ η.val.val := by
    constructor
    · exact fun h => ⟨h.le, fun ⟨η, hη⟩ => (h.ge.trans hη).not_gt η.property⟩
    · exact fun h => le_antisymm h.1 (le_of_not_gt fun l =>
        h.2 ⟨⟨⟨_, val_lt (x t) i⟩, l⟩, le_rfl⟩)
  simp only [e]
  exact ((rank_le_borel ξ i).preimage hx).inter
    (mEx fun η : Iio ξ => (rank_le_borel η.val i).preimage hx).compl

def active (c : Code β) (ξ : Iio β) (i : ℕ) :=
  reaches c.val i ∧ (val c i).rank = ξ.val

theorem active_test {x : T → Code β} (hx : Measurable x) (ξ : Iio β) (i : ℕ) :
    MeasurableSet {t | active (x t) ξ i} :=
  (reach_test hx i).inter (rank_test hx ξ i)

omit [Countable (Iio β)] in
theorem layer_iff (c : Code β) (ξ : Iio β) (a : V) :
    a ∈ layer (root c) ξ.val ↔ ∃ i, active c ξ i ∧ val c i = a := by
  constructor
  · rintro ⟨h, hr⟩
    obtain ⟨i, hi, rfl⟩ := (tc_iff _ _).mp h
    exact ⟨i, ⟨hi, hr⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(tc_iff _ _).mpr ⟨i, hi.1, rfl⟩, hi.2⟩

theorem layer_mem_test {x y : T → Code β} (hx : Measurable x) (hy : Measurable y)
    (ξ : Iio β) (i : ℕ) : MeasurableSet {t | val (x t) i ∈ layer (root (y t)) ξ.val} := by
  simp only [layer_iff]
  exact mEx fun j => (active_test hy ξ j).inter (equality_test hy hx j i)

theorem layer_eq_test {x y : T → Code β} (hx : Measurable x) (hy : Measurable y)
    (ξ : Iio β) : MeasurableSet {t | layer (root (x t)) ξ.val = layer (root (y t)) ξ.val} := by
  have sub {u v : T → Code β} (hu : Measurable u) (hv : Measurable v) :
      MeasurableSet {t | layer (root (u t)) ξ.val ⊆ layer (root (v t)) ξ.val} := by
    have e (t) : layer (root (u t)) ξ.val ⊆ layer (root (v t)) ξ.val ↔
        ∀ i, active (u t) ξ i → val (u t) i ∈ layer (root (v t)) ξ.val := by
      refine ⟨fun h i hi => h ((layer_iff _ _ _).mpr ⟨i, hi, rfl⟩), ?_⟩
      intro h a ha
      obtain ⟨i, hi, rfl⟩ := (layer_iff _ _ _).mp ha
      exact h i hi
    simp only [e]
    exact mAll fun i => (active_test hu ξ i).imp (layer_mem_test hu hv ξ i)
  simp only [Set.Subset.antisymm_iff]
  exact (sub hx hy).inter (sub hy hx)

variable {n : ℕ}

theorem nonempty_column_test {c : T → Fin n → Code β} (h : ∀ i, Measurable fun t => c t i)
    (ξ : Iio β) (s : Set (Fin n)) (hs : s ≠ ∅) :
    MeasurableSet {t | ∃ a, column (slice (fun i => root (c t i)) ξ.val) a = s} := by
  obtain ⟨i, hi⟩ := Set.nonempty_iff_ne_empty.mpr hs
  have e (t : T) : (∃ a, column (slice (fun i => root (c t i)) ξ.val) a = s) ↔
      ∃ k, ∀ j, val (c t i) k ∈ layer (root (c t j)) ξ.val ↔ j ∈ s := by
    constructor
    · rintro ⟨a, ha⟩
      have hm : a ∈ layer (root (c t i)) ξ.val := (Set.ext_iff.mp ha i).mpr hi
      obtain ⟨k, _, rfl⟩ := (layer_iff _ _ _).mp hm
      exact ⟨k, Set.ext_iff.mp ha⟩
    · exact fun ⟨k, hk⟩ => ⟨_, Set.ext hk⟩
  simp only [e]
  exact mEx fun k => mAll fun j => (layer_mem_test (h i) (h j) ξ k).iff (.const _)

open InvariantsUniversality.Palette

noncomputable def codeColor (c : Fin n → Code β) : Color n :=
  readout β (fun i => root (c i))

theorem codeColor_pointwise {c : T → Fin n → Code β} (h : ∀ i, Measurable fun t => c t i)
    (s : Set (Fin n)) : MeasurableSet {t | s ∈ (codeColor (c t)).val} := by
  exact readout_borel (β := β) (fun t i => root (c t i))
    (fun ξ i j => layer_eq_test (h i) (h j) ξ)
    (fun ξ => closedShape_borel _ (nonempty_column_test h ξ)) s

omit [Countable (Iio β)] in
theorem codeColor_invariant {a b : Fin n → Code β} (h : ∀ i, root (a i) = root (b i)) :
    codeColor a = codeColor b := congrArg (readout β) (funext h)

theorem codeColor_measurable [MeasurableSpace (Color n)] :
    Measurable (codeColor (β := β) (n := n)) := by
  apply measurable_to_countable'
  intro A
  change MeasurableSet {c : Fin n → Code β | codeColor c = A}
  simp only [Subtype.ext_iff, Set.ext_iff]
  exact mAll fun s => (codeColor_pointwise (c := id) (fun i => measurable_pi_apply i) s).iff
    (.const _)

theorem trees_borel (β : Ordinal.{0}) [Countable (Iio β)] :
    MeasurableSet {t : Tree | IsTree t ∧ Valid β (treeRaw t)} :=
  isTree_borel.inter ((valid_borel β).preimage treeRaw_measurable)

theorem tree_readout {t : T → Fin n → Tree} (hm : ∀ i, Measurable fun p => t p i)
    (ht : ∀ p i, IsTree (t p i)) (f : T → Fin n → List ℕ → V)
    (hf : ∀ p i, TreeInterprets (t p i) (f p i)) (hb : ∀ p i, (f p i []).rank < β)
    (s : Set (Fin n)) :
    MeasurableSet {p | s ∈ (readout β (fun i => f p i [])).val} := by
  let c (p : T) (i : Fin n) : MembershipTree β :=
    ⟨t p i, ht p i, tree_valid (ht p i) (hf p i) (hb p i)⟩
  have h (i) : Measurable fun p => treeCode (c p i) :=
    (treeCode_measurable β).comp (show Measurable fun p => c p i from (hm i).subtype_mk)
  apply (codeColor_pointwise (c := fun p i => treeCode (c p i)) h s).congr
  have he (p i) : root (treeCode (c p i)) = f p i [] := root_treeCode _ (hf p i)
  simp only [codeColor, he]

end

/-! ## The highest layer and the first injective layer after the unary alternatives -/

section
open Set

variable {β : Ordinal.{0}} {T : Type*}

theorem tc_rank_cases {y a : V} (h : a ∈ tc y) : a = y ∨ a.rank < y.rank := by
  change Relation.ReflTransGen _ _ _ at h
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hm ih =>
    refine Or.inr ((ZFSet.rank_lt_of_mem hm).trans_le ?_)
    rcases ih with rfl | hlt
    · exact le_rfl
    · exact hlt.le

theorem layer_top (y : V) : layer y y.rank = {y} := by
  ext a
  constructor
  · exact fun h => (tc_rank_cases h.1).resolve_right h.2.not_lt
  · rintro rfl
    exact ⟨.refl, rfl⟩

theorem layer_above {y : V} {ξ : Ordinal.{0}} (h : y.rank < ξ) : layer y ξ = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro a ⟨ha, rfl⟩
  rcases tc_rank_cases ha with rfl | hlt
  · exact lt_irrefl _ h
  · exact hlt.asymm h

/-- The larger of the two root ranks distinguishes unequal ranks.
At equal ranks the two top layers are singletons. -/
theorem root_eq_of_layers_eq {a b : Code β}
    (h : ∀ ξ : Iio β, layer (root a) ξ = layer (root b) ξ) : root a = root b := by
  have ha : layer (root a) (root a).rank = layer (root b) (root a).rank :=
    h ⟨_, val_lt a 0⟩
  have hb : layer (root a) (root b).rank = layer (root b) (root b).rank :=
    h ⟨_, val_lt b 0⟩
  rcases lt_trichotomy (root a).rank (root b).rank with lt | eq | gt
  · rw [layer_above lt, layer_top] at hb
    exact (Set.singleton_ne_empty _ hb.symm).elim
  · rw [layer_top, eq, layer_top] at ha
    exact singleton_eq_singleton_iff.mp ha
  · rw [layer_top, layer_above gt] at ha
    exact (Set.singleton_ne_empty _ ha).elim

/-- No assumption on the cardinality of the rank bound is needed.
The pool is countable by containment in a single transitive closure. -/
theorem first_injective_layer [Nonempty T] (x : T → Code β)
    (hx : Function.Injective fun t => root (x t))
    (hd : ∀ ξ : Iio β, (∀ s t, layer (root (x s)) ξ = layer (root (x t)) ξ) ∨
      Function.Injective fun t => layer (root (x t)) ξ) :
    ∃ ξ : Iio β,
      IsLeast {η : Iio β | Function.Injective fun t => layer (root (x t)) η} ξ ∧
      (∀ η : Iio β, η < ξ → ∀ s t, layer (root (x s)) η = layer (root (x t)) η) ∧
      ∃ P : Set V, P.Countable ∧
        (∀ t, P = ⋃ η < ξ.val, layer (root (x t)) η) ∧
        ∀ t, ∀ a ∈ layer (root (x t)) ξ, ∀ b ∈ a, b ∈ P := by
  obtain ⟨u⟩ := ‹Nonempty T›
  let S := {η : Iio β | Function.Injective fun t => layer (root (x t)) η}
  have ne : S.Nonempty := by
    by_contra he
    refine he ⟨⟨(root (x u)).rank, val_lt (x u) 0⟩, fun {s t} _ => hx ?_⟩
    exact root_eq_of_layers_eq fun η => ((hd η).resolve_right fun h => he ⟨η, h⟩) s t
  obtain ⟨ξ, hξ, hmin⟩ := wellFounded_lt.has_min S ne
  have low : ∀ η : Iio β, η < ξ → ∀ s t, layer (root (x s)) η = layer (root (x t)) η :=
    fun η hη => (hd η).resolve_right fun h => hmin η h hη
  refine ⟨ξ, ⟨hξ, fun η h => le_of_not_gt (hmin η h)⟩, low, ⋃ η < ξ.val, layer (root (x u)) η,
    (tc_countable (x u)).mono ?_, ?_, ?_⟩
  · exact iUnion₂_subset fun _ _ _ ha => ha.1
  · intro t
    exact iUnion₂_congr fun η hη => low ⟨η, hη.trans ξ.property⟩ hη u t
  · rintro t a ⟨ha, hr⟩ b hb
    have hlt := (ZFSet.rank_lt_of_mem hb).trans_eq hr
    refine mem_iUnion₂.mpr ⟨b.rank, hlt, ?_⟩
    rw [show layer (root (x u)) b.rank = layer (root (x t)) b.rank from
      low ⟨b.rank, hlt.trans ξ.property⟩ hlt u t]
    exact ⟨Relation.ReflTransGen.tail ha hb, rfl⟩

end

/-! ## Tests on all raw trees, independence of the bound and the selected rank -/

section
open Set

variable {β γ : Ordinal.{0}} {n : ℕ}

/-- The event on the ambient product of path-bit spaces. Invalid trees fail
the test. No measurability of the semantic interpretations is assumed. -/
def treeEvent (β : Ordinal.{0}) (s : Set (Fin n)) (p : Fin n → Tree) : Prop :=
  (∀ i, IsTree (p i)) ∧ ∃ f : Fin n → List ℕ → V,
    (∀ i, TreeInterprets (p i) (f i) ∧ (f i []).rank < β) ∧
    s ∈ (readout β (fun i => f i [])).val

theorem treeEvent_borel (β : Ordinal.{0}) [Countable (Iio β)] (s : Set (Fin n)) :
    MeasurableSet {p | treeEvent β s p} := by
  let D : Set (Fin n → Tree) := {p | ∀ i, IsTree (p i) ∧ Valid β (treeRaw (p i))}
  have hD : MeasurableSet D :=
    mAll fun i => (trees_borel β).preimage (measurable_pi_apply i)
  let a (p : D) (i : Fin n) : MembershipTree β := ⟨p.val i, p.property i⟩
  let c (p : D) (i : Fin n) := treeCode (a p i)
  have h (i) : Measurable fun p => c p i :=
    (treeCode_measurable β).comp (show Measurable fun p => a p i from
      ((measurable_pi_apply i).comp measurable_subtype_coe).subtype_mk)
  apply (hD.subtype_image (codeColor_pointwise (c := c) h s)).congr
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have e (i) := (tree_valid_iff (q.property i).1).mp (q.property i).2
    choose f hf using e
    refine ⟨fun i => (q.property i).1, f, hf, ?_⟩
    have he (i) : f i [] = root (c q i) := (root_treeCode (a q i) (hf i).1).symm
    simp only [he]
    exact hq
  · rintro ⟨hp, f, hf, hs⟩
    let q : D := ⟨p, fun i => ⟨hp i, tree_valid (hp i) (hf i).1 (hf i).2⟩⟩
    refine ⟨q, ?_, rfl⟩
    have he (i) : root (c q i) = f i [] := root_treeCode (a q i) (hf i).1
    change s ∈ (readout β (fun i => root (c q i))).val
    simpa only [he] using hs

/-- A change of the common upper bound does not change the answer. -/
theorem readout_bound (x : Fin n → V) (hb : ∀ i, (x i).rank < β)
    (hg : ∀ i, (x i).rank < γ) : readout β x = readout γ x := by
  have sub {δ ε : Ordinal.{0}} (h : ∀ i, (x i).rank < δ) :
      (readout δ x).val ⊆ (readout ε x).val := by
    intro s hs
    rw [mem_readout_iff] at hs ⊢
    intro ξ hd hl hi
    have l : ξ.val < δ := by
      by_contra! he
      apply hd
      intro i j
      exact (layer_above ((h i).trans_le he)).trans (layer_above ((h j).trans_le he)).symm
    exact hs ⟨ξ.val, l⟩ hd (fun η hη => hl ⟨η.val, lt_trans (show η.val < ξ.val from hη) ξ.property⟩ hη) hi
  exact Subtype.ext (Subset.antisymm (sub hb) (sub hg))

theorem first_difference {x : Fin n → Code β} (h : ∃ i j, root (x i) ≠ root (x j)) :
    ∃ ξ : Iio β, IsLeast (differing β (fun i => root (x i))) ξ := by
  obtain ⟨i, j, hij⟩ := h
  have hn : (differing β (fun i => root (x i))).Nonempty := by
    by_contra he
    apply hij
    apply root_eq_of_layers_eq
    intro ξ
    by_contra hh
    exact he ⟨ξ, fun ha => hh (ha i j)⟩
  obtain ⟨ξ, hξ, hl⟩ := wellFounded_lt.has_min _ hn
  exact ⟨ξ, hξ, fun _ hη => le_of_not_gt (hl _ hη)⟩

/-- The first injective layer is occupied somewhere for a nontrivial family.
An individual row can still be empty. -/
theorem some_occupied {A : Type*} [Nontrivial A] (x : A → Code β) (ξ : Iio β)
    (hi : Function.Injective fun t => layer (root (x t)) ξ) :
    ∃ t, (layer (root (x t)) ξ).Nonempty := by
  by_contra h
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  have e (t) : layer (root (x t)) ξ = ∅ :=
    not_nonempty_iff_eq_empty.mp fun hn => h ⟨t, hn⟩
  exact hab (hi ((e a).trans (e b).symm))

theorem selected_difference {A : Type*} (x : A → Code β) {ξ : Iio β}
    (hl : ∀ η : Iio β, η < ξ → ∀ s t, layer (root (x s)) η = layer (root (x t)) η)
    (hi : Function.Injective fun t => layer (root (x t)) ξ)
    (hn : 2 ≤ n) (z : Fin n ↪ A) :
    IsLeast (differing β (fun i => root (x (z i)))) ξ := by
  constructor
  · intro e
    have h : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := z.injective (hi (e _ _))
    exact Nat.zero_ne_one (congrArg Fin.val h)
  · intro η hη
    exact le_of_not_gt fun l => hη fun i j => hl η l (z i) (z j)

end

/-! ## Coding over one common lower pool with a Borel lift on presentations -/

section
open InvariantsUniversality.Palette Set
open scoped Classical

variable {β : Ordinal.{0}} {T A : Type*}

/-- A fixed roster of P with blanks. Only the indices hitting P are used. -/
noncomputable def bits (u : Code β) (P : Set V) (a : V) : C :=
  fun k => decide (val u k ∈ P ∧ val u k ∈ a)

def supported (P : Set V) : Set V := {a | ∀ b ∈ a, b ∈ P}

theorem bits_inj (u : Code β) {P : Set V} (hp : P ⊆ tc (root u)) :
    Set.InjOn (bits u P) (supported P) := by
  intro a ha b hb he
  apply ZFSet.ext
  intro z
  by_cases hz : z ∈ P
  · obtain ⟨k, _, rfl⟩ := (tc_iff u z).mp (hp hz)
    simpa [bits, hz] using congrFun he k
  · exact iff_of_false (fun h => hz (ha _ h)) (fun h => hz (hb _ h))

abbrev ListCode := ℕ → Bool × C

def listed (l : ListCode) : Set C := {r | ∃ k, (l k).1 = true ∧ (l k).2 = r}

noncomputable def nodeList (u : Code β) (P : Set V) (ξ : Iio β) (c : Code β) :
    ListCode := fun i =>
  if active c ξ i then (true, bits u P (val c i)) else (false, fun _ => false)

theorem listed_nodeList (u : Code β) (P : Set V) (ξ : Iio β) (c : Code β) :
    listed (nodeList u P ξ c) = bits u P '' layer (root c) ξ.val := by
  ext r
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases ha : active c ξ i
    · exact ⟨val c i, (layer_iff _ _ _).mpr ⟨i, ha, rfl⟩, by simp [nodeList, ha]⟩
    · simp [nodeList, ha] at hi
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (layer_iff _ _ _).mp ha
    exact ⟨i, by simp [nodeList, hi]⟩

theorem nodeList_borel [Countable (Iio β)] (u : Code β) (P : Set V) (ξ : Iio β) :
    Measurable (nodeList u P ξ) := by
  refine Measurable.of_eval fun i => Measurable.ite (active_test measurable_id ξ i)
    (measurable_const.prodMk ?_) measurable_const
  refine Measurable.of_eval fun k => measurable_to_bool ?_
  change MeasurableSet {c : Code β | decide (val u k ∈ P ∧ val u k ∈ val c i) = true}
  simp only [decide_eq_true_eq]
  exact (MeasurableSet.const _).inter
    (member_test (x := fun _ => u) measurable_const measurable_id k i)

theorem tuple_first {x : A → Code β} {ξ : Iio β}
    (hl : ∀ η : Iio β, η < ξ → ∀ s t, layer (root (x s)) η = layer (root (x t)) η)
    (hi : Function.Injective fun t => layer (root (x t)) ξ)
    {P : Set V} (hp : ∀ t, layer (root (x t)) ξ ⊆ supported P)
    {u : Code β} (hu : P ⊆ tc (root u)) {n : ℕ} (z : Fin n ↪ A) :
    (codeColor (fun i => x (z i))).val =
      closedShape (fun i => bits u P '' layer (root (x (z i))) ξ.val) := by
  have inj : Function.Injective (slice (fun i => root (x (z i))) ξ.val) :=
    hi.comp z.injective
  rw [codeColor, readout_of_injective (ξ := ξ) (fun η e i j => hl η e _ _) inj]
  exact (closedShape_image (slice (fun i => root (x (z i))) ξ.val)
    ((bits_inj u hu).mono (iUnion_subset fun i => hp (z i)))).symm

/-- The local conclusion of lines 409–414 after the unary constant-or-injective
alternatives. The lift works on any presentation of the same roots. -/
theorem first_readout [Nonempty A] [Countable (Iio β)] (x : A → Code β)
    (hx : Function.Injective fun t => root (x t))
    (hd : ∀ ξ : Iio β, (∀ s t, layer (root (x s)) ξ = layer (root (x t)) ξ) ∨
      Function.Injective fun t => layer (root (x t)) ξ) :
    ∃ ξ : Iio β,
      IsLeast {η : Iio β | Function.Injective fun t => layer (root (x t)) η} ξ ∧
      (∀ η : Iio β, η < ξ → ∀ s t, layer (root (x s)) η = layer (root (x t)) η) ∧
      ∃ P : Set V, P.Countable ∧
        (∀ t, P = ⋃ η < ξ.val, layer (root (x t)) η) ∧
        (∀ t, layer (root (x t)) ξ ⊆ supported P) ∧
        ∃ (f : V → C) (h : A → Set C) (l : Code β → ListCode),
          Set.InjOn f (supported P) ∧ Function.Injective h ∧
          (∀ t, h t = f '' layer (root (x t)) ξ.val) ∧ (∀ t, (h t).Countable) ∧
          Measurable l ∧ (∀ t c, root c = root (x t) → listed (l c) = h t) ∧
          ∀ (n : ℕ) (z : Fin n ↪ A), (codeColor (fun i => x (z i))).val =
            closedShape (fun i => h (z i)) := by
  obtain ⟨ξ, hξ, hl, P, hc, hP, hm⟩ := first_injective_layer x hx hd
  obtain ⟨a⟩ := ‹Nonempty A›
  have hu : P ⊆ tc (root (x a)) := by
    rw [hP a]
    exact iUnion₂_subset fun _ _ _ h => h.1
  have hi := bits_inj (x a) hu
  have hp (t : A) : layer (root (x t)) ξ ⊆ supported P := fun _ ht => hm t _ ht
  refine ⟨ξ, hξ, hl, P, hc, hP, hp, bits (x a) P,
    fun t => bits (x a) P '' layer (root (x t)) ξ.val, nodeList (x a) P ξ,
    hi, ?_, fun _ => rfl, ?_, nodeList_borel _ _ _, ?_, fun _ z => tuple_first hl hξ.1 hp hu z⟩
  · intro s t e
    exact hξ.1 ((hi.image_eq_image_iff (hp s) (hp t)).mp e)
  · intro t
    exact ((tc_countable (x t)).mono (fun _ h => h.1)).image _
  · intro t c he
    rw [listed_nodeList, he]

theorem lift_on_enumerations [MeasurableSpace T] {x : A → Code β} {h : A → Set C}
    {l : Code β → ListCode} (hl : Measurable l)
    (he : ∀ t c, root c = root (x t) → listed (l c) = h t)
    (e : T → A) (c : T → Code β) (hc : Measurable c)
    (hr : ∀ t, root (c t) = root (x (e t))) :
    ∃ L : T → ListCode, Measurable L ∧ ∀ t, listed (L t) = h (e t) :=
  ⟨l ∘ c, hl.comp hc, fun t => he _ _ (hr t)⟩

end

end InvariantsUniversality.Layer
