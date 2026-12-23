import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
Ordinal and measurable reduction spine for *Invariants and Universality*.
The pinned book is dcbbcc7e4412fa8bf9937f082618b28412e4bf39.
The bridge at `intro:cut` only uses the stated prefix-chain and maximum
hypotheses; the separate diagram canonization and interval-degree theorems
are not assumed as axioms.
-/

universe u v w
namespace InvariantsUniversality.Chapter1

open Set Order
noncomputable section

abbrev Relation (X : Type*) := X → X → Prop

/-- Measurable (hence Borel for the book's Borel spaces) reducibility. -/
def Reduces {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (R : Relation X) (Q : Relation Y) : Prop :=
  ∃ f : X → Y, Measurable f ∧ ∀ x y, R x y ↔ Q (f x) (f y)

theorem Reduces.trans {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {R : Relation X} {Q : Relation Y} {T : Relation Z}
    (h₁ : Reduces R Q) (h₂ : Reduces Q T) : Reduces R T := by
  obtain ⟨f, hf, hfr⟩ := h₁
  obtain ⟨g, hg, hgr⟩ := h₂
  exact ⟨g ∘ f, hg.comp hf, fun x y => (hfr x y).trans (hgr (f x) (f y))⟩

def pointClass {X : Type*} (R : Relation X) (x : X) : Set X :=
  {y | R x y}

def restrictRel {X : Type*} (R : Relation X) (A : Set X) : Relation A :=
  fun x y => R x.1 y.1

def joint {ι X : Type*} (K : ι → Relation X) (S : Set ι) : Relation X :=
  fun x y => ∀ i ∈ S, K i x y

/-- Supremum of the cuts over an arbitrary subset of observations. -/
def cut {ι : Type v} (j : ι → Ordinal.{u}) (S : Set ι) : Ordinal.{u} :=
  sSup (j '' S)

@[simp] theorem cut_empty {ι : Type v} (j : ι → Ordinal.{u}) : cut j ∅ = 0 := by
  simp [cut]

theorem cut_le_iff {ι : Type v} {j : ι → Ordinal.{u}} {a b : Ordinal.{u}}
    (hj : ∀ i, j i ≤ a) (S : Set ι) :
    cut j S ≤ b ↔ ∀ i ∈ S, j i ≤ b := by
  have hbd : BddAbove (j '' S) := by
    refine ⟨a, ?_⟩
    rintro _ ⟨i, _, rfl⟩
    exact hj i
  constructor
  · intro h i hi
    exact (le_csSup hbd (mem_image_of_mem j hi)).trans h
  · intro h
    apply csSup_le'
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi

theorem le_cut {ι : Type v} {j : ι → Ordinal.{u}} {a : Ordinal.{u}}
    (hj : ∀ i, j i ≤ a) {S : Set ι} {i : ι} (hi : i ∈ S) :
    j i ≤ cut j S :=
  (cut_le_iff hj S).1 le_rfl i hi

theorem cut_le_height {ι : Type v} {j : ι → Ordinal.{u}} {a : Ordinal.{u}}
    (hj : ∀ i, j i ≤ a) (S : Set ι) : cut j S ≤ a :=
  (cut_le_iff hj S).2 fun i _ => hj i

/-- The exact interval hypothesis of the book's first restriction lemma.
Continuity is required only at nonzero limit ordinals, and only through
the height. No continuity at successor stages is presupposed. -/
structure PrefixChain {X : Type*} (a : Ordinal.{u})
    (P : Ordinal.{u} → Relation X) : Prop where
  zero : ∀ x y, P 0 x y
  decreasing : ∀ {s t}, s ≤ t → t ≤ a → ∀ {x y}, P t x y → P s x y
  limit : ∀ {t}, IsSuccLimit t → t ≤ a → ∀ x y,
    P t x y ↔ ∀ s < t, P s x y

theorem prefix_joint {ι : Type v} {X : Type*} {a : Ordinal.{u}}
    {P : Ordinal.{u} → Relation X} (hP : PrefixChain a P)
    {j : ι → Ordinal.{u}} (hj : ∀ i, j i ≤ a) (S : Set ι) :
    joint (fun i => P (j i)) S = P (cut j S) := by
  funext x y
  apply propext
  have htop : cut j S ≤ a := cut_le_height hj S
  constructor
  · intro h
    rcases Ordinal.zero_or_succ_or_isSuccLimit (cut j S) with h0 | ⟨c, hc⟩ | hlim
    · exact h0.symm ▸ hP.zero x y
    · have hlt : c < cut j S := hc ▸ Order.lt_succ c
      obtain ⟨_, ⟨i, hi, rfl⟩, hci⟩ := exists_lt_of_lt_csSup' hlt
      have hle : cut j S ≤ j i := hc ▸ Order.succ_le_of_lt hci
      exact hP.decreasing hle (hj i) (h i hi)
    · apply (hP.limit hlim htop x y).2
      intro s hs
      obtain ⟨_, ⟨i, hi, rfl⟩, hsi⟩ := exists_lt_of_lt_csSup' hs
      exact hP.decreasing hsi.le (hj i) (h i hi)
  · intro h i hi
    exact hP.decreasing (le_cut hj hi) htop h

/-- A specified maximum of all restrictions to classes, with an actual
witnessing class for the lower direction. -/
structure ClassMaximum {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (coarse fine : Relation X) (L : Relation Y) : Prop where
  everyClass : ∀ x, Reduces (restrictRel fine (pointClass coarse x)) L
  attained : ∃ x, Reduces L (restrictRel fine (pointClass coarse x))

private theorem restrict_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P Q : Relation X} {S T : Relation Y} (f : X → Y) (hf : Measurable f)
    (hp : ∀ x y, P x y ↔ S (f x) (f y)) (hq : ∀ x y, Q x y ↔ T (f x) (f y))
    (x : X) :
    Reduces (restrictRel Q (pointClass P x)) (restrictRel T (pointClass S (f x))) := by
  let g : pointClass P x → pointClass S (f x) := fun y => ⟨f y.1, (hp x y.1).1 y.2⟩
  have hg : Measurable g := (hf.comp measurable_subtype_coe).subtype_mk
  exact ⟨g, hg, fun y z => hq y.1 z.1⟩

theorem pullback_joint {ι : Type v} {X Y : Type*} {a : Ordinal.{u}}
    {P : Ordinal.{u} → Relation X} (hP : PrefixChain a P)
    {K : ι → Relation Y} {j : ι → Ordinal.{u}} (hj : ∀ i, j i ≤ a)
    {f : X → Y} (h : ∀ i x y, K i (f x) (f y) ↔ P (j i) x y)
    (S : Set ι) (x y : X) :
    joint K S (f x) (f y) ↔ P (cut j S) x y := by
  rw [← prefix_joint hP hj S]
  exact ⟨fun hxy i hi => (h i x y).1 (hxy i hi), fun hxy i hi => (h i x y).2 (hxy i hi)⟩

/-- Book Proposition 'Restriction to a class' (intro:cut). The conjuncts
are the pullback identity, the necessary conditional bound, existence of
a class carrying the maximum tail degree, and the two prefix-family bounds.
It is stated for Borel reducibility's measurable core and does not use
symmetry or transitivity beyond what the ambient notion of class requires. -/
theorem restrictionToAClass {ι : Type v} {X Y Z W H : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] [MeasurableSpace H] {a : Ordinal.{u}}
    {P : Ordinal.{u} → Relation X} (hP : PrefixChain a P)
    {K : ι → Relation Y} {j : ι → Ordinal.{u}} (hj : ∀ i, j i ≤ a)
    {E : Relation Y} {f : X → Y} (hf : Measurable f)
    (hE : ∀ x y, P a x y ↔ E (f x) (f y))
    (hK : ∀ i x y, K i (f x) (f y) ↔ P (j i) x y)
    (S T : Set ι) (Lst : Relation Z) (Lsa : Relation W) (Q : Relation H)
    (mST : ClassMaximum (P (cut j S)) (P (cut j T)) Lst)
    (mSa : ClassMaximum (P (cut j S)) (P a) Lsa) :
    (∀ x y, joint K S (f x) (f y) ↔ P (cut j S) x y) ∧
    ((∀ y, Reduces (restrictRel (joint K T) (pointClass (joint K S) y)) Q) → Reduces Lst Q) ∧
    (∃ y, Reduces Lsa (restrictRel E (pointClass (joint K S) y))) ∧
    (Reduces Lst Q → ∀ x,
      Reduces (restrictRel (joint (fun i => P (j i)) T)
        (pointClass (joint (fun i => P (j i)) S) x)) Q) ∧
    (∀ x, Reduces (restrictRel (P a) (pointClass (joint (fun i => P (j i)) S) x)) Lsa) := by
  have hp (S : Set ι) (x y : X) : P (cut j S) x y ↔ joint K S (f x) (f y) :=
    (pullback_joint hP hj hK S x y).symm
  refine ⟨fun x y => (hp S x y).symm, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨x, hmax⟩ := mST.attained
    exact hmax.trans ((restrict_map f hf (hp S) (hp T) x).trans (h (f x)))
  · obtain ⟨x, hmax⟩ := mSa.attained
    exact ⟨f x, hmax.trans (restrict_map f hf (hp S) hE x)⟩
  · intro h x
    rw [prefix_joint hP hj S, prefix_joint hP hj T]
    exact (mST.everyClass x).trans h
  · intro x
    rw [prefix_joint hP hj S]
    exact mSa.everyClass x

/-- The book's remaining interval is ordinal subtraction, not a
commutative additive or cardinal subtraction. -/
def tail (a s : Ordinal.{u}) : Ordinal.{u} := a - s

theorem tail_antitone (a : Ordinal.{u}) : Antitone (tail a) := by
  intro s t hst
  apply Ordinal.sub_le.2
  exact (Ordinal.le_add_sub a s).trans (add_le_add_left hst (a - s))

theorem tail_add_of_le {a s : Ordinal.{u}} (hs : s ≤ a) : s + tail a s = a :=
  Ordinal.add_sub_cancel_of_le hs

theorem tail_contains_iff {a s b : Ordinal.{u}} (hs : s ≤ a) :
    b ≤ tail a s ↔ s + b ≤ a :=
  Ordinal.le_sub_of_le hs

/-- The rule conversion in (intro:arith): the tail is allowed exactly
when some allowed length is a bound on the observed endpoint. -/
theorem conditional_rule_iff {s t : Ordinal.{u}} {allowed : Ordinal.{u} → Prop}
    (hm : ∀ {r e}, r ≤ e → allowed e → allowed r) :
    allowed (tail t s) ↔ ∃ e, allowed e ∧ t ≤ s + e := by
  constructor
  · intro h
    exact ⟨tail t s, h, Ordinal.le_add_sub t s⟩
  · rintro ⟨e, he, h⟩
    exact hm (Ordinal.sub_le.2 h) he

/-- Truncation at a cap cannot enlarge an interval. -/
theorem truncate_shortens (t s a : Ordinal.{u}) :
    tail (min t a) (min s a) ≤ tail t s := by
  apply Ordinal.sub_le.2
  by_cases h : s ≤ a
  · rw [min_eq_left h]
    exact (min_le_left t a).trans (Ordinal.le_add_sub t s)
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
    exact (min_le_right t a).trans le_self_add

/-- This includes empty sets and limit suprema. -/
theorem cut_truncate {ι : Type v} {j : ι → Ordinal.{u}} {a : Ordinal.{u}}
    (hj : ∀ i, j i ≤ a) (S : Set ι) (b : Ordinal.{u}) :
    cut (fun i => min (j i) b) S = min (cut j S) b := by
  have ht (i : ι) : min (j i) b ≤ b := min_le_right _ _
  apply le_antisymm
  · apply le_min
    · exact (cut_le_iff ht S).2 fun i hi => (min_le_left _ _).trans (le_cut hj hi)
    · exact cut_le_height ht S
  · by_cases h : cut j S ≤ b
    · rw [min_eq_left h]
      apply (cut_le_iff hj S).2
      intro i hi
      simpa only [min_eq_left ((le_cut hj hi).trans h)] using le_cut ht hi
    · have hlt : b < cut j S := lt_of_not_ge h
      obtain ⟨_, ⟨i, hi, rfl⟩, hil⟩ := exists_lt_of_lt_csSup' hlt
      rw [min_eq_right hlt.le]
      simpa only [min_eq_right hil.le] using le_cut ht hi

/-- Supremum of a bounded family of ordinal-valued vectors, coordinatewise. -/
def vectorSup {ι : Type v} (F : Set (ι → Ordinal.{u})) (i : ι) : Ordinal.{u} :=
  sSup ((fun j => j i) '' F)

theorem vectorSup_le_iff {ι : Type v} {F : Set (ι → Ordinal.{u})}
    {a b : Ordinal.{u}} (hF : ∀ j ∈ F, ∀ i, j i ≤ a) (i : ι) :
    vectorSup F i ≤ b ↔ ∀ j ∈ F, j i ≤ b := by
  let f : (ι → Ordinal.{u}) → Ordinal.{u} := fun j => j i
  have hbd : BddAbove (f '' F) := by
    refine ⟨a, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    exact hF j hj i
  constructor
  · intro h j hj
    exact (le_csSup hbd (mem_image_of_mem f hj)).trans h
  · intro h
    apply csSup_le'
    rintro _ ⟨j, hj, rfl⟩
    exact h j hj

theorem cut_vectorSup_le_iff {ι : Type v} {F : Set (ι → Ordinal.{u})}
    {a b : Ordinal.{u}} (hF : ∀ j ∈ F, ∀ i, j i ≤ a) (S : Set ι) :
    cut (vectorSup F) S ≤ b ↔ ∀ j ∈ F, cut j S ≤ b := by
  have hsup (i : ι) : vectorSup F i ≤ a :=
    (vectorSup_le_iff hF i).2 fun j hj => hF j hj i
  rw [cut_le_iff hsup S]
  constructor
  · intro h j hj
    exact (cut_le_iff (hF j hj) S).2 fun i hi => (vectorSup_le_iff hF i).1 (h i hi) j hj
  · intro h i hi
    exact (vectorSup_le_iff hF i).2 fun j hj => (cut_le_iff (hF j hj) S).1 (h j hj) i hi

/-- A fixed allowed-length rule survives arbitrary bounded pointwise suprema.
The ordinal addition is monotone in its first entry; no left continuity
at a limit is used. -/
theorem closedRule_vectorSup {ι : Type v} {F : Set (ι → Ordinal.{u})}
    {a e : Ordinal.{u}} (hF : ∀ j ∈ F, ∀ i, j i ≤ a) (S T : Set ι)
    (h : ∀ j ∈ F, cut j T ≤ cut j S + e) :
    cut (vectorSup F) T ≤ cut (vectorSup F) S + e := by
  apply (cut_vectorSup_le_iff hF T).2
  intro j hj
  have hS : cut j S ≤ cut (vectorSup F) S :=
    (cut_vectorSup_le_iff hF S).1 le_rfl j hj
  exact (h j hj).trans (add_le_add_left hS e)

/-- The numerical feasible set for a collection of fixed-length rules. -/
def fixedAdmissible {ι ρ : Type*} (a : Ordinal.{u}) (S T : ρ → Set ι)
    (e : ρ → Ordinal.{u}) (j : ι → Ordinal.{u}) : Prop :=
  (∀ i, j i ≤ a) ∧ ∀ r, cut j (T r) ≤ cut j (S r) + e r

/-- The greatest admissible vector in the maximum-witness case of the book. -/
theorem greatestFixedAdmissible {ι ρ : Type*} (a : Ordinal.{u}) (S T : ρ → Set ι)
    (e : ρ → Ordinal.{u}) :
    ∃ v, fixedAdmissible a S T e v ∧
      ∀ j, fixedAdmissible a S T e j → ∀ i, j i ≤ v i := by
  let F : Set (ι → Ordinal.{u}) := {j | fixedAdmissible a S T e j}
  have hF : ∀ j ∈ F, ∀ i, j i ≤ a := fun _ hj => hj.1
  refine ⟨vectorSup F, ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact (vectorSup_le_iff hF i).2 fun j hj => hF j hj i
  · intro r
    exact closedRule_vectorSup hF (S r) (T r) fun _ hj => hj.2 r
  · intro j hj i
    exact (vectorSup_le_iff hF i).1 le_rfl j hj

/-- The minimum remaining interval and its attaining numerical cut. -/
def minResidual {ι : Type v} (ok : (ι → Ordinal.{u}) → Prop)
    (a : Ordinal.{u}) (U : Set ι) : Ordinal.{u} :=
  sInf ((fun j => tail a (cut j U)) '' {j | ok j})

theorem minResidual_attained {ι : Type v} {ok : (ι → Ordinal.{u}) → Prop}
    (hn : ∃ j, ok j) (a : Ordinal.{u}) (U : Set ι) :
    ∃ j, ok j ∧ tail a (cut j U) = minResidual ok a U := by
  have h : ((fun j => tail a (cut j U)) '' {j | ok j}).Nonempty := by
    obtain ⟨j, hj⟩ := hn
    exact ⟨_, j, hj, rfl⟩
  exact csInf_mem h

theorem minResidual_le {ι : Type v} {ok : (ι → Ordinal.{u}) → Prop}
    {j : ι → Ordinal.{u}} (hj : ok j) (a : Ordinal.{u}) (U : Set ι) :
    minResidual ok a U ≤ tail a (cut j U) :=
  csInf_le (OrderBot.bddBelow _) ⟨j, hj, rfl⟩

/-- Arithmetic content of the positive-jump threshold in
'intro:conditional', at any height and without assuming a minimizer. -/
theorem minResidual_threshold {ι : Type v} {ok : (ι → Ordinal.{u}) → Prop}
    (hn : ∃ j, ok j) {a b : Ordinal.{u}} (hbound : ∀ j, ok j → ∀ i, j i ≤ a)
    (U : Set ι) :
    b ≤ minResidual ok a U ↔ ∀ j, ok j → cut j U + b ≤ a := by
  constructor
  · intro h j hj
    exact (tail_contains_iff (cut_le_height (hbound j hj) U)).1
      (h.trans (minResidual_le hj a U))
  · intro h
    obtain ⟨j, hj, he⟩ := minResidual_attained hn a U
    rw [← he]
    exact (tail_contains_iff (cut_le_height (hbound j hj) U)).2 (h j hj)

/-- Rounding a cut down inside an additive principal block does not
change the remaining interval to any point after the block. This is
the ordinal identity used in the successor and limit steps of
the book's simultaneous-attainment induction. -/
theorem tail_round_down {b len x y : Ordinal.{u}}
    (hl : Ordinal.IsPrincipal (· + ·) len) (hbx : b + len ≤ x)
    (hby : b ≤ y) (hy : y < b + len) :
    tail x y = tail x b := by
  have hbb : b ≤ x := (show b ≤ b + len from le_self_add).trans hbx
  have hsmall : tail y b < len := (Ordinal.sub_lt_of_le hby).2 hy
  have hlarge : len ≤ tail x b := (tail_contains_iff hbb).2 hbx
  have hsum : y + tail x b = x := by
    calc
      y + tail x b = (b + tail y b) + tail x b := by rw [tail_add_of_le hby]
      _ = b + (tail y b + tail x b) := add_assoc _ _ _
      _ = b + tail x b := by rw [hl.add_eq_right_of_le hsmall hlarge]
      _ = x := tail_add_of_le hbb
  exact Ordinal.sub_eq_of_add_eq hsum

/-- Order-type collapse deleting the half-open interval [base, stop). -/
def deleteInterval (base stop x : Ordinal.{u}) : Ordinal.{u} :=
  min x base + tail x stop

theorem tail_mono_height (s : Ordinal.{u}) : Monotone (fun t => tail t s) := by
  intro x y h
  exact Ordinal.sub_le.2 (h.trans (Ordinal.le_add_sub y s))

theorem delete_mono (base stop : Ordinal.{u}) : Monotone (deleteInterval base stop) := by
  intro x y h
  exact add_le_add (min_le_min h le_rfl) (tail_mono_height stop h)

theorem delete_of_le_base {base stop x : Ordinal.{u}} (hb : base ≤ stop) (hx : x ≤ base) :
    deleteInterval base stop x = x := by
  have h : tail x stop = 0 := Ordinal.sub_eq_zero_iff_le.2 (hx.trans hb)
  simp only [deleteInterval, min_eq_left hx, h, add_zero]

theorem delete_of_between {base stop x : Ordinal.{u}} (h₁ : base ≤ x) (h₂ : x ≤ stop) :
    deleteInterval base stop x = base := by
  have h : tail x stop = 0 := Ordinal.sub_eq_zero_iff_le.2 h₂
  simp only [deleteInterval, min_eq_right h₁, h, add_zero]

theorem delete_of_stop_le {base stop x : Ordinal.{u}} (hb : base ≤ stop) (hx : stop ≤ x) :
    deleteInterval base stop x = base + tail x stop := by
  simp only [deleteInterval, min_eq_right (hb.trans hx)]

theorem delete_le_self {base stop x : Ordinal.{u}} (hb : base ≤ stop) :
    deleteInterval base stop x ≤ x := by
  rcases le_or_gt x base with h | h
  · exact (delete_of_le_base hb h).le
  rcases le_or_gt x stop with h' | h'
  · exact (delete_of_between h.le h').le.trans h.le
  rw [delete_of_stop_le hb h'.le]
  exact (add_le_add_left hb (tail x stop)).trans (tail_add_of_le h'.le).le

/-- The exact right-adjoint computation behind preservation of arbitrary cuts. -/
theorem delete_le_iff {base stop x r : Ordinal.{u}} (hb : base ≤ stop) :
    deleteInterval base stop x ≤ r ↔
      x ≤ if r < base then r else stop + tail r base := by
  by_cases hr : r < base
  · rw [ite_eq_left hr]
    rcases le_or_gt x base with hx | hx
    · rw [delete_of_le_base hb hx]
    have hbase := delete_mono base stop hx.le
    rw [delete_of_le_base hb (le_refl base)] at hbase
    exact ⟨fun h => (hr.not_ge (hbase.trans h)).elim, fun h => (hx.not_ge (h.trans hr.le)).elim⟩
  · rw [ite_eq_right hr]
    have hbr := le_of_not_gt hr
    rcases le_or_gt x stop with hx | hx
    · have hh : deleteInterval base stop stop ≤ r := by
        rw [delete_of_between hb le_rfl]
        exact hbr
      exact ⟨fun _ => hx.trans le_self_add, fun _ => (delete_mono base stop hx).trans hh⟩
    · rw [delete_of_stop_le hb hx.le]
      exact (tail_contains_iff hbr).symm.trans Ordinal.sub_le

theorem cut_deleteInterval {ι : Type v} {j : ι → Ordinal.{u}} {a base stop : Ordinal.{u}}
    (hj : ∀ i, j i ≤ a) (hb : base ≤ stop) (S : Set ι) :
    cut (fun i => deleteInterval base stop (j i)) S =
      deleteInterval base stop (cut j S) := by
  have hb' (i : ι) : deleteInterval base stop (j i) ≤ a := (delete_le_self hb).trans (hj i)
  have eqs (r : Ordinal.{u}) :
      cut (fun i => deleteInterval base stop (j i)) S ≤ r ↔
      deleteInterval base stop (cut j S) ≤ r := by
    rw [cut_le_iff hb' S, delete_le_iff hb, cut_le_iff hj S]
    exact ⟨fun h i hi => (delete_le_iff hb).1 (h i hi),
      fun h i hi => (delete_le_iff hb).2 (h i hi)⟩
  exact le_antisymm ((eqs _).2 le_rfl) ((eqs _).1 le_rfl)

theorem delete_shortens {base stop : Ordinal.{u}} (hb : base ≤ stop) (s t : Ordinal.{u}) :
    tail (deleteInterval base stop t) (deleteInterval base stop s) ≤ tail t s := by
  apply Ordinal.sub_le.2
  rcases le_or_gt t s with hst | hst
  · exact (delete_mono base stop hst).trans le_self_add
  rcases le_or_gt s base with hs | hs
  · rw [delete_of_le_base hb hs]
    exact (delete_le_self hb).trans (Ordinal.le_add_sub t s)
  rcases le_or_gt s stop with hs' | hs'
  · rw [delete_of_between hs.le hs']
    rcases le_or_gt t stop with ht | ht
    · exact (delete_mono base stop ht).trans (by
        rw [delete_of_between hb (le_refl stop)]
        exact le_self_add)
    · rw [delete_of_stop_le hb ht.le]
      exact add_le_add_right (tail_antitone t hs') _
  · rw [delete_of_stop_le hb hs'.le, delete_of_stop_le hb (hs'.trans hst).le, add_assoc]
    have he : stop + (tail s stop + tail t s) = t := by
      rw [← add_assoc, tail_add_of_le hs'.le, tail_add_of_le hst.le]
    have hcut : tail t stop = tail s stop + tail t s := Ordinal.sub_eq_of_add_eq he
    rw [hcut]

/-- Capping by deleting a proper initial part of the last principal block
fixes the height, exactly as in the book's limit-stage construction. -/
theorem delete_fixes_block_end {base stop len : Ordinal.{u}}
    (hb : base ≤ stop) (ht : stop < base + len)
    (hl : Ordinal.IsPrincipal (· + ·) len) :
    deleteInterval base stop (base + len) = base + len := by
  have hend : tail (base + len) stop = len := by
    rw [tail_round_down hl le_rfl hb ht]
    exact Ordinal.add_sub_cancel base len
  rw [delete_of_stop_le hb ht.le, hend]

/-- Numerical systems with downward closed sets of allowed interval lengths.
The class of rules need not be countable. -/
def intervalAdmissible {ι ρ : Type*} (a : Ordinal.{u}) (S T : ρ → Set ι)
    (allowed : ρ → Ordinal.{u} → Prop) (j : ι → Ordinal.{u}) : Prop :=
  (∀ i, j i ≤ a) ∧ ∀ r, allowed r (tail (cut j (T r)) (cut j (S r)))

/-- Truncation preserves every allowed interval rule. -/
theorem admissible_truncate {ι ρ : Type*} {a b : Ordinal.{u}} {S T : ρ → Set ι}
    {allowed : ρ → Ordinal.{u} → Prop} {j : ι → Ordinal.{u}}
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s)
    (hj : intervalAdmissible a S T allowed j) :
    intervalAdmissible b S T allowed (fun i => min (j i) b) := by
  refine ⟨fun _ => min_le_right _ _, ?_⟩
  intro r
  rw [cut_truncate hj.1, cut_truncate hj.1]
  exact hdown r (truncate_shortens _ _ _) (hj.2 r)

/-- The limit-stage cap from intro:attain. Any witness reaching the end of
the last principal block remains a witness after forcing a set that did
not reach the endpoint down to the block's beginning. All rules, not
just finitely many, are preserved. -/
theorem cap_last_block_preserves_reach {ι ρ : Type*} {base len : Ordinal.{u}}
    (hl : Ordinal.IsPrincipal (· + ·) len) (hlen : 0 < len)
    {S T : ρ → Set ι} {allowed : ρ → Ordinal.{u} → Prop}
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s)
    {j : ι → Ordinal.{u}} (hj : intervalAdmissible (base + len) S T allowed j)
    (U V : Set ι) (hu : cut j U = base + len) (hv : cut j V < base + len) :
    ∃ w, intervalAdmissible (base + len) S T allowed w ∧ cut w V ≤ base ∧
      cut w U = base + len := by
  let stop := max base (cut j V)
  have hb : base ≤ stop := le_max_left _ _
  have hstop : stop < base + len := by
    have hb' : base < base + len := by
      simpa only [add_zero] using add_lt_add_right hlen base
    exact max_lt hb' hv
  let w : ι → Ordinal.{u} := fun i => deleteInterval base stop (j i)
  have hw (A : Set ι) : cut w A = deleteInterval base stop (cut j A) :=
    cut_deleteInterval hj.1 hb A
  refine ⟨w, ⟨fun i => (delete_le_self hb).trans (hj.1 i), ?_⟩, ?_, ?_⟩
  · intro r
    rw [hw, hw]
    exact hdown r (delete_shortens hb _ _) (hj.2 r)
  · rw [hw]
    calc
      deleteInterval base stop (cut j V) ≤ deleteInterval base stop stop :=
        delete_mono base stop (le_max_right _ _)
      _ = base := delete_of_between hb le_rfl
  · rw [hw, hu]
    exact delete_fixes_block_end hb hstop hl

/-- The ambient kernel rules, allowing different target spaces and a
different reduction on every individual conditioning class. -/
def satisfiesKernelRules {ι ρ X : Type*} {Y : ρ → Type*} [MeasurableSpace X]
    [∀ r, MeasurableSpace (Y r)] (S T : ρ → Set ι)
    (Q : ∀ r, Relation (Y r)) (K : ι → Relation X) : Prop :=
  ∀ r x, Reduces (restrictRel (joint K (T r)) (pointClass (joint K (S r)) x)) (Q r)

/-- Conditional restrictions, factored through the exact two Chapter 4
inputs: simultaneous prefix canonization and class maxima of interval
degree. The selection of these inputs is explicit, not an axiom added to Lean. -/
theorem conditionalRestrictionsCore
    {ι ρ X X₀ : Type*} {Y : ρ → Type*} {D : Ordinal.{u} → Type*}
    [MeasurableSpace X] [MeasurableSpace X₀] [∀ r, MeasurableSpace (Y r)]
    [∀ s, MeasurableSpace (D s)]
    (a : Ordinal.{u}) (P : Ordinal.{u} → Relation X₀) (E : Relation X)
    (pfx : PrefixChain a P) (I : ∀ s, Relation (D s))
    (S T : ρ → Set ι) (Q : ∀ r, Relation (Y r))
    (Good : (ι → Relation X) → Prop)
    (canonize : ∀ K, Good K → ∃ (f : X₀ → X) (j : ι → Ordinal.{u}),
      Measurable f ∧ (∀ i, j i ≤ a) ∧
      (∀ x y, P a x y ↔ E (f x) (f y)) ∧
      (∀ i x y, K i (f x) (f y) ↔ P (j i) x y))
    (r : X → X₀) (hr : Measurable r) (rE : ∀ x y, E x y ↔ P a (r x) (r y))
    (prefixGood : ∀ j : ι → Ordinal.{u}, (∀ i, j i ≤ a) → Good (fun i x y => P (j i) (r x) (r y)))
    (maxima : ∀ s ≤ a, ∀ t ≤ a, ClassMaximum (P s) (P t) (I (tail t s)))
    (monoDegree : ∀ s t : Ordinal.{u}, s ≤ t → Reduces (I s) (I t))
    (zeroAllowed : ∀ r, Reduces (I 0) (Q r))
    (U : Set ι) :
    let ok := intervalAdmissible a S T (fun r e => Reduces (I e) (Q r))
    let b := minResidual ok a U
    (∀ K, Good K → satisfiesKernelRules S T Q K →
      ∃ x, Reduces (I b) (restrictRel E (pointClass (joint K U) x))) ∧
    (∃ K, Good K ∧ satisfiesKernelRules S T Q K ∧
      ∀ x, Reduces (restrictRel E (pointClass (joint K U) x)) (I b)) := by
  dsimp only
  let ok := intervalAdmissible a S T (fun r e => Reduces (I e) (Q r))
  have hzero (A : Set ι) : cut (fun _ : ι => (0 : Ordinal.{u})) A = 0 := by
    exact le_antisymm (cut_le_height (fun _ => le_rfl) A) zero_le
  have hne : ∃ j, ok j := by
    refine ⟨fun _ => 0, fun _ => zero_le, ?_⟩
    intro q
    change Reduces (I (tail (cut (fun _ : ι => (0 : Ordinal.{u})) (T q))
      (cut (fun _ : ι => (0 : Ordinal.{u})) (S q)))) (Q q)
    rw [hzero, hzero, tail, Ordinal.sub_self]
    exact zeroAllowed q
  constructor
  · intro K hgood hK
    obtain ⟨f, j, hf, hj, hfE, hfK⟩ := canonize K hgood
    have compare (A : Set ι) (x y : X₀) :
        P (cut j A) x y ↔ joint K A (f x) (f y) :=
      (pullback_joint pfx hj hfK A x y).symm
    have hadm : ok j := by
      refine ⟨hj, ?_⟩
      intro q
      obtain ⟨x, hmax⟩ := (maxima _ (cut_le_height hj (S q)) _
        (cut_le_height hj (T q))).attained
      exact hmax.trans ((restrict_map f hf (compare (S q)) (compare (T q)) x).trans
        (hK q (f x)))
    obtain ⟨x, hmax⟩ := (maxima _ (cut_le_height hj U) a le_rfl).attained
    exact ⟨f x, (monoDegree _ _ (minResidual_le hadm a U)).trans
      (hmax.trans (restrict_map f hf (compare U) hfE x))⟩
  · obtain ⟨j, hj, he⟩ := minResidual_attained hne a U
    let K : ι → Relation X := fun i x y => P (j i) (r x) (r y)
    have compare (A : Set ι) (x y : X) :
        joint K A x y ↔ P (cut j A) (r x) (r y) := by
      change joint (fun i => P (j i)) A (r x) (r y) ↔ _
      rw [prefix_joint pfx hj.1 A]
    refine ⟨K, prefixGood j hj.1, ?_, ?_⟩
    · intro q x
      exact (restrict_map r hr (compare (S q)) (compare (T q)) x).trans
        (((maxima _ (cut_le_height hj.1 (S q)) _
          (cut_le_height hj.1 (T q))).everyClass (r x)).trans (hj.2 q))
    · intro x
      rw [← he]
      exact (restrict_map r hr (compare U) rE x).trans
        ((maxima _ (cut_le_height hj.1 U) a le_rfl).everyClass (r x))

/-- The sharp equivalence for a target degree F is pure composition of
reductions once the lower-and-upper kernel witnesses have been found. -/
theorem forcing_from_sharp_bounds
    {ι ρ X F L : Type*} {Y : ρ → Type*} [MeasurableSpace X] [MeasurableSpace F]
    [MeasurableSpace L] [∀ r, MeasurableSpace (Y r)]
    (E : Relation X) (target : Relation F) (tailDegree : Relation L)
    (S T : ρ → Set ι) (Q : ∀ r, Relation (Y r)) (Good : (ι → Relation X) → Prop)
    (U : Set ι)
    (lower : ∀ K, Good K → satisfiesKernelRules S T Q K →
      ∃ x, Reduces tailDegree (restrictRel E (pointClass (joint K U) x)))
    (upper : ∃ K, Good K ∧ satisfiesKernelRules S T Q K ∧
      ∀ x, Reduces (restrictRel E (pointClass (joint K U) x)) tailDegree) :
    (∀ K, Good K → satisfiesKernelRules S T Q K →
      ∃ x, Reduces target (restrictRel E (pointClass (joint K U) x))) ↔
      Reduces target tailDegree := by
  constructor
  · intro h
    obtain ⟨K, hK, hK', hku⟩ := upper
    obtain ⟨x, hr⟩ := h K hK hK'
    exact hr.trans (hku x)
  · intro h K hK hK'
    obtain ⟨x, hx⟩ := lower K hK hK'
    exact ⟨x, h.trans hx⟩

/-- Descriptive analytic sets are closed under Borel preimages between
Polish presentations. This is the topology-refinement step behind
pulling back the book's analytic kernels to the canonical diagrams. -/
theorem analytic_preimage_measurable {X Y : Type*} [tx : TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [ty : TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {A : Set Y} (hA : MeasureTheory.AnalyticSet A) {f : X → Y} (hf : Measurable f) :
    MeasureTheory.AnalyticSet (f ⁻¹' A) := by
  obtain ⟨tx', htx', hfc, hp⟩ := hf.exists_continuous
  have h : @MeasureTheory.AnalyticSet X tx' (f ⁻¹' A) :=
    @MeasureTheory.AnalyticSet.preimage X Y tx' ty hp _ A hA f hfc
  have hi : @Continuous X X tx' tx id := continuous_id_of_le htx'
  simpa only [id, Set.image_id'] using
    @MeasureTheory.AnalyticSet.image_of_continuous X tx' X tx (f ⁻¹' A) h id hi

/-- Analytic equivalence kernels containing the input equivalence. -/
structure AnalyticCoarsenings {ι X : Type*} [TopologicalSpace X]
    (E : Relation X) (K : ι → Relation X) : Prop where
  analytic : ∀ i, MeasureTheory.AnalyticSet {p : X × X | K i p.1 p.2}
  equivalence : ∀ i, Equivalence (K i)
  coarser : ∀ i x y, E x y → K i x y

theorem pull_analytic_coarsenings {ι X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [PolishSpace X] [PolishSpace Z] [MeasurableSpace X] [MeasurableSpace Z]
    [BorelSpace X] [BorelSpace Z] {P : Relation X} {E : Relation Z}
    {K : ι → Relation Z} (hK : AnalyticCoarsenings E K)
    {f : X → Z} (hf : Measurable f) (hE : ∀ x y, P x y ↔ E (f x) (f y)) :
    AnalyticCoarsenings P (fun i x y => K i (f x) (f y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact analytic_preimage_measurable (hK.analytic i) (hf.prodMap hf)
  · intro i
    exact ⟨fun x => (hK.equivalence i).refl (f x), fun h => (hK.equivalence i).symm h,
      fun h h' => (hK.equivalence i).trans h h'⟩
  · intro i x y hx
    exact hK.coarser i (f x) (f y) ((hE x y).1 hx)

/-- An actual Borel prefix family, pulled back along the reverse reduction.
The semantic bounds in the sharp case therefore have Borel kernels. -/
theorem pull_prefix_borel {ι X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {a : Ordinal.{u}} {P : Ordinal.{u} → Relation Z} {j : ι → Ordinal.{u}}
    (hB : ∀ s ≤ a, MeasurableSet {p : Z × Z | P s p.1 p.2})
    (hj : ∀ i, j i ≤ a) {r : X → Z} (hr : Measurable r) (i : ι) :
    MeasurableSet {p : X × X | P (j i) (r p.1) (r p.2)} :=
  (hB (j i) (hj i)).preimage (hr.prodMap hr)

/-- Concrete bridge from analytic canonization on a diagram space to
the conditional theorem on any equivalent Polish Borel presentation.
The Borel property of the sharpness kernels is included. The only
unproved diagram-specific inputs are explicitly listed. -/
theorem conditionalRestrictionsAnalytic
    {ι ρ X X₀ : Type*} {Y : ρ → Type*} {D : Ordinal.{u} → Type*}
    [TopologicalSpace X] [TopologicalSpace X₀] [PolishSpace X] [PolishSpace X₀]
    [MeasurableSpace X] [MeasurableSpace X₀] [BorelSpace X] [BorelSpace X₀]
    [∀ r, MeasurableSpace (Y r)] [∀ s, MeasurableSpace (D s)]
    (a : Ordinal.{u}) (P : Ordinal.{u} → Relation X₀) (E : Relation X)
    (pfx : PrefixChain a P) (I : ∀ s, Relation (D s))
    (pfxEquiv : ∀ s ≤ a, Equivalence (P s))
    (pfxBorel : ∀ s ≤ a, MeasurableSet {p : X₀ × X₀ | P s p.1 p.2})
    (S T : ρ → Set ι) (Q : ∀ r, Relation (Y r))
    (canonize : ∀ K, AnalyticCoarsenings (P a) K → ∃ (g : X₀ → X₀) (j : ι → Ordinal.{u}),
      Measurable g ∧ (∀ i, j i ≤ a) ∧
      (∀ x y, P a x y ↔ P a (g x) (g y)) ∧
      (∀ i x y, K i (g x) (g y) ↔ P (j i) x y))
    (forward : Reduces (P a) E) (reverse : Reduces E (P a))
    (maxima : ∀ s ≤ a, ∀ t ≤ a, ClassMaximum (P s) (P t) (I (tail t s)))
    (monoDegree : ∀ s t : Ordinal.{u}, s ≤ t → Reduces (I s) (I t))
    (zeroAllowed : ∀ r, Reduces (I 0) (Q r))
    (U : Set ι) :
    let ok := intervalAdmissible a S T (fun r e => Reduces (I e) (Q r))
    let b := minResidual ok a U
    (∀ K, AnalyticCoarsenings E K → satisfiesKernelRules S T Q K →
      ∃ x, Reduces (I b) (restrictRel E (pointClass (joint K U) x))) ∧
    (∃ K, AnalyticCoarsenings E K ∧ (∀ i, MeasurableSet {p : X × X | K i p.1 p.2}) ∧
      satisfiesKernelRules S T Q K ∧
      ∀ x, Reduces (restrictRel E (pointClass (joint K U) x)) (I b)) := by
  obtain ⟨f, hf, hfE⟩ := forward
  obtain ⟨r, hr, hrE⟩ := reverse
  let Good (K : ι → Relation X) := AnalyticCoarsenings E K
  have hpre (j : ι → Ordinal.{u}) (hj : ∀ i, j i ≤ a) :
      Good (fun i x y => P (j i) (r x) (r y)) := by
    refine ⟨fun i => (pull_prefix_borel pfxBorel hj hr i).analyticSet, ?_, ?_⟩
    · intro i
      let eqv := pfxEquiv (j i) (hj i)
      exact ⟨fun x => eqv.refl (r x), fun h => eqv.symm h, fun h h' => eqv.trans h h'⟩
    · intro i x y hx
      exact pfx.decreasing (hj i) le_rfl ((hrE x y).1 hx)
  have hcan (K : ι → Relation X) (hK : Good K) :
      ∃ (h : X₀ → X) (j : ι → Ordinal.{u}),
        Measurable h ∧ (∀ i, j i ≤ a) ∧
        (∀ x y, P a x y ↔ E (h x) (h y)) ∧
        (∀ i x y, K i (h x) (h y) ↔ P (j i) x y) := by
    obtain ⟨g, j, hg, hj, hgE, hgK⟩ := canonize _ (pull_analytic_coarsenings hK hf hfE)
    exact ⟨f ∘ g, j, hf.comp hg, hj, fun x y => (hgE x y).trans (hfE (g x) (g y)), hgK⟩
  -- The lower direction needs precisely analytic eligibility.
  have base := conditionalRestrictionsCore a P E pfx I S T Q Good hcan
    r hr hrE hpre maxima monoDegree zeroAllowed U
  refine ⟨base.1, ?_⟩
  -- For the upper direction apply the same abstract theorem with the
  -- stronger predicate. No uniform selection of targets is assumed.
  let Good' (K : ι → Relation X) :=
    Good K ∧ ∀ i, MeasurableSet {p : X × X | K i p.1 p.2}
  have hpre' (j : ι → Ordinal.{u}) (hj : ∀ i, j i ≤ a) :
      Good' (fun i x y => P (j i) (r x) (r y)) :=
    ⟨hpre j hj, pull_prefix_borel pfxBorel hj hr⟩
  obtain ⟨K, hK, hK', hbound⟩ :=
    (conditionalRestrictionsCore a P E pfx I S T Q Good' (fun K hK => hcan K hK.1)
      r hr hrE hpre' maxima monoDegree zeroAllowed U).2
  exact ⟨K, hK.1, hK.2, hK', hbound⟩

/-- A finite list of principal blocks, indexed by its ordinal length. -/
inductive BlockTape : Ordinal.{u} → Type (u + 1)
  | zero : BlockTape 0
  | append {base : Ordinal.{u}} (old : BlockTape base) (len : Ordinal.{u})
      (positive : 0 < len) (principal : Ordinal.IsPrincipal (· + ·) len) :
      BlockTape (base + len)

def BlockTape.endpt : {a : Ordinal.{u}} → BlockTape a → Ordinal.{u} → Prop
  | _, .zero, q => q = 0
  | _, .append (base := base) old len _ _, q => q = base + len ∨ old.endpt q

theorem BlockTape.top_endpt {a : Ordinal.{u}} (B : BlockTape a) : B.endpt a := by
  cases B with
  | zero => rfl
  | append => exact Or.inl rfl

theorem BlockTape.endpt_le {a q : Ordinal.{u}} (B : BlockTape a) (h : B.endpt q) : q ≤ a := by
  induction B with
  | zero =>
    change q = 0 at h
    exact h.le
  | @append base B len hpos hp ih =>
    change q = base + len ∨ B.endpt q at h
    rcases h with h | h
    · exact h.le
    · exact (ih h).trans le_self_add

/-- Round down to an actual earlier endpoint and keep the remaining interval
to any ordinal lying on or beyond the end of these complete blocks. -/
theorem BlockTape.preceding {a x z : Ordinal.{u}} (B : BlockTape a)
    (hx : x ≤ a) (hz : a ≤ z) :
    ∃ q, B.endpt q ∧ q ≤ x ∧ tail z q = tail z x := by
  induction B with
  | zero =>
    have h : x = 0 := hx.antisymm zero_le
    subst x
    exact ⟨0, rfl, le_rfl, rfl⟩
  | @append base B len hpos hp ih =>
    by_cases hxt : x = base + len
    · exact ⟨x, Or.inl hxt, le_rfl, rfl⟩
    have hlt : x < base + len := lt_of_le_of_ne hx hxt
    rcases lt_or_ge x base with hxb | hxb
    · obtain ⟨q, hq, hqx, he⟩ := ih hxb.le (le_self_add.trans hz)
      exact ⟨q, Or.inr hq, hqx, he⟩
    · exact ⟨base, Or.inr B.top_endpt, hxb, (tail_round_down hp hz hxb hlt).symm⟩

def BlockTape.concat {a b : Ordinal.{u}} (A : BlockTape a) (B : BlockTape b) :
    BlockTape (a + b) := by
  induction B with
  | zero => simpa only [add_zero] using A
  | @append base B len positive principal ih =>
    simpa only [add_assoc] using BlockTape.append ih len positive principal

def BlockTape.repeat (len : Ordinal.{u}) (hpos : 0 < len)
    (hp : Ordinal.IsPrincipal (· + ·) len) (n : ℕ) : BlockTape (len * (n : Ordinal.{u})) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, mul_zero] using (BlockTape.zero : BlockTape (0 : Ordinal.{u}))
  | succ n ih =>
    simpa only [Nat.cast_succ, mul_add, mul_one] using BlockTape.append ih len hpos hp

/-- Every ordinal has a finite tape of positive additive principal blocks.
This version needs only ordinal division by the leading power, not
an external unformalized normal-form theorem. -/
theorem existsBlockTape (a : Ordinal.{u}) : Nonempty (BlockTape a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases hz : a = 0
    · subst a
      exact ⟨BlockTape.zero⟩
    let e := Ordinal.log Ordinal.omega0 a
    let len : Ordinal.{u} := Ordinal.omega0 ^ e
    have hp : Ordinal.IsPrincipal (· + ·) len := Ordinal.isPrincipal_add_omega0_opow e
    have hpos : 0 < len := lt_of_le_of_ne zero_le (Ordinal.opow_ne_zero e Ordinal.omega0_ne_zero).symm
    have hm : a % len < a := Ordinal.mod_opow_log_lt_self Ordinal.omega0 hz
    have hc : a / len < Ordinal.omega0 := Ordinal.div_opow_log_lt a Ordinal.one_lt_omega0
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hc
    obtain ⟨B⟩ := ih (a % len) hm
    have he : len * (n : Ordinal.{u}) + a % len = a := by
      rw [← hn, Ordinal.div_add_mod]
    exact ⟨he ▸ (BlockTape.repeat len hpos hp n).concat B⟩

theorem countable_Iio_of_card_le {a : Ordinal.{u}} (h : a.card ≤ Cardinal.aleph0) :
    Countable (Set.Iio a) := by
  have : Countable a.ToType := Cardinal.mk_le_aleph0_iff.1 (by
    rwa [Cardinal.mk_toType])
  have e := Ordinal.enum (LT.lt (α := a.ToType))
  have he := e.injective.countable
  rwa [Ordinal.type_toType] at he

theorem countable_Iio_of_le {a t : Ordinal.{u}} (ha : Countable (Set.Iio a)) (ht : t ≤ a) :
    Countable (Set.Iio t) := by
  have := ha
  let f : Set.Iio t → Set.Iio a := fun x => ⟨x.1, x.2.trans_le ht⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : Set.Iio a => z.1) h)
  exact hf.countable

theorem cofinalAbove {b t : Ordinal.{u}} (hc : Countable (Set.Iio t))
    (hl : IsSuccLimit t) (hbt : b < t) :
    ∃ f : ℕ → Ordinal.{u}, (∀ n, b < f n ∧ f n < t) ∧ ∀ x < t, ∃ n, x < f n := by
  have := hc
  have : Nonempty (Set.Iio t) := ⟨⟨b, hbt⟩⟩
  obtain ⟨s, hs⟩ := exists_surjective_nat (Set.Iio t)
  let f (n : ℕ) := Order.succ (max b (s n).1)
  refine ⟨f, ?_, ?_⟩
  · intro n
    exact ⟨(le_max_left _ _).trans_lt (Order.lt_succ _), hl.succ_lt (max_lt hbt (s n).2)⟩
  · intro x hx
    obtain ⟨n, hn⟩ := hs ⟨x, hx⟩
    have hn' : (s n).1 = x := congrArg Subtype.val hn
    exact ⟨n, hn' ▸ (le_max_right b (s n).1).trans_lt (Order.lt_succ _)⟩

theorem cut_zero {ι : Type v} (A : Set ι) :
    cut (fun _ : ι => (0 : Ordinal.{u})) A = 0 :=
  le_antisymm (cut_le_height (fun _ => le_rfl) A) zero_le

theorem cut_congr_on {ι : Type v} {j k : ι → Ordinal.{u}} {A : Set ι}
    (h : ∀ i ∈ A, j i = k i) : cut j A = cut k A := by
  have e : j '' A = k '' A := by
    ext x
    constructor <;> rintro ⟨i, hi, rfl⟩
    · exact ⟨i, hi, (h i hi).symm⟩
    · exact ⟨i, hi, h i hi⟩
  simp only [cut, e]

theorem cut_union {ι : Type v} {j : ι → Ordinal.{u}} {a : Ordinal.{u}}
    (hj : ∀ i, j i ≤ a) (A B : Set ι) :
    cut j (A ∪ B) = max (cut j A) (cut j B) := by
  apply le_antisymm
  · apply (cut_le_iff hj _).2
    intro i hi
    rcases hi with hi | hi
    · exact (le_cut hj hi).trans (le_max_left _ _)
    · exact (le_cut hj hi).trans (le_max_right _ _)
  · apply max_le
    · exact (cut_le_iff hj _).2 fun i hi => le_cut hj (Or.inl hi)
    · exact (cut_le_iff hj _).2 fun i hi => le_cut hj (Or.inr hi)

theorem cut_succ_attained {ι : Type v} {j : ι → Ordinal.{u}} {a b : Ordinal.{u}}
    (hj : ∀ i, j i ≤ a) (S : Set ι) (h : cut j S = Order.succ b) :
    ∃ i ∈ S, j i = Order.succ b := by
  have ht : b < cut j S := by rw [h]; exact Order.lt_succ _
  obtain ⟨_, ⟨i, hi, rfl⟩, hb⟩ := exists_lt_of_lt_csSup' ht
  exact ⟨i, hi, ((le_cut hj hi).trans_eq h).antisymm (Order.succ_le_of_lt hb)⟩

theorem smallChain {ι : Type*} (small : Set ι → Prop)
    (hempty : small ∅) (hunion : ∀ {A B}, small A → small B → small (A ∪ B))
    (ex : ℕ → Set ι) :
    ∃ V : ℕ → Set ι, (∀ n, small (V n)) ∧
      ∀ m, small (ex m) → ∀ n ≥ m, ex m ⊆ V n := by
  classical
  let G (n : ℕ) := if small (ex n) then ex n else ∅
  have hs (n : ℕ) : small (G n) := by
    unfold G
    split
    · assumption
    · exact hempty
  let V : ℕ → Set ι := Nat.rec (G 0) fun n A => A ∪ G (n+1)
  have vm : Monotone V := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have hGV (m : ℕ) : G m ⊆ V m := by
    cases m with
    | zero => exact Subset.rfl
    | succ m => exact Set.subset_union_right
  refine ⟨V, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact hs 0
    | succ n ih => exact hunion ih (hs (n+1))
  · intro m hm n hn
    have hG : G m = ex m := by simp only [G, ite_eq_left hm]
    rw [← hG]
    exact (hGV m).trans (vm hn)

def keepAbove {ι : Type*} (b : Ordinal.{u}) (j : ι → Ordinal.{u}) (i : ι) : Ordinal.{u} :=
  if b < j i then j i else 0

theorem keepAbove_le {ι : Type*} (b : Ordinal.{u}) (j : ι → Ordinal.{u}) (i : ι) :
    keepAbove b j i ≤ j i := by
  unfold keepAbove
  split
  · exact le_rfl
  · exact zero_le

theorem cut_keepAbove_of_le {ι : Type*} {a b : Ordinal.{u}} {j : ι → Ordinal.{u}}
    (hj : ∀ i, j i ≤ a) (U : Set ι) (h : cut j U ≤ b) :
    cut (keepAbove b j) U = 0 := by
  rw [← cut_zero U]
  apply cut_congr_on
  intro i hi
  exact ite_eq_right (not_lt_of_ge ((le_cut hj hi).trans h))

theorem cut_keepAbove_of_lt {ι : Type*} {a b : Ordinal.{u}} {j : ι → Ordinal.{u}}
    (hj : ∀ i, j i ≤ a) (U : Set ι) (h : b < cut j U) :
    cut (keepAbove b j) U = cut j U := by
  have hk i := (keepAbove_le b j i).trans (hj i)
  apply le_antisymm
  · exact (cut_le_iff hk U).2 fun i hi => (keepAbove_le b j i).trans (le_cut hj hi)
  · by_contra! hn
    obtain ⟨_, ⟨i, hi, rfl⟩, hz⟩ := exists_lt_of_lt_csSup' (max_lt h hn)
    have he : keepAbove b j i = j i := ite_eq_left ((le_max_left _ _).trans_lt hz)
    exact ((le_max_right _ _).trans_lt hz).not_ge (he ▸ le_cut hk hi)

theorem cut_mix_le_iff {ι : Type*} {a b c : Ordinal.{u}} {h : ι → Ordinal.{u}}
    {w : ℕ → ι → Ordinal.{u}} (hh : ∀ i, h i ≤ a) (hw : ∀ n i, w n i ≤ a)
    (A : Set ι) :
    cut (vectorSup (insert h (range fun n => keepAbove b (w n)))) A ≤ c ↔
    cut h A ≤ c ∧ ∀ n, cut (keepAbove b (w n)) A ≤ c := by
  have hb : ∀ j ∈ insert h (range fun n => keepAbove b (w n)), ∀ i, j i ≤ a := by
    intro j hj i
    rcases hj with rfl | ⟨n, rfl⟩
    · exact hh i
    · exact (keepAbove_le b (w n) i).trans (hw n i)
  rw [cut_vectorSup_le_iff hb A]
  constructor
  · intro hf
    exact ⟨hf h (mem_insert _ _), fun n => hf _ (mem_insert_of_mem _ (mem_range_self n))⟩
  · rintro ⟨hh', hw'⟩ j (rfl | ⟨n, rfl⟩)
    · exact hh'
    · exact hw' n

def reaches {ι ρ : Type*} (a : Ordinal.{u}) (S T : ρ → Set ι)
    (allowed : ρ → Ordinal.{u} → Prop) (q : Ordinal.{u}) (U : Set ι) : Prop :=
  ∃ j, intervalAdmissible a S T allowed j ∧ q ≤ cut j U

def coversEndpoints {ι ρ : Type*} {a : Ordinal.{u}} (B : BlockTape a) (S T : ρ → Set ι)
    (allowed : ρ → Ordinal.{u} → Prop) (j : ι → Ordinal.{u}) : Prop :=
  ∀ q U, B.endpt q → reaches a S T allowed q U → q ≤ cut j U

theorem cut_mono_vector {ι : Type v} {j k : ι → Ordinal.{u}}
    {a : Ordinal.{u}} (hj : ∀ i, j i ≤ a) (hk : ∀ i, k i ≤ a)
    (h : ∀ i, j i ≤ k i) (A : Set ι) : cut j A ≤ cut k A :=
  (cut_le_iff hj A).2 fun i hi => (h i).trans (le_cut hk hi)

theorem trunc_reaches {ι ρ : Type*} {a base q : Ordinal.{u}} {S T : ρ → Set ι}
    {allowed : ρ → Ordinal.{u} → Prop}
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s)
    {A : Set ι} (hq : q ≤ base) (h : reaches a S T allowed q A) :
    reaches base S T allowed q A := by
  obtain ⟨w, hw, hr⟩ := h
  refine ⟨fun i => min (w i) base, admissible_truncate hdown hw, ?_⟩
  rw [cut_truncate hw.1]
  exact le_min hr hq

theorem compare_earlier_cut {ι ρ : Type*} {base top x : Ordinal.{u}}
    (B : BlockTape base) {S T : ρ → Set ι} {allowed : ρ → Ordinal.{u} → Prop}
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s)
    {h w v : ι → Ordinal.{u}}
    (hh : coversEndpoints B S T allowed h) (hw : intervalAdmissible top S T allowed w)
    (A : Set ι) (hbase : base ≤ x) (hwA : cut w A ≤ base) (hvA : cut h A ≤ cut v A) :
    tail x (cut v A) ≤ tail x (cut w A) := by
  obtain ⟨q, hq, hqw, he⟩ := B.preceding hwA hbase
  have hr : reaches base S T allowed q A :=
    trunc_reaches hdown (B.endpt_le hq) ⟨w, hw, hqw⟩
  exact (tail_antitone x ((hh q A hq hr).trans hvA)).trans_eq he

/-- Extension through a successor block. Only individually eligible
coordinates are raised; the conditional rule comparisons are exact. -/
theorem attain_successor_block {ι ρ : Type*} {base : Ordinal.{u}}
    (B : BlockTape base) {S T : ρ → Set ι} {allowed : ρ → Ordinal.{u} → Prop}
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s)
    (hzero : ∀ r, allowed r 0)
    {h : ι → Ordinal.{u}} (hh : intervalAdmissible base S T allowed h)
    (hcover : coversEndpoints B S T allowed h) :
    ∃ v, intervalAdmissible (base + 1) S T allowed v ∧
      coversEndpoints (.append B 1 zero_lt_one (by simpa only [Ordinal.opow_zero] using
        (Ordinal.isPrincipal_add_omega0_opow (0 : Ordinal.{u})))) S T allowed v := by
  classical
  let top := base + 1
  have ht : base < top := by simpa only [top, ← Order.succ_eq_add_one] using Order.lt_succ base
  let eligible (i : ι) := ∃ j, intervalAdmissible top S T allowed j ∧ j i = top
  let v (i : ι) : Ordinal.{u} := if eligible i then top else h i
  have hv (i : ι) : v i ≤ top := by
    unfold v
    split
    · exact le_rfl
    · exact (hh.1 i).trans ht.le
  have hhv (i : ι) : h i ≤ v i := by
    unfold v
    split
    · exact (hh.1 i).trans ht.le
    · exact le_rfl
  have hcuts (A : Set ι) : cut h A ≤ cut v A := cut_mono_vector
    (fun i => (hh.1 i).trans ht.le) hv hhv A
  have endpoint (A : Set ι) (hr : reaches top S T allowed top A) : cut v A = top := by
    obtain ⟨w, hw, he⟩ := hr
    have e : cut w A = Order.succ base :=
      ((cut_le_height hw.1 A).antisymm he).trans (Order.succ_eq_add_one base).symm
    obtain ⟨i, hi, hwi⟩ := cut_succ_attained hw.1 A e
    have hei : eligible i := ⟨w, hw, hwi.trans (Order.succ_eq_add_one base)⟩
    exact (cut_le_height hv A).antisymm (by
      simpa only [v, ite_eq_left hei] using le_cut hv hi)
  refine ⟨v, ⟨hv, ?_⟩, ?_⟩
  · intro q
    rcases le_or_gt (cut v (T q)) base with hlow | hhigh
    · have he : cut v (T q) = cut h (T q) := by
        apply cut_congr_on
        intro i hi
        have hi' : v i ≤ base := (le_cut hv hi).trans hlow
        by_cases hel : eligible i
        · exact (ht.not_ge ((ite_eq_left hel : v i = top) ▸ hi')).elim
        · exact ite_eq_right hel
      rw [he]
      exact hdown q (tail_antitone _ (hcuts (S q))) (hh.2 q)
    · have hVtop : cut v (T q) = top := by
        have hh' := Order.succ_le_of_lt hhigh
        exact (cut_le_height hv (T q)).antisymm (by
          simpa only [top, Order.succ_eq_add_one] using hh')
      obtain ⟨i, hi, hvi⟩ := cut_succ_attained hv (T q)
        (hVtop.trans (Order.succ_eq_add_one base).symm)
      have hei : eligible i := by
        by_contra hbad
        have heq : v i = h i := ite_eq_right hbad
        have hvb : v i ≤ base := heq.symm ▸ hh.1 i
        have hvtop : v i = top := hvi.trans (Order.succ_eq_add_one base)
        exact ht.not_ge (hvtop ▸ hvb)
      obtain ⟨w, hw, hwi⟩ := hei
      have hwT : cut w (T q) = top :=
        (cut_le_height hw.1 (T q)).antisymm (hwi ▸ le_cut hw.1 hi)
      rw [hVtop]
      by_cases hws : cut w (S q) = top
      · rw [endpoint (S q) ⟨w, hw, hws.ge⟩, tail, Ordinal.sub_self]
        exact hzero q
      · have hwlow : cut w (S q) ≤ base := by
          apply Order.lt_succ_iff.1
          exact (lt_of_le_of_ne (cut_le_height hw.1 _) hws).trans_eq (Order.succ_eq_add_one base).symm
        have hcmp := compare_earlier_cut B hdown hcover hw (S q) ht.le hwlow (hcuts (S q))
        exact hdown q hcmp (hwT ▸ hw.2 q)
  · intro q A hq hr
    change q = top ∨ B.endpt q at hq
    rcases hq with rfl | hq
    · exact (endpoint A hr).ge
    · exact (hcover q A hq (trunc_reaches hdown (B.endpt_le hq) hr)).trans (hcuts A)

/-- Assemble one principal limit block. The finite-level solver 'advance'
already includes the stated new cap. This separation keeps the induction's
use of countability, empty sets, and rules with no maximum explicit. -/
theorem attain_limit_block_of_small_bank {ι ρ : Type*} {base len : Ordinal.{u}}
    (B : BlockTape base) (hlen : 0 < len) (hp : Ordinal.IsPrincipal (· + ·) len)
    (hbtop : base < base + len)
    (qseq : ℕ → Ordinal.{u}) (hseq : ∀ n, base < qseq n ∧ qseq n < base + len)
    (hcof : ∀ x < base + len, ∃ n, x < qseq n)
    {S T : ρ → Set ι} {allowed : ρ → Ordinal.{u} → Prop}
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s)
    (V : ℕ → Set ι)
    (hV : ∀ n j, intervalAdmissible (base + len) S T allowed j →
      cut j (V n) < base + len)
    (hex : ∀ r, (¬ ∃ e, allowed r e ∧ ∀ d, allowed r d → d ≤ e) →
      (∀ j, intervalAdmissible (base + len) S T allowed j →
        cut j (T r) < base + len) →
      ∃ m, ∀ n, m ≤ n → T r ⊆ V n)
    {h : ι → Ordinal.{u}} (hh : intervalAdmissible base S T allowed h)
    (hcover : coversEndpoints B S T allowed h)
    (advance : ∀ V, (∀ j, intervalAdmissible (base + len) S T allowed j →
      cut j V < base + len) → ∀ n, ∃ w, intervalAdmissible (qseq n) S T allowed w ∧
      cut w V ≤ base ∧
      ∀ U, reaches (base + len) S T allowed (base + len) U → cut w U = qseq n) :
    ∃ v, intervalAdmissible (base + len) S T allowed v ∧
      coversEndpoints (.append B len hlen hp) S T allowed v := by
  classical
  let top := base + len
  let small (A : Set ι) := ∀ j, intervalAdmissible top S T allowed j → cut j A < top
  have e (n : ℕ) := advance (V n) (hV n) n
  choose w hw hcap hreach using e
  have hwTop (n : ℕ) : intervalAdmissible top S T allowed (w n) :=
    ⟨fun i => ((hw n).1 i).trans (hseq n).2.le, (hw n).2⟩
  have hhTop (i : ι) := (hh.1 i).trans hbtop.le
  let bank := insert h (range fun n => keepAbove base (w n))
  let v := vectorSup bank
  have hbank : ∀ j ∈ bank, ∀ i, j i ≤ top := by
    intro j hj i
    rcases hj with rfl | ⟨n, rfl⟩
    · exact hhTop i
    · exact (keepAbove_le base (w n) i).trans ((hwTop n).1 i)
  have hv (i : ι) : v i ≤ top := (vectorSup_le_iff hbank i).2 fun _ hj => hbank _ hj i
  have mix (A : Set ι) (c : Ordinal.{u}) :
      cut v A ≤ c ↔ cut h A ≤ c ∧ ∀ n, cut (keepAbove base (w n)) A ≤ c :=
    cut_mix_le_iff hhTop (fun n => (hwTop n).1) A
  have head_le (A : Set ι) : cut h A ≤ cut v A := (mix A _).1 le_rfl |>.1
  have contribution {n : ℕ} {A : Set ι} (hA : base < cut (w n) A) :
      cut (w n) A ≤ cut v A := by
    have e := (mix A (cut v A)).1 le_rfl |>.2 n
    rwa [cut_keepAbove_of_lt (hwTop n).1 A hA] at e
  have endpoint (A : Set ι) (hA : reaches top S T allowed top A) : cut v A = top := by
    apply (cut_le_height hv A).antisymm
    by_contra! hlt
    obtain ⟨n, hn⟩ := hcof _ hlt
    have hz : cut (w n) A = qseq n := hreach n A hA
    have hi : base < cut (w n) A := hz.symm ▸ (hseq n).1
    exact hn.not_ge (hz ▸ contribution hi)
  refine ⟨v, ⟨hv, ?_⟩, ?_⟩
  · intro r
    by_cases hlow : cut v (T r) ≤ base
    · have eq : cut v (T r) = cut h (T r) := by
        apply le_antisymm _ (head_le (T r))
        apply (mix (T r) _).2
        refine ⟨le_rfl, ?_⟩
        intro n
        have hl : cut (w n) (T r) ≤ base := by
          by_contra! hh
          exact hh.not_ge ((contribution hh).trans hlow)
        rw [cut_keepAbove_of_le (hwTop n).1 _ hl]
        exact zero_le
      rw [eq]
      exact hdown r (tail_antitone _ (head_le (S r))) (hh.2 r)
    have hsome : ∃ n, base < cut (w n) (T r) := by
      by_contra! hno
      apply hlow
      exact (mix (T r) base).2 ⟨cut_le_height hh.1 _, fun n => by
        rw [cut_keepAbove_of_le (hwTop n).1 _ (hno n)]
        exact zero_le⟩
    obtain ⟨n₀, hn₀⟩ := hsome
    have allowed_at (n : ℕ) (hT : base < cut (w n) (T r)) :
        allowed r (tail (cut (w n) (T r)) (cut v (S r))) := by
      apply hdown r _ ((hw n).2 r)
      rcases le_or_gt (cut (w n) (S r)) base with hS | hS
      · exact compare_earlier_cut B hdown hcover (hwTop n) (S r)
          hT.le hS (head_le (S r))
      · exact tail_antitone _ (contribution hS)
    by_cases hm : ∃ e, allowed r e ∧ ∀ d, allowed r d → d ≤ e
    · obtain ⟨e, he, hmax⟩ := hm
      apply hdown r (Ordinal.sub_le.2 _) he
      have hbnd (n : ℕ) (hn : base < cut (w n) (T r)) :
          cut (w n) (T r) ≤ cut v (S r) + e :=
        Ordinal.sub_le.1 (hmax _ (allowed_at n hn))
      apply (mix (T r) _).2
      refine ⟨(cut_le_height hh.1 _).trans (hn₀.le.trans (hbnd n₀ hn₀)), ?_⟩
      intro n
      rcases le_or_gt (cut (w n) (T r)) base with hn | hn
      · rw [cut_keepAbove_of_le (hwTop n).1 _ hn]
        exact zero_le
      · rw [cut_keepAbove_of_lt (hwTop n).1 _ hn]
        exact hbnd n hn
    by_cases hsmall : small (T r)
    · obtain ⟨m, hsub⟩ := hex r hm hsmall
      have hlate (n : ℕ) (hn : m ≤ n) : cut (w n) (T r) ≤ base := by
        have hs : T r ⊆ V n := hsub n hn
        apply (cut_le_iff (hwTop n).1 _).2
        intro i hi
        exact (le_cut (hwTop n).1 (hs hi)).trans (hcap n)
      have hnlt : n₀ < m := lt_of_not_ge fun hn => hn₀.not_ge (hlate n₀ hn)
      let F := (Finset.range m).image fun n => cut (w n) (T r)
      have hF : F.Nonempty :=
        ⟨_, Finset.mem_image.2 ⟨n₀, Finset.mem_range.2 hnlt, rfl⟩⟩
      obtain ⟨n₁, hn₁, hnEq⟩ := Finset.mem_image.1 (F.max'_mem hF)
      have bound (n : ℕ) (hn : base < cut (w n) (T r)) :
          cut (w n) (T r) ≤ cut (w n₁) (T r) := by
        have hlt : n < m := lt_of_not_ge fun ht => hn.not_ge (hlate n ht)
        have hmem : cut (w n) (T r) ∈ F :=
          Finset.mem_image.2 ⟨n, Finset.mem_range.2 hlt, rfl⟩
        exact (F.le_max' _ hmem).trans_eq hnEq.symm
      have hn₁' : base < cut (w n₁) (T r) := hn₀.trans_le (bound n₀ hn₀)
      have eq : cut v (T r) = cut (w n₁) (T r) := by
        apply le_antisymm _ (contribution hn₁')
        apply (mix (T r) _).2
        refine ⟨(cut_le_height hh.1 _).trans hn₁'.le, ?_⟩
        intro n
        rcases le_or_gt (cut (w n) (T r)) base with hn | hn
        · rw [cut_keepAbove_of_le (hwTop n).1 _ hn]
          exact zero_le
        · rw [cut_keepAbove_of_lt (hwTop n).1 _ hn]
          exact bound n hn
      rw [eq]
      exact allowed_at n₁ hn₁'
    · have reachT : reaches top S T allowed top (T r) := by
        by_contra nh
        exact hsmall fun j hj => lt_of_not_ge fun hT => nh ⟨j, hj, hT⟩
      rw [endpoint (T r) reachT]
      obtain ⟨w', hw', hT⟩ := reachT
      have eqT : cut w' (T r) = top := (cut_le_height hw'.1 _).antisymm hT
      obtain ⟨p, hpe, hps, htail⟩ :=
        (B.append len hlen hp).preceding (cut_le_height hw'.1 (S r)) le_rfl
      have hpV : p ≤ cut v (S r) := by
        change p = top ∨ B.endpt p at hpe
        rcases hpe with rfl | hpe
        · exact (endpoint (S r) ⟨w', hw', hps⟩).ge
        · exact (hcover p (S r) hpe
            (trunc_reaches hdown (B.endpt_le hpe) ⟨w', hw', hps⟩)).trans (head_le _)
      have hr' := hw'.2 r
      rw [eqT] at hr'
      exact hdown r ((tail_antitone top hpV).trans_eq htail) hr'
  · intro p A hpe hr
    change p = top ∨ B.endpt p at hpe
    rcases hpe with rfl | hpe
    · exact (endpoint A hr).ge
    · exact (hcover p A hpe (trunc_reaches hdown (B.endpt_le hpe) hr)).trans (head_le A)

theorem attain_limit_block {ι ρ : Type*} {base len : Ordinal.{u}}
    (B : BlockTape base) (hlen : 0 < len) (hp : Ordinal.IsPrincipal (· + ·) len)
    (hbtop : base < base + len)
    (qseq : ℕ → Ordinal.{u}) (hseq : ∀ n, base < qseq n ∧ qseq n < base + len)
    (hcof : ∀ x < base + len, ∃ n, x < qseq n)
    {S T : ρ → Set ι} {allowed : ρ → Ordinal.{u} → Prop}
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s)
    (exceptions : ℕ → Set ι)
    (hex : ∀ r, (¬ ∃ e, allowed r e ∧ ∀ d, allowed r d → d ≤ e) →
      ∃ n, T r = exceptions n)
    {h : ι → Ordinal.{u}} (hh : intervalAdmissible base S T allowed h)
    (hcover : coversEndpoints B S T allowed h)
    (advance : ∀ V, (∀ j, intervalAdmissible (base + len) S T allowed j →
      cut j V < base + len) → ∀ n, ∃ w, intervalAdmissible (qseq n) S T allowed w ∧
      cut w V ≤ base ∧
      ∀ U, reaches (base + len) S T allowed (base + len) U → cut w U = qseq n) :
    ∃ v, intervalAdmissible (base + len) S T allowed v ∧
      coversEndpoints (.append B len hlen hp) S T allowed v := by
  let top := base + len
  let small (A : Set ι) := ∀ j, intervalAdmissible top S T allowed j → cut j A < top
  have hempty : small ∅ := by
    intro j _
    rw [cut_empty]
    exact zero_le.trans_lt hbtop
  have h_union {A C} (ha : small A) (hc : small C) : small (A ∪ C) := by
    intro j hj
    rw [cut_union hj.1]
    exact max_lt (ha j hj) (hc j hj)
  obtain ⟨V, hV, hChain⟩ := smallChain small hempty h_union exceptions
  refine attain_limit_block_of_small_bank B hlen hp hbtop qseq hseq hcof hdown
    V hV (fun r hr hs => ?_) hh hcover advance
  obtain ⟨m, he⟩ := hex r hr
  exact ⟨m, fun n hn => he ▸ hChain m (he ▸ hs) n hn⟩

def capSources {ι ρ : Type*} (S : ρ → Set ι) : ρ ⊕ Unit → Set ι :=
  Sum.elim S (fun _ => ∅)

def capTargets {ι ρ : Type*} (T : ρ → Set ι) (V : Set ι) : ρ ⊕ Unit → Set ι :=
  Sum.elim T (fun _ => V)

def capLengths {ρ : Type*} (allowed : ρ → Ordinal.{u} → Prop) (b : Ordinal.{u}) :
    ρ ⊕ Unit → Ordinal.{u} → Prop :=
  Sum.elim allowed (fun _ e => e ≤ b)

theorem cap_system_iff {ι ρ : Type*} {a b : Ordinal.{u}} {S T : ρ → Set ι}
    {allowed : ρ → Ordinal.{u} → Prop} {j : ι → Ordinal.{u}} (V : Set ι) :
    intervalAdmissible a (capSources S) (capTargets T V) (capLengths allowed b) j ↔
      intervalAdmissible a S T allowed j ∧ cut j V ≤ b := by
  constructor
  · intro h
    have hc := h.2 (Sum.inr ())
    change tail (cut j V) (cut j ∅) ≤ b at hc
    simpa only [cut_empty, tail, Ordinal.sub_zero] using
      (show intervalAdmissible a S T allowed j ∧ tail (cut j V) (cut j ∅) ≤ b from
        ⟨⟨h.1, fun r => h.2 (Sum.inl r)⟩, hc⟩)
  · rintro ⟨hj, hc⟩
    refine ⟨hj.1, ?_⟩
    rintro (r | _)
    · exact hj.2 r
    · change tail (cut j V) (cut j ∅) ≤ b
      simpa only [cut_empty, tail, Ordinal.sub_zero] using hc

/-- The complete endpoint induction underlying Theorem 1.4.1. The rule
index can be arbitrarily large, and only the observed sets of rules
without a maximum are listed. Capped systems enter the same induction. -/
theorem attainEveryEndpoint {ι : Type v} (a : Ordinal.{u}) :
    Countable (Set.Iio a) → ∀ (ρ : Type w) (S T : ρ → Set ι)
      (allowed : ρ → Ordinal.{u} → Prop),
    (∀ r {s t}, s ≤ t → allowed r t → allowed r s) → (∀ r, allowed r 0) →
    ∀ (exceptions : ℕ → Set ι),
    (∀ r, (¬ ∃ e, allowed r e ∧ ∀ d, allowed r d → d ≤ e) →
      ∃ n, T r = exceptions n) →
    ∀ (B : BlockTape a), ∃ v, intervalAdmissible a S T allowed v ∧
      coversEndpoints B S T allowed v := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro hcount ρ S T allowed hdown hzero exceptions hex B
    cases B with
    | zero =>
      refine ⟨fun _ => 0, ⟨fun _ => le_rfl, ?_⟩, ?_⟩
      · intro r
        simp only [cut_zero, tail, Ordinal.sub_self]
        exact hzero r
      · intro q A hq _
        change q = 0 at hq
        simp only [hq, zero_le]
    | @append base B len hlen hp =>
      have hbt : base < base + len := by
        simpa only [add_zero] using add_lt_add_right hlen base
      obtain ⟨h, hh, hcover⟩ := ih base hbt (countable_Iio_of_le hcount hbt.le)
        ρ S T allowed hdown hzero exceptions hex B
      by_cases hone : len = 1
      · subst len
        exact attain_successor_block B hdown hzero hh hcover
      have hone' : 1 ≤ len := by
        simpa only [Order.succ_eq_add_one, zero_add] using Order.succ_le_of_lt hlen
      have hl : IsSuccLimit (base + len) := Ordinal.isSuccLimit_add base
        (Ordinal.isSuccLimit_of_isPrincipal_add (lt_of_le_of_ne hone' (fun h => hone h.symm)) hp)
      obtain ⟨qs, hqs, hcof⟩ := cofinalAbove hcount hl hbt
      apply attain_limit_block B hlen hp hbt qs hqs hcof hdown exceptions hex hh hcover
      intro V hsmall n
      let S' := capSources S
      let T' := capTargets T V
      let allowed' := capLengths allowed base
      have hd' (r : ρ ⊕ Unit) {s t} (hst : s ≤ t) (ht : allowed' r t) : allowed' r s := by
        cases r with
        | inl r => exact hdown r hst ht
        | inr r => exact hst.trans ht
      have hz' (r : ρ ⊕ Unit) : allowed' r 0 := by
        cases r with
        | inl r => exact hzero r
        | inr r => exact zero_le
      have hx' (r : ρ ⊕ Unit) (ha : ¬ ∃ e, allowed' r e ∧ ∀ d, allowed' r d → d ≤ e) :
          ∃ n, T' r = exceptions n := by
        cases r with
        | inl r => exact hex r ha
        | inr r => exact (ha ⟨base, le_rfl, fun _ h => h⟩).elim
      obtain ⟨C⟩ := existsBlockTape (qs n)
      obtain ⟨w, hw, hcw⟩ := ih _ (hqs n).2 (countable_Iio_of_le hcount (hqs n).2.le)
        (ρ ⊕ Unit) S' T' allowed' hd' hz' exceptions hx' C
      obtain ⟨hwbase, hwcap⟩ := (cap_system_iff V).1 hw
      refine ⟨w, hwbase, hwcap, ?_⟩
      intro U hr
      obtain ⟨j, hj, hjU⟩ := hr
      have hjU' := (cut_le_height hj.1 U).antisymm hjU
      obtain ⟨j', hj', hj'V, hj'U⟩ :=
        cap_last_block_preserves_reach hp hlen hdown hj U V hjU' (hsmall j hj)
      have ha' : intervalAdmissible (base + len) S' T' allowed' j' :=
        (cap_system_iff V).2 ⟨hj', hj'V⟩
      have hr' : reaches (base + len) S' T' allowed' (qs n) U :=
        ⟨j', ha', (hqs n).2.le.trans_eq hj'U.symm⟩
      have hre : reaches (qs n) S' T' allowed' (qs n) U := trunc_reaches hd' le_rfl hr'
      exact (cut_le_height hwbase.1 U).antisymm (hcw _ U C.top_endpt hre)

/-- The complete ordinal assertion of Theorem 1.4.1, with no hypotheses
of forcing, regularity or determinacy. Cardinal countability is precisely
the countable-height assumption in the book. -/
theorem simultaneousAttainmentOrdinal {ι : Type v} {ρ : Type w} (a : Ordinal.{u})
    (hac : a.card ≤ Cardinal.aleph0) (S T : ρ → Set ι) (allowed : ρ → Ordinal.{u} → Prop)
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s) (hzero : ∀ r, allowed r 0)
    (exceptions : ℕ → Set ι)
    (hex : ∀ r, (¬ ∃ e, allowed r e ∧ ∀ d, allowed r d → d ≤ e) →
      ∃ n, T r = exceptions n) :
    ∃ v, intervalAdmissible a S T allowed v ∧ ∀ U,
      tail a (cut v U) = minResidual (intervalAdmissible a S T allowed) a U := by
  obtain ⟨B⟩ := existsBlockTape a
  obtain ⟨v, hv, hc⟩ := attainEveryEndpoint (ι := ι) a (countable_Iio_of_card_le hac)
    ρ S T allowed hdown hzero exceptions hex B
  refine ⟨v, hv, ?_⟩
  intro U
  obtain ⟨w, hw, hwe⟩ := minResidual_attained ⟨v, hv⟩ a U
  apply le_antisymm _ (minResidual_le hv a U)
  obtain ⟨q, hq, hqw, he⟩ := B.preceding (cut_le_height hw.1 U) le_rfl
  have hqv := hc q U hq ⟨w, hw, hqw⟩
  exact (tail_antitone a hqv).trans_eq (he.trans hwe)

def noMaxTargets {ι ρ : Type*} (T : ρ → Set ι) (allowed : ρ → Ordinal.{u} → Prop) :
    Set (Set ι) :=
  {A | ∃ r, (¬ ∃ e, allowed r e ∧ ∀ d, allowed r d → d ≤ e) ∧ T r = A}

/-- The exact countability premise of Theorem 1.4.1: only the different
observed sets of rules without a maximum need be countable. -/
theorem simultaneousAttainmentOfCountableTargets {ι : Type v} {ρ : Type w}
    (a : Ordinal.{u}) (hac : a.card ≤ Cardinal.aleph0) (S T : ρ → Set ι)
    (allowed : ρ → Ordinal.{u} → Prop)
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s)
    (hzero : ∀ r, allowed r 0) (hcount : (noMaxTargets T allowed).Countable) :
    ∃ v, intervalAdmissible a S T allowed v ∧ ∀ U,
      tail a (cut v U) = minResidual (intervalAdmissible a S T allowed) a U := by
  apply simultaneousAttainmentOrdinal a hac S T allowed hdown hzero
    (Set.enumerateCountable hcount ∅)
  intro r hr
  obtain ⟨n, hn⟩ := Set.subset_range_enumerate hcount ∅ (show T r ∈ noMaxTargets T allowed from
    ⟨r, hr, rfl⟩)
  exact ⟨n, hn.symm⟩

/-- The Borel-kernel consequence of Theorem 1.4.1. This invokes the
explicit interval-degree class maxima and uses the same, single
Borel family for all subsets U, not a family chosen after U. -/
theorem simultaneousBorelUpperBounds
    {ι : Type v} {ρ : Type w} {X X₀ : Type*} {Y : ρ → Type*} {D : Ordinal.{u} → Type*}
    [MeasurableSpace X] [MeasurableSpace X₀] [∀ r, MeasurableSpace (Y r)]
    [∀ s, MeasurableSpace (D s)]
    (a : Ordinal.{u}) (hac : a.card ≤ Cardinal.aleph0)
    (P : Ordinal.{u} → Relation X₀) (E : Relation X) (pfx : PrefixChain a P)
    (pfxEquiv : ∀ s ≤ a, Equivalence (P s))
    (pfxBorel : ∀ s ≤ a, MeasurableSet {p : X₀ × X₀ | P s p.1 p.2})
    (I : ∀ s, Relation (D s)) (S T : ρ → Set ι) (Q : ∀ r, Relation (Y r))
    (allowed : ρ → Ordinal.{u} → Prop)
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s)
    (hzero : ∀ r, allowed r 0) (hcount : (noMaxTargets T allowed).Countable)
    (hRule : ∀ r e, e ≤ a → (allowed r e ↔ Reduces (I e) (Q r)))
    (hback : Reduces E (P a))
    (maxima : ∀ s ≤ a, ∀ t ≤ a, ClassMaximum (P s) (P t) (I (tail t s))) :
    ∃ K : ι → Relation X,
      (∀ i, Equivalence (K i) ∧ (∀ x y, E x y → K i x y) ∧
        MeasurableSet {p : X × X | K i p.1 p.2}) ∧ satisfiesKernelRules S T Q K ∧
      ∀ U x, Reduces (restrictRel E (pointClass (joint K U) x))
        (I (minResidual (intervalAdmissible a S T allowed) a U)) := by
  obtain ⟨v, hv, hvD⟩ := simultaneousAttainmentOfCountableTargets a hac S T allowed
    hdown hzero hcount
  obtain ⟨r, hr, hback⟩ := hback
  let K : ι → Relation X := fun i x y => P (v i) (r x) (r y)
  have compare (A : Set ι) (x y : X) :
      joint K A x y ↔ P (cut v A) (r x) (r y) := by
    change joint (fun i => P (v i)) A (r x) (r y) ↔ _
    rw [prefix_joint pfx hv.1 A]
  refine ⟨K, ?_, ?_, ?_⟩
  · intro i
    have he := pfxEquiv (v i) (hv.1 i)
    exact ⟨⟨fun x => he.refl (r x), fun h => he.symm h, fun h h' => he.trans h h'⟩,
      fun x y h => pfx.decreasing (hv.1 i) le_rfl ((hback x y).1 h),
      pull_prefix_borel pfxBorel hv.1 hr i⟩
  · intro q x
    have he : tail (cut v (T q)) (cut v (S q)) ≤ a :=
      (Ordinal.sub_le_self _ _).trans (cut_le_height hv.1 _)
    exact (restrict_map r hr (compare (S q)) (compare (T q)) x).trans
      (((maxima _ (cut_le_height hv.1 (S q)) _
        (cut_le_height hv.1 (T q))).everyClass (r x)).trans ((hRule q _ he).1 (hv.2 q)))
  · intro U x
    rw [← hvD U]
    exact (restrict_map r hr (compare U) hback x).trans
      ((maxima _ (cut_le_height hv.1 U) a le_rfl).everyClass (r x))

/-- A positive position at which the remaining ordinal length genuinely
drops, as opposed to a point inside a whole block. -/
def StrictEndpoint (a t : Ordinal.{u}) : Prop :=
  0 < t ∧ t ≤ a ∧ ∀ s < t, tail a t < tail a s

theorem extremal_reaches_strict {ι ρ : Type*} {a : Ordinal.{u}} {S T : ρ → Set ι}
    {allowed : ρ → Ordinal.{u} → Prop} {v : ι → Ordinal.{u}}
    (hv : ∀ U, tail a (cut v U) = minResidual (intervalAdmissible a S T allowed) a U)
    {t : Ordinal.{u}} (ht : StrictEndpoint a t) (U : Set ι)
    (h : reaches a S T allowed t U) : t ≤ cut v U := by
  obtain ⟨w, hw, hwt⟩ := h
  by_contra! hbad
  have hsmall : tail a (cut v U) ≤ tail a t := by
    rw [hv U]
    exact (minResidual_le hw a U).trans (tail_antitone a hwt)
  exact (ht.2.2 _ hbad).not_ge hsmall

theorem first_strict_or_zero {a b : Ordinal.{u}} (hb : b ≤ a) :
    ∃ p ≤ b, tail a p = tail a b ∧ (p = 0 ∨ StrictEndpoint a p) := by
  let S : Set Ordinal.{u} := {q | q ≤ b ∧ tail a q = tail a b}
  have hs : S.Nonempty := ⟨b, le_rfl, rfl⟩
  let p := sInf S
  have hp : p ∈ S := csInf_mem hs
  refine ⟨p, hp.1, hp.2, ?_⟩
  rcases eq_zero_or_pos p with h0 | hpos
  · exact Or.inl h0
  · refine Or.inr ⟨hpos, hp.1.trans hb, ?_⟩
    intro q hq
    apply lt_of_le_of_ne (tail_antitone a hq.le)
    intro he
    have hq' : q ∈ S := ⟨hq.le.trans hp.1, he.symm.trans hp.2⟩
    exact hq.not_ge (csInf_le (OrderBot.bddBelow S) hq')

theorem extremal_of_reaches_strict {ι ρ : Type*} {a : Ordinal.{u}} {S T : ρ → Set ι}
    {allowed : ρ → Ordinal.{u} → Prop} {v : ι → Ordinal.{u}}
    (hv : intervalAdmissible a S T allowed v)
    (hr : ∀ t, StrictEndpoint a t → ∀ U, reaches a S T allowed t U → t ≤ cut v U)
    (U : Set ι) :
    tail a (cut v U) = minResidual (intervalAdmissible a S T allowed) a U := by
  obtain ⟨w, hw, hwe⟩ := minResidual_attained ⟨v, hv⟩ a U
  obtain ⟨p, hp, he, hpe⟩ := first_strict_or_zero (cut_le_height hw.1 U)
  have hpv : p ≤ cut v U := by
    rcases hpe with rfl | ht
    · exact zero_le
    · exact hr p ht U ⟨w, hw, hp⟩
  exact le_antisymm ((tail_antitone a hpv).trans_eq (he.trans hwe)) (minResidual_le hv a U)

theorem cut_mono_set {ι : Type*} {a : Ordinal.{u}} {j : ι → Ordinal.{u}}
    (hj : ∀ i, j i ≤ a) {A B : Set ι} (h : A ⊆ B) : cut j A ≤ cut j B :=
  (cut_le_iff hj A).2 fun _ hi => le_cut hj (h hi)

theorem restrict_observed_sets {ι ρ : Type*} {a : Ordinal.{u}} {S T T' : ρ → Set ι}
    {allowed : ρ → Ordinal.{u} → Prop}
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s)
    (hT : ∀ r, T r ⊆ T' r) {j : ι → Ordinal.{u}}
    (hj : intervalAdmissible a S T' allowed j) : intervalAdmissible a S T allowed j :=
  ⟨hj.1, fun r => hdown r (tail_mono_height _ (cut_mono_set hj.1 (hT r))) (hj.2 r)⟩

theorem countable_Iic_of_card_le {a : Ordinal.{u}} (h : a.card ≤ Cardinal.aleph0) :
    (Set.Iic a).Countable := by
  have h' : (Set.Iio a).Countable := (countable_Iio_of_card_le h).to_set
  have e : Set.Iic a = insert a (Set.Iio a) := by
    ext x
    simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_Iio]
    exact ⟨fun hx => Or.symm (lt_or_eq_of_le hx), fun hx => hx.elim (fun h => h.le) fun h => h.le⟩
  rw [e]
  exact h'.insert a

/-- Membership in the book's small-set ideal is failure to reach the
endpoint, not a requirement to use a common witness for two sets. -/
theorem small_iff_not_reaches {ι ρ : Type*} {a t : Ordinal.{u}} {S T : ρ → Set ι}
    {allowed : ρ → Ordinal.{u} → Prop} (U : Set ι) :
    (∀ j, intervalAdmissible a S T allowed j → cut j U < t) ↔
      ¬ reaches a S T allowed t U := by
  constructor
  · intro h h'
    obtain ⟨j, hj, hju⟩ := h'
    exact (h j hj).not_ge hju
  · intro h j hj
    exact lt_of_not_ge fun hju => h ⟨j, hj, hju⟩

def hasMaximumAt {ρ : Type*} (allowed : ρ → Ordinal.{u} → Prop) (r : ρ) : Prop :=
  ∃ e, allowed r e ∧ ∀ d, allowed r d → d ≤ e

/-- Scope of the countable enlargement criterion. Countability and chain
requirements are on the observed sets, not on the rule indices. -/
structure Enlargement {ι ρ : Type*} (a : Ordinal.{u}) (S T T' : ρ → Set ι)
    (allowed : ρ → Ordinal.{u} → Prop) : Prop where
  includes : ∀ r, T r ⊆ T' r
  fixedMax : ∀ r, hasMaximumAt allowed r → T' r = T r
  countableTargets : (noMaxTargets T' allowed).Countable
  chain : ∀ A ∈ noMaxTargets T' allowed, ∀ B ∈ noMaxTargets T' allowed, A ⊆ B ∨ B ⊆ A
  unchangedReach : ∀ t, StrictEndpoint a t → ∀ U,
    reaches a S T allowed t U ↔ reaches a S T' allowed t U

/-- Theorem 1.5.1 at the exact strict-drop endpoint formulation.
One theorem works for arbitrary sets of rules and countable height. -/
theorem countableEnlargementCriterion {ι : Type v} {ρ : Type w}
    (a : Ordinal.{u}) (hac : a.card ≤ Cardinal.aleph0) (S T : ρ → Set ι)
    (allowed : ρ → Ordinal.{u} → Prop)
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s) (hzero : ∀ r, allowed r 0) :
    (∃ v, intervalAdmissible a S T allowed v ∧ ∀ U,
      tail a (cut v U) = minResidual (intervalAdmissible a S T allowed) a U) ↔
    ∃ T', Enlargement a S T T' allowed := by
  classical
  constructor
  · rintro ⟨v, hv, hopt⟩
    let level (q : Ordinal.{u}) : Set ι := {i | v i ≤ q}
    let T' (r : ρ) := if hasMaximumAt allowed r then T r else level (cut v (T r))
    have hext (r : ρ) : T r ⊆ T' r := by
      intro i hi
      by_cases hm : hasMaximumAt allowed r
      · simpa only [T', ite_eq_left hm] using hi
      · simpa only [T', ite_eq_right hm, level, Set.mem_ofPred_eq] using le_cut hv.1 hi
    have hsame (r : ρ) : cut v (T' r) = cut v (T r) := by
      by_cases hm : hasMaximumAt allowed r
      · simp only [T', ite_eq_left hm]
      · apply le_antisymm _ (cut_mono_set hv.1 (hext r))
        apply (cut_le_iff hv.1 _).2
        simpa only [T', ite_eq_right hm, level, Set.mem_ofPred_eq] using
          (fun (i : ι) (hi : v i ≤ cut v (T r)) => hi)
    have hsubset : noMaxTargets T' allowed ⊆ level '' Iic a := by
      rintro A ⟨r, hr, he⟩
      refine ⟨cut v (T r), cut_le_height hv.1 _, ?_⟩
      have hr' : ¬ hasMaximumAt allowed r := hr
      simpa only [T', ite_eq_right hr'] using he
    have hv' : intervalAdmissible a S T' allowed v := ⟨hv.1, fun r => by
      rw [hsame r]
      exact hv.2 r⟩
    refine ⟨T', hext, ?_, ?_, ?_, ?_⟩
    · intro r hm
      exact ite_eq_left hm
    · exact ((countable_Iic_of_card_le hac).image level).mono hsubset
    · intro A hA B hB
      obtain ⟨q, _, rfl⟩ := hsubset hA
      obtain ⟨s, _, rfl⟩ := hsubset hB
      rcases le_total q s with h | h
      · exact Or.inl fun _ hi => hi.trans h
      · exact Or.inr fun _ hi => hi.trans h
    · intro t ht U
      constructor
      · intro h
        exact ⟨v, hv', extremal_reaches_strict hopt ht U h⟩
      · rintro ⟨w, hw, h⟩
        exact ⟨w, restrict_observed_sets hdown hext hw, h⟩
  · rintro ⟨T', h⟩
    obtain ⟨v, hv, hopt⟩ := simultaneousAttainmentOfCountableTargets a hac S T'
      allowed hdown hzero h.countableTargets
    have hv' := restrict_observed_sets hdown h.includes hv
    refine ⟨v, hv', extremal_of_reaches_strict hv' ?_⟩
    intro t ht U hr
    exact extremal_reaches_strict hopt ht U ((h.unchangedReach t ht U).1 hr)

/-- A descending tape is a Cantor normal form expanded into its individual
positive principal summands, rather than grouping equal lengths. -/
def BlockTape.above : {a : Ordinal.{u}} → BlockTape a → Ordinal.{u} → Prop
  | _, .zero, _ => True
  | _, .append old len _ _, bound => old.above bound ∧ bound ≤ len

def BlockTape.cantor : {a : Ordinal.{u}} → BlockTape a → Prop
  | _, .zero => True
  | _, .append old len _ _ => old.cantor ∧ old.above len

theorem BlockTape.above_mono {a v w : Ordinal.{u}} (B : BlockTape a)
    (h : v ≤ w) (hb : B.above w) : B.above v := by
  induction B with
  | zero => trivial
  | append B len _ _ ih =>
    exact ⟨ih hb.1, h.trans hb.2⟩

theorem above_same_lt {x len : Ordinal.{u}} (hlen : 0 < len)
    (hx : x < len * Ordinal.omega0) : x < len + x := by
  have hnz := ne_of_gt hlen
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt hnz).1 hx)
  have h := Ordinal.lt_mul_succ_div x hnz
  rw [hn] at h
  have hle : len * (n : Ordinal.{u}) ≤ x := by
    rw [← hn]
    exact Ordinal.mul_div_le x len
  have he : len + len * (n : Ordinal.{u}) =
      len * Order.succ (n : Ordinal.{u}) := by
    calc
      len + len * (n : Ordinal.{u}) = len * 1 + len * (n : Ordinal.{u}) := by rw [mul_one]
      _ = len * Order.succ (n : Ordinal.{u}) := by
        rw [← mul_add]
        congr 1
        simpa only [Order.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
          (congrArg (fun k : ℕ => (k : Ordinal.{u})) (Nat.add_comm 1 n))
  rw [← he] at h
  exact h.trans_le (add_le_add_right hle len)

theorem BlockTape.endpoint_decompose {a t : Ordinal.{u}} (B : BlockTape a)
    (hB : B.cantor) (ht : B.endpt t) (htp : 0 < t) :
    ∃ b len, 0 < len ∧ t = b + len ∧ Ordinal.IsPrincipal (· + ·) len ∧
      tail a t < len * Ordinal.omega0 ∧ (∀ r, B.above r → r ≤ len) := by
  induction B with
  | zero =>
    change t = 0 at ht
    exact (htp.ne' ht).elim
  | @append a B c hcp hcp' ih =>
    change t = a + c ∨ B.endpt t at ht
    rcases ht with rfl | ht
    · have hlt : c < c * Ordinal.omega0 := by
        simpa only [mul_one] using
          (mul_lt_mul_of_pos_left Ordinal.one_lt_omega0 hcp)
      refine ⟨a, c, hcp, rfl, hcp', ?_, fun _ h => h.2⟩
      exact (by simpa only [tail, Ordinal.sub_self] using (hcp.trans hlt))
    · obtain ⟨b, len, hp, he, hpr, hs, hlast⟩ := ih hB.1 ht
      have hta := B.endpt_le ht
      have hcl : c ≤ len := hlast c hB.2
      have hnc : c < len * Ordinal.omega0 :=
        hcl.trans_lt (by
          simpa only [mul_one] using
            (mul_lt_mul_of_pos_left Ordinal.one_lt_omega0 hp))
      have hs' : tail (a + c) t = tail a t + c := by
        unfold tail
        calc
          (a + c) - t = (t + (a - t) + c) - t := by rw [Ordinal.add_sub_cancel_of_le hta]
          _ = a - t + c := by rw [add_assoc, Ordinal.add_sub_cancel]
      have hm := Ordinal.isPrincipal_add_mul_of_isPrincipal_add len
        (ne_of_gt Ordinal.one_lt_omega0) Ordinal.isPrincipal_add_omega0
      exact ⟨b, len, hp, he, hpr, hs' ▸ hm hs hnc, fun r h => hlast r h.1⟩

theorem cantorEndpoint_iff_strict {a t : Ordinal.{u}} (B : BlockTape a)
    (hB : B.cantor) :
    (0 < t ∧ B.endpt t) ↔ StrictEndpoint a t := by
  constructor
  · rintro ⟨htp, ht⟩
    obtain ⟨b, len, hp, he, hpr, hs, _⟩ := B.endpoint_decompose hB ht htp
    have hta := B.endpt_le ht
    have hba : b ≤ a := (le_self_add.trans_eq he.symm).trans hta
    have htail : tail a b = len + tail a t := by
      rw [tail, tail, ← Ordinal.add_sub_cancel b (len + (a - t)), ← add_assoc,
        ← he, Ordinal.add_sub_cancel_of_le hta]
    refine ⟨htp, hta, fun x hxt => ?_⟩
    have hlt : tail a t < tail a b := htail.symm ▸ above_same_lt hp hs
    rcases le_total x b with hxb | hbx
    · exact hlt.trans_le (tail_antitone a hxb)
    · rw [he] at hxt
      exact (tail_round_down hpr (he ▸ hta) hbx hxt).symm ▸ hlt
  · rintro ⟨htp, hta, hdrop⟩
    obtain ⟨q, hq, hqt, hsame⟩ := B.preceding hta le_rfl
    have he : q = t := hqt.eq_or_lt.elim id fun hq' =>
      ((hdrop q hq').not_ge hsame.le).elim
    exact ⟨htp, he ▸ hq⟩

theorem BlockTape.exists_cantor_append {a b : Ordinal.{u}} (A : BlockTape a)
    (B : BlockTape b) (hA : A.cantor) (hB : B.cantor) (hAB : A.above b) :
    ∃ C : BlockTape (a + b), C.cantor ∧ ∀ q, A.above q → B.above q → C.above q := by
  induction B with
  | zero =>
    let P (z : Ordinal.{u}) := ∃ C : BlockTape z, C.cantor ∧
      ∀ q, A.above q → BlockTape.zero.above q → C.above q
    have h : P a := ⟨A, hA, fun _ h _ => h⟩
    exact Eq.mp (congrArg P (add_zero a).symm) h
  | @append b B len hp hpr ih =>
    obtain ⟨C, hC, hC'⟩ := ih hB.1 (A.above_mono le_self_add hAB)
    have hCl : C.above len :=
      hC' len (A.above_mono (self_le_add_left _ _) hAB) hB.2
    let P (z : Ordinal.{u}) := ∃ E : BlockTape z, E.cantor ∧
      ∀ q, A.above q → (B.append len hp hpr).above q → E.above q
    have h : P ((a + b) + len) :=
      ⟨C.append len hp hpr, ⟨hC, hCl⟩, fun q hA' hB' => ⟨hC' q hA' hB'.1, hB'.2⟩⟩
    exact Eq.mp (congrArg P (add_assoc a b len)) h

theorem BlockTape.exists_cantor_repeat (len : Ordinal.{u}) (hpos : 0 < len)
    (hp : Ordinal.IsPrincipal (· + ·) len) (n : ℕ) :
    ∃ B : BlockTape (len * (n : Ordinal.{u})), B.cantor ∧ B.above len := by
  let P (z : Ordinal.{u}) := ∃ B : BlockTape z, B.cantor ∧ B.above len
  change P (len * (n : Ordinal.{u}))
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero]
    exact ⟨.zero, trivial, trivial⟩
  | succ n ih =>
    obtain ⟨B, hB, hBn⟩ := ih
    rw [Nat.cast_succ, mul_add, mul_one]
    exact ⟨B.append len hpos hp, ⟨hB, hBn⟩, ⟨hBn, le_rfl⟩⟩

/-- Expanded descending Cantor tapes exist. The leading multiplicity and
the smaller remainder are obtained by ordinal quotient and remainder. -/
theorem existsCantorBlockTape (a : Ordinal.{u}) :
    ∃ B : BlockTape a, B.cantor := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases hz : a = 0
    · subst a
      exact ⟨.zero, trivial⟩
    let e := Ordinal.log Ordinal.omega0 a
    let len : Ordinal.{u} := Ordinal.omega0 ^ e
    have hp : Ordinal.IsPrincipal (· + ·) len := Ordinal.isPrincipal_add_omega0_opow e
    have hpos : 0 < len :=
      lt_of_le_of_ne zero_le (Ordinal.opow_ne_zero e Ordinal.omega0_ne_zero).symm
    have hm : a % len < a := Ordinal.mod_opow_log_lt_self Ordinal.omega0 hz
    have hc : a / len < Ordinal.omega0 := Ordinal.div_opow_log_lt a Ordinal.one_lt_omega0
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hc
    obtain ⟨B, hB⟩ := ih (a % len) hm
    obtain ⟨A, hA, hl⟩ := BlockTape.exists_cantor_repeat len hpos hp n
    obtain ⟨C, hC, _⟩ := A.exists_cantor_append B hA hB
      (A.above_mono (Ordinal.mod_lt a (ne_of_gt hpos)).le hl)
    have he : len * (n : Ordinal.{u}) + a % len = a := by
      rw [← hn, Ordinal.div_add_mod]
    exact he ▸ ⟨C, hC⟩

/-- Book Theorem 1.5.1 (intro:chain), with the positive expanded Cantor
endpoints and unchanged small-set ideals stated literally. -/
theorem countableEnlargementCriterionCantor {ι : Type v} {ρ : Type w}
    (a : Ordinal.{u}) (hac : a.card ≤ Cardinal.aleph0) (S T : ρ → Set ι)
    (allowed : ρ → Ordinal.{u} → Prop)
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s) (hzero : ∀ r, allowed r 0)
    (B : BlockTape a) (hB : B.cantor) :
    (∃ v, intervalAdmissible a S T allowed v ∧ ∀ U,
      tail a (cut v U) = minResidual (intervalAdmissible a S T allowed) a U) ↔
    ∃ T', (∀ r, T r ⊆ T' r) ∧ (∀ r, hasMaximumAt allowed r → T' r = T r) ∧
      (noMaxTargets T' allowed).Countable ∧
      (∀ A ∈ noMaxTargets T' allowed, ∀ C ∈ noMaxTargets T' allowed, A ⊆ C ∨ C ⊆ A) ∧
      ∀ t, 0 < t → B.endpt t → ∀ U,
        (∀ j, intervalAdmissible a S T allowed j → cut j U < t) ↔
        ∀ j, intervalAdmissible a S T' allowed j → cut j U < t := by
  rw [countableEnlargementCriterion a hac S T allowed hdown hzero]
  constructor
  · rintro ⟨T', h⟩
    refine ⟨T', h.includes, h.fixedMax, h.countableTargets, h.chain, ?_⟩
    intro t ht hn U
    simp only [small_iff_not_reaches]
    exact not_congr (h.unchangedReach t ((cantorEndpoint_iff_strict B hB).1 ⟨ht, hn⟩) U)
  · rintro ⟨T', h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨T', h₁, h₂, h₃, h₄, ?_⟩
    intro t ht U
    obtain ⟨ht', hn⟩ := (cantorEndpoint_iff_strict B hB).2 ht
    have hn' : (¬ reaches a S T allowed t U) ↔ ¬ reaches a S T' allowed t U := by
      simpa only [small_iff_not_reaches] using h₅ t ht' hn U
    simpa only [not_not] using not_congr hn'

/-- A positive endpoint of the expanded Cantor normal form. -/
def PositiveBlockEndpoint (a t : Ordinal.{u}) : Prop :=
  0 < t ∧ ∃ B : BlockTape a, B.cantor ∧ B.endpt t

theorem positiveBlockEndpoint_iff_strict (a t : Ordinal.{u}) :
    PositiveBlockEndpoint a t ↔ StrictEndpoint a t := by
  constructor
  · rintro ⟨hp, B, hB, he⟩
    exact (cantorEndpoint_iff_strict B hB).1 ⟨hp, he⟩
  · intro ht
    obtain ⟨B, hB⟩ := existsCantorBlockTape a
    obtain ⟨hp, he⟩ := (cantorEndpoint_iff_strict B hB).2 ht
    exact ⟨hp, B, hB, he⟩

/-- Theorem 1.5.1: an extremal vector exists precisely when the maxless
observed sets admit a countable chain enlargement preserving the
small-set ideals at the positive block endpoints. -/
theorem countableEnlargementOfSmallIdeals {ι : Type v} {ρ : Type w}
    (a : Ordinal.{u}) (hac : a.card ≤ Cardinal.aleph0) (S T : ρ → Set ι)
    (allowed : ρ → Ordinal.{u} → Prop)
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s) (hzero : ∀ r, allowed r 0) :
    (∃ v, intervalAdmissible a S T allowed v ∧ ∀ U,
      tail a (cut v U) = minResidual (intervalAdmissible a S T allowed) a U) ↔
    ∃ T', (∀ r, T r ⊆ T' r) ∧ (∀ r, hasMaximumAt allowed r → T' r = T r) ∧
      (noMaxTargets T' allowed).Countable ∧
      (∀ A ∈ noMaxTargets T' allowed, ∀ C ∈ noMaxTargets T' allowed, A ⊆ C ∨ C ⊆ A) ∧
      ∀ t, PositiveBlockEndpoint a t → ∀ U,
        (∀ j, intervalAdmissible a S T allowed j → cut j U < t) ↔
        ∀ j, intervalAdmissible a S T' allowed j → cut j U < t := by
  obtain ⟨B, hB⟩ := existsCantorBlockTape a
  rw [countableEnlargementCriterionCantor a hac S T allowed hdown hzero B hB]
  have e (t) : PositiveBlockEndpoint a t ↔ 0 < t ∧ B.endpt t :=
    (positiveBlockEndpoint_iff_strict a t).trans (cantorEndpoint_iff_strict B hB).symm
  simp only [e, and_imp]

def underCaps {ι : Type v} (L : List (Set ι × Ordinal.{u}))
    (j : ι → Ordinal.{u}) : Prop :=
  ∀ p ∈ L, cut j p.1 ≤ p.2

def cappedSmall {ι ρ : Type*} (a : Ordinal.{u}) (S T : ρ → Set ι)
    (allowed : ρ → Ordinal.{u} → Prop) (L : List (Set ι × Ordinal.{u}))
    (t : Ordinal.{u}) (U : Set ι) : Prop :=
  ∀ j, intervalAdmissible a S T allowed j → underCaps L j → cut j U < t

def CountablyGeneratedSmall {ι : Type v} (small : Set ι → Prop) : Prop :=
  ∃ V : ℕ → Set ι, (∀ n, small (V n)) ∧ ∀ U, small U → ∃ n, U ⊆ V n

def hereditarySmall {ι ρ : Type*} (a : Ordinal.{u}) (S T : ρ → Set ι)
    (allowed : ρ → Ordinal.{u} → Prop) : Prop :=
  ∀ L : List (Set ι × Ordinal.{u}), (∀ p ∈ L, p.2 ≤ a) →
    ∀ t ≤ a, IsSuccLimit t → CountablyGeneratedSmall (cappedSmall a S T allowed L t)

theorem cappedSmall_lowerHeight {ι ρ : Type*} {a b t : Ordinal.{u}}
    {S T : ρ → Set ι} {allowed : ρ → Ordinal.{u} → Prop}
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s)
    (hba : b ≤ a) (htb : t ≤ b) (L : List (Set ι × Ordinal.{u})) :
    cappedSmall b S T allowed L t = cappedSmall a S T allowed L t := by
  funext U
  apply propext
  constructor
  · intro hs j hj hL
    have ht := hs (fun i => min (j i) b) (admissible_truncate hdown hj) (by
      intro p hp
      rw [cut_truncate hj.1]
      exact min_le_left _ _ |>.trans (hL p hp))
    rw [cut_truncate hj.1] at ht
    exact lt_of_not_ge fun h => ht.not_ge (le_min h htb)
  · intro hs j hj hL
    exact hs j ⟨fun i => (hj.1 i).trans hba, hj.2⟩ hL

theorem cappedSmall_addRule {ι ρ : Type*} (a : Ordinal.{u})
    (S T : ρ → Set ι) (allowed : ρ → Ordinal.{u} → Prop)
    (L : List (Set ι × Ordinal.{u})) (V : Set ι) (b t : Ordinal.{u}) :
    cappedSmall a (capSources S) (capTargets T V) (capLengths allowed b) L t =
      cappedSmall a S T allowed ((V,b) :: L) t := by
  funext U
  apply propext
  simp only [cappedSmall, cap_system_iff, underCaps, List.mem_cons]
  constructor
  · intro hs j hj hL
    exact hs j ⟨hj, hL (V,b) (Or.inl rfl)⟩ (fun p hp => hL p (Or.inr hp))
  · intro hs j hj hL
    exact hs j hj.1 (fun p hp => hp.elim (fun h => h.symm ▸ hj.2) (hL p))

theorem hereditarySmall_lowerHeight {ι ρ : Type*} {a b : Ordinal.{u}}
    {S T : ρ → Set ι} {allowed : ρ → Ordinal.{u} → Prop}
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s)
    (h : hereditarySmall a S T allowed) (hba : b ≤ a) :
    hereditarySmall b S T allowed := by
  intro L hL t ht hl
  rw [cappedSmall_lowerHeight hdown hba ht L]
  exact h L (fun p hp => (hL p hp).trans hba) t (ht.trans hba) hl

theorem hereditarySmall_addRule {ι ρ : Type*} {a b : Ordinal.{u}}
    {S T : ρ → Set ι} {allowed : ρ → Ordinal.{u} → Prop}
    (h : hereditarySmall a S T allowed) (hba : b ≤ a) (V : Set ι) :
    hereditarySmall a (capSources S) (capTargets T V) (capLengths allowed b) := by
  intro L hL t ht hl
  rw [cappedSmall_addRule]
  refine h _ (fun p hp => ?_) t ht hl
  simp only [List.mem_cons] at hp
  exact hp.elim (fun he => he.symm ▸ hba) (hL p)

theorem countablyGeneratedSmall_of_universal_top {ι : Type v} {a : Ordinal.{u}}
    (ha : Countable (Set.Iio a)) (hl : IsSuccLimit a)
    (ok : (ι → Ordinal.{u}) → Prop) (v : ι → Ordinal.{u})
    (hv : ∀ i, v i ≤ a) (hok : ok v)
    (hMax : ∀ U, (∃ j, ok j ∧ a ≤ cut j U) → a ≤ cut v U) :
    CountablyGeneratedSmall (fun U => ∀ j, ok j → cut j U < a) := by
  obtain ⟨qs, hqs, hcof⟩ := cofinalAbove ha hl hl.pos
  let V (n : ℕ) : Set ι := {i | v i ≤ qs n}
  refine ⟨V, fun n j hj => ?_, fun U hU => ?_⟩
  · refine lt_of_not_ge fun h => ?_
    have hw := hMax (V n) ⟨j, hj, h⟩
    have hw' : cut v (V n) ≤ qs n := (cut_le_iff hv _).2 (fun i hi => hi)
    exact (hqs n).2.not_ge (hw.trans hw')
  · obtain ⟨n, h⟩ := hcof _ (hU v hok)
    exact ⟨n, fun i hi => (le_cut hv hi).trans h.le⟩

theorem eventualSmallBank {ι : Type v} {a : Ordinal.{u}}
    {ok : (ι → Ordinal.{u}) → Prop}
    (hpos : 0 < a) (hbd : ∀ j, ok j → ∀ i, j i ≤ a)
    (hG : CountablyGeneratedSmall (fun (U : Set ι) => ∀ j, ok j → cut j U < a)) :
    ∃ V : ℕ → Set ι, (∀ n j, ok j → cut j (V n) < a) ∧
      ∀ U, (∀ j, ok j → cut j U < a) → ∃ m, ∀ n, m ≤ n → U ⊆ V n := by
  let small (U : Set ι) := ∀ j, ok j → cut j U < a
  have hempty : small ∅ := by
    intro j _
    rwa [cut_empty]
  have hunion {U V} (hU : small U) (hV : small V) : small (U ∪ V) := by
    intro j hj
    rw [cut_union (hbd j hj)]
    exact max_lt (hU j hj) (hV j hj)
  obtain ⟨ex, hx, hg⟩ := hG
  obtain ⟨V, hV, hcover⟩ := smallChain small hempty hunion ex
  refine ⟨V, hV, fun U hU => ?_⟩
  obtain ⟨m, hm⟩ := hg U hU
  exact ⟨m, fun n hn => hm.trans (hcover m (hx m) n hn)⟩

theorem attainEveryEndpointOfHereditarySmall {ι : Type v} (a : Ordinal.{u}) :
    Countable (Set.Iio a) → ∀ (ρ : Type w) (S T : ρ → Set ι)
      (allowed : ρ → Ordinal.{u} → Prop),
    (∀ r {s t}, s ≤ t → allowed r t → allowed r s) → (∀ r, allowed r 0) →
    hereditarySmall a S T allowed →
    ∀ (B : BlockTape a), ∃ v, intervalAdmissible a S T allowed v ∧
      coversEndpoints B S T allowed v := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro hcount ρ S T allowed hdown hzero hsmall B
    cases B with
    | zero =>
      refine ⟨fun _ => 0, ⟨fun _ => le_rfl, ?_⟩, ?_⟩
      · intro r
        simp only [cut_zero, tail, Ordinal.sub_self]
        exact hzero r
      · intro q A hq _
        change q = 0 at hq
        simp only [hq, zero_le]
    | @append base B len hlen hp =>
      have hbt : base < base + len := by
        simpa only [add_zero] using add_lt_add_right hlen base
      obtain ⟨h, hh, hcover⟩ := ih base hbt (countable_Iio_of_le hcount hbt.le)
        ρ S T allowed hdown hzero (hereditarySmall_lowerHeight hdown hsmall hbt.le) B
      by_cases hone : len = 1
      · subst len
        exact attain_successor_block B hdown hzero hh hcover
      have hone' : 1 ≤ len := by
        simpa only [Order.succ_eq_add_one, zero_add] using Order.succ_le_of_lt hlen
      have hl : IsSuccLimit (base + len) := Ordinal.isSuccLimit_add base
        (Ordinal.isSuccLimit_of_isPrincipal_add (lt_of_le_of_ne hone' (fun h => hone h.symm)) hp)
      obtain ⟨qs, hqs, hcof⟩ := cofinalAbove hcount hl hbt
      have e : cappedSmall (base + len) S T allowed [] (base + len) =
          (fun (U : Set ι) => ∀ j, intervalAdmissible (base + len) S T allowed j →
            cut j U < base + len) := by
        funext U
        apply propext
        simp [cappedSmall, underCaps]
      have hgen := hsmall [] (fun p h => (List.not_mem_nil h).elim) _ le_rfl hl
      rw [e] at hgen
      obtain ⟨V, hV, hbank⟩ := eventualSmallBank hl.pos (fun _ h => h.1) hgen
      apply attain_limit_block_of_small_bank B hlen hp hbt qs hqs hcof hdown V hV
        (fun r _ hs => hbank (T r) hs) hh hcover
      intro U hs n
      let S' := capSources S
      let T' := capTargets T U
      let allowed' := capLengths allowed base
      have hd' (r : ρ ⊕ Unit) {s t} (hst : s ≤ t) (ht : allowed' r t) : allowed' r s := by
        cases r with
        | inl r => exact hdown r hst ht
        | inr r => exact hst.trans ht
      have hz' (r : ρ ⊕ Unit) : allowed' r 0 := by
        cases r with
        | inl r => exact hzero r
        | inr r => exact zero_le
      have hsmall' : hereditarySmall (qs n) S' T' allowed' :=
        hereditarySmall_lowerHeight hd' (hereditarySmall_addRule hsmall hbt.le U) (hqs n).2.le
      obtain ⟨C⟩ := existsBlockTape (qs n)
      obtain ⟨w, hw, hcw⟩ := ih _ (hqs n).2 (countable_Iio_of_le hcount (hqs n).2.le)
        (ρ ⊕ Unit) S' T' allowed' hd' hz' hsmall' C
      obtain ⟨hwbase, hwcap⟩ := (cap_system_iff U).1 hw
      refine ⟨w, hwbase, hwcap, ?_⟩
      intro A hr
      obtain ⟨j, hj, hjA⟩ := hr
      have hjA' := (cut_le_height hj.1 A).antisymm hjA
      obtain ⟨j', hj', hj'U, hj'A⟩ :=
        cap_last_block_preserves_reach hp hlen hdown hj A U hjA' (hs j hj)
      have ha' : intervalAdmissible (base + len) S' T' allowed' j' :=
        (cap_system_iff U).2 ⟨hj', hj'U⟩
      have hr' : reaches (base + len) S' T' allowed' (qs n) A :=
        ⟨j', ha', (hqs n).2.le.trans_eq hj'A.symm⟩
      have hre : reaches (qs n) S' T' allowed' (qs n) A := trunc_reaches hd' le_rfl hr'
      exact (cut_le_height hwbase.1 A).antisymm (hcw _ A C.top_endpt hre)

theorem extremal_of_coversEndpoints {ι ρ : Type*} {a : Ordinal.{u}} {S T : ρ → Set ι}
    {allowed : ρ → Ordinal.{u} → Prop} {v : ι → Ordinal.{u}}
    (B : BlockTape a) (hv : intervalAdmissible a S T allowed v)
    (hcover : coversEndpoints B S T allowed v) :
    ∀ U, tail a (cut v U) = minResidual (intervalAdmissible a S T allowed) a U := by
  intro U
  obtain ⟨w, hw, hwopt⟩ := minResidual_attained ⟨v, hv⟩ a U
  obtain ⟨p, hpe, hpw, hup⟩ := B.preceding (cut_le_height hw.1 U) le_rfl
  have hpv := hcover p U hpe ⟨w, hw, hpw⟩
  exact le_antisymm ((tail_antitone a hpv).trans_eq (hup.trans hwopt)) (minResidual_le hv a U)

theorem cappedExtremalFromSmall {ι : Type v} {a : Ordinal.{u}}
    (hac : Countable (Set.Iio a)) (L : List (Set ι × Ordinal.{u})) :
    ∀ (ρ : Type w) (S T : ρ → Set ι) (allowed : ρ → Ordinal.{u} → Prop),
    (∀ r {s t}, s ≤ t → allowed r t → allowed r s) → (∀ r, allowed r 0) →
    hereditarySmall a S T allowed → (∀ p ∈ L, p.2 ≤ a) → ∀ t ≤ a,
    ∃ v, intervalAdmissible t S T allowed v ∧ underCaps L v ∧
      ∀ U, tail t (cut v U) =
        minResidual (fun j => intervalAdmissible t S T allowed j ∧ underCaps L j) t U := by
  induction L with
  | nil =>
    intro ρ S T allowed hdown hzero hs _ t ht
    obtain ⟨B⟩ := existsBlockTape t
    obtain ⟨v, hv, hcov⟩ := attainEveryEndpointOfHereditarySmall t
      (countable_Iio_of_le hac ht) ρ S T allowed hdown hzero
      (hereditarySmall_lowerHeight hdown hs ht) B
    have eq : (fun j => intervalAdmissible t S T allowed j ∧
        underCaps [] j) = intervalAdmissible t S T allowed := by
      funext j
      simp [underCaps]
    rw [eq]
    exact ⟨v, hv, fun p hp => (List.not_mem_nil hp).elim, extremal_of_coversEndpoints B hv hcov⟩
  | cons p L ih =>
    intro ρ S T allowed hdown hzero hs hL t ht
    let S' := capSources S
    let T' := capTargets T p.1
    let allowed' := capLengths allowed p.2
    have hd' (r : ρ ⊕ Unit) {s t} (hst : s ≤ t) (h : allowed' r t) : allowed' r s := by
      cases r with
      | inl r => exact hdown r hst h
      | inr r => exact hst.trans h
    have hz' (r : ρ ⊕ Unit) : allowed' r 0 := by
      cases r with
      | inl r => exact hzero r
      | inr r => exact zero_le
    have hcap : p.2 ≤ a := hL p (List.mem_cons_self (a := p))
    obtain ⟨v, hv, hvL, hopt⟩ := ih (ρ ⊕ Unit) S' T' allowed' hd' hz'
      (hereditarySmall_addRule hs hcap p.1) (fun x hx => hL x (List.mem_cons_of_mem _ hx)) t ht
    have equiv (j : ι → Ordinal.{u}) :
        (intervalAdmissible t S' T' allowed' j ∧ underCaps L j) ↔
          intervalAdmissible t S T allowed j ∧ underCaps (p :: L) j := by
      change (intervalAdmissible t (capSources S) (capTargets T p.1) (capLengths allowed p.2) j ∧
        underCaps L j) ↔ intervalAdmissible t S T allowed j ∧ underCaps (p :: L) j
      rw [cap_system_iff]
      simp only [underCaps, List.mem_cons]
      constructor
      · rintro ⟨⟨h₁,h₂⟩, h₃⟩
        exact ⟨h₁, fun x hx => hx.elim (fun e => e.symm ▸ h₂) (h₃ x)⟩
      · rintro ⟨h₁,h₂⟩
        exact ⟨⟨h₁, h₂ p (Or.inl rfl)⟩, fun x hx => h₂ x (Or.inr hx)⟩
    have eq : (fun j => intervalAdmissible t S' T' allowed' j ∧ underCaps L j) =
      (fun j => intervalAdmissible t S T allowed j ∧ underCaps (p :: L) j) :=
      funext fun j => propext (equiv j)
    obtain ⟨h₁,h₂⟩ := (equiv v).1 ⟨hv,hvL⟩
    rw [eq] at hopt
    exact ⟨v, h₁, h₂, hopt⟩

theorem reaches_at_top_of_extremal {ι : Type v} {a : Ordinal.{u}}
    {ok : (ι → Ordinal.{u}) → Prop}
    (hbd : ∀ j, ok j → ∀ i, j i ≤ a) {v : ι → Ordinal.{u}}
    (hopt : ∀ U, tail a (cut v U) = minResidual ok a U)
    (U) (hreach : ∃ j, ok j ∧ a ≤ cut j U) :
    a ≤ cut v U := by
  obtain ⟨j,hj,hr⟩ := hreach
  have he : cut j U = a := (cut_le_height (hbd j hj) U).antisymm hr
  have hm := minResidual_le hj a U
  rw [he, tail, Ordinal.sub_self, ← hopt U, tail] at hm
  simpa only [add_zero] using Ordinal.sub_le.1 hm

/-- Book Theorem 1.5.3 (intro:hered). Cap systems are literal finite lists
of unconditional inequalities. The ideals are computed at the original
height; the extremal assertion is at each test height. -/
theorem extremalUnderAdditionalBounds {ι : Type v} {ρ : Type w} (a : Ordinal.{u})
    (hac : a.card ≤ Cardinal.aleph0) (S T : ρ → Set ι)
    (allowed : ρ → Ordinal.{u} → Prop)
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s) (hzero : ∀ r, allowed r 0) :
    (∀ L : List (Set ι × Ordinal.{u}), (∀ p ∈ L, p.2 ≤ a) →
      ∀ t ≤ a, 0 < t → ∃ v, intervalAdmissible t S T allowed v ∧ underCaps L v ∧
        ∀ U, tail t (cut v U) =
          minResidual (fun j => intervalAdmissible t S T allowed j ∧ underCaps L j) t U) ↔
      hereditarySmall a S T allowed := by
  have hc := countable_Iio_of_card_le hac
  constructor
  · intro he L hL t ht hl
    obtain ⟨v, hv, hvc, hopt⟩ := he L hL t ht hl.pos
    rw [← cappedSmall_lowerHeight hdown ht le_rfl L]
    have e : cappedSmall t S T allowed L t =
        (fun (U : Set ι) => ∀ j, intervalAdmissible t S T allowed j ∧ underCaps L j →
          cut j U < t) := by
      funext U
      apply propext
      simp only [cappedSmall, and_imp]
    rw [e]
    exact countablyGeneratedSmall_of_universal_top (countable_Iio_of_le hc ht) hl _ v
      hv.1 ⟨hv,hvc⟩ (reaches_at_top_of_extremal (fun _ h => h.1.1) hopt)
  · intro hs L hL t ht _
    exact cappedExtremalFromSmall hc L ρ S T allowed hdown hzero hs hL t ht

theorem principal_below_omega_square {c : Ordinal.{u}}
    (hp : Ordinal.IsPrincipal (· + ·) c) (hc : 0 < c)
    (hl : c < Ordinal.omega0 * Ordinal.omega0) : c = 1 ∨ c = Ordinal.omega0 := by
  rcases Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.1 hp with (rfl | ⟨e,rfl⟩)
  · exact (lt_irrefl _ hc).elim
  have hsq : (Ordinal.omega0 : Ordinal.{u}) ^ (1 + (1 : Ordinal.{u})) =
      Ordinal.omega0 * Ordinal.omega0 := by rw [Ordinal.opow_add, Ordinal.opow_one]
  rw [← hsq] at hl
  have he : e < 1 + 1 := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 hl
  have he' : e ≤ 1 := Order.lt_succ_iff.1 (by rwa [Order.succ_eq_add_one])
  rcases eq_or_lt_of_le he' with rfl | he'
  · exact Or.inr (Ordinal.opow_one _)
  · have hr : e = 0 := (Order.lt_succ_iff.1
      (by simpa only [Order.succ_eq_add_one, zero_add] using he')).antisymm zero_le
    exact Or.inl (by simpa only [hr] using (Ordinal.opow_zero (Ordinal.omega0 : Ordinal.{u})))

theorem limit_below_omega_square {t : Ordinal.{u}} (hlim : IsSuccLimit t)
    (ht : t < Ordinal.omega0 * Ordinal.omega0) :
    ∃ k : ℕ, 0 < k ∧ t = Ordinal.omega0 * (k : Ordinal.{u}) := by
  obtain ⟨k,hk⟩ := Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).1 ht)
  obtain ⟨m,hm⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt t Ordinal.omega0_ne_zero)
  have e : Ordinal.omega0 * (k : Ordinal.{u}) + (m : Ordinal.{u}) = t := by
    rw [← hk, ← hm, Ordinal.div_add_mod]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at e
    have hk' : 0 < k := Nat.pos_of_ne_zero fun he => by
      subst k
      exact hlim.ne_zero (by simpa only [Nat.cast_zero, mul_zero] using e.symm)
    exact ⟨k, hk', e.symm⟩
  | succ m =>
    rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one] at e
    exact (hlim.succ_ne _ e).elim

theorem strict_omega_multiple {a : Ordinal.{u}} (ha : a < Ordinal.omega0 * Ordinal.omega0)
    (k : ℕ) (hk : 0 < k) (ht : Ordinal.omega0 * (k : Ordinal.{u}) ≤ a) :
    StrictEndpoint a (Ordinal.omega0 * (k : Ordinal.{u})) := by
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k =>
    let b := Ordinal.omega0 * (k : Ordinal.{u})
    let t := b + Ordinal.omega0
    have e : Ordinal.omega0 * (↑(k + 1) : Ordinal.{u}) = t := by
      rw [Nat.cast_succ, mul_add, mul_one]
    rw [e] at ht ⊢
    have htpos : b < t := by
      simpa only [t, add_zero] using add_lt_add_right (Ordinal.omega0_pos : (0 : Ordinal.{u}) < _) b
    have htail : tail a b = Ordinal.omega0 + tail a t := by
      rw [tail, tail, ← Ordinal.add_sub_cancel b (Ordinal.omega0 + (a - t)), ← add_assoc]
      change a - b = (t + (a - t)) - b
      rw [Ordinal.add_sub_cancel_of_le ht]
    have hsmall : tail a t < Ordinal.omega0 * Ordinal.omega0 :=
      (Ordinal.sub_le_self a t).trans_lt ha
    have hlt : tail a t < tail a b := htail.symm ▸ above_same_lt Ordinal.omega0_pos hsmall
    refine ⟨zero_le.trans_lt htpos, ht, fun x hx => ?_⟩
    rcases le_total x b with hxb | hbx
    · exact hlt.trans_le (tail_antitone a hxb)
    · exact (tail_round_down Ordinal.isPrincipal_add_omega0 ht hbx hx).symm ▸ hlt

theorem finiteSuccessorAdvance {ι ρ : Type*} {base : Ordinal.{u}}
    (B : BlockTape base) {S T : ρ → Set ι} {allowed : ρ → Ordinal.{u} → Prop}
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s) (hzero : ∀ r, allowed r 0)
    {h : ι → Ordinal.{u}} (hh : intervalAdmissible base S T allowed h)
    (hcover : coversEndpoints B S T allowed h) (n : ℕ) :
    ∃ C : BlockTape (base + (n : Ordinal.{u})), ∃ v,
      intervalAdmissible (base + (n : Ordinal.{u})) S T allowed v ∧
      coversEndpoints C S T allowed v := by
  let P (z : Ordinal.{u}) := ∃ C : BlockTape z, ∃ v,
    intervalAdmissible z S T allowed v ∧ coversEndpoints C S T allowed v
  change P (base + (n : Ordinal.{u}))
  induction n with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact ⟨B,h,hh,hcover⟩
  | succ n ih =>
    obtain ⟨C,v,hv,hcv⟩ := ih
    obtain ⟨w,hw,hwc⟩ := attain_successor_block C hdown hzero hv hcv
    rw [Nat.cast_succ, ← add_assoc]
    exact ⟨_, w, hw, hwc⟩

theorem attainLimitOmegaWithOriginalBank {ι ρ : Type*} {base : Ordinal.{u}}
    (B : BlockTape base) {S T : ρ → Set ι} {allowed : ρ → Ordinal.{u} → Prop}
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s) (hzero : ∀ r, allowed r 0)
    {h : ι → Ordinal.{u}} (hh : intervalAdmissible base S T allowed h)
    (hcover : coversEndpoints B S T allowed h)
    (hgen : CountablyGeneratedSmall (fun (U : Set ι) =>
      ∀ j, intervalAdmissible (base + Ordinal.omega0) S T allowed j →
        cut j U < base + Ordinal.omega0)) :
    ∃ w, intervalAdmissible (base + Ordinal.omega0) S T allowed w ∧
      coversEndpoints (B.append Ordinal.omega0 Ordinal.omega0_pos Ordinal.isPrincipal_add_omega0)
        S T allowed w := by
  let top := base + Ordinal.omega0
  have hbt : base < top := by
    simpa only [top, add_zero] using add_lt_add_right (Ordinal.omega0_pos : (0 : Ordinal.{u}) < _) base
  let qs (n : ℕ) := base + ((n + 1 : ℕ) : Ordinal.{u})
  have hqs (n : ℕ) : base < qs n ∧ qs n < top := by
    constructor
    · have ho : (0 : Ordinal.{u}) < ((n + 1 : ℕ) : Ordinal.{u}) := by exact_mod_cast Nat.zero_lt_succ n
      simpa only [qs, add_zero] using add_lt_add_right ho base
    · exact add_lt_add_right (Ordinal.natCast_lt_omega0 (n+1)) base
  have hcof (x : Ordinal.{u}) (hx : x < top) : ∃ n, x < qs n := by
    rcases le_or_gt base x with hb | hb
    · have htail : x - base < Ordinal.omega0 := (Ordinal.sub_lt_of_le hb).2 hx
      obtain ⟨n, he⟩ := Ordinal.lt_omega0.1 htail
      refine ⟨n, ?_⟩
      have hxn : x = base + (n : Ordinal.{u}) := by
        rw [← he, Ordinal.add_sub_cancel_of_le hb]
      rw [hxn]
      exact add_lt_add_right (by exact_mod_cast Nat.lt_succ_self n) base
    · exact ⟨0, hb.trans (hqs 0).1⟩
  obtain ⟨V, hV, hbank⟩ := eventualSmallBank (zero_le.trans_lt hbt) (fun _ hw => hw.1) hgen
  apply attain_limit_block_of_small_bank B Ordinal.omega0_pos Ordinal.isPrincipal_add_omega0
    hbt qs hqs hcof hdown V hV (fun r _ hs => hbank (T r) hs) hh hcover
  intro A hA n
  let S' := capSources S
  let T' := capTargets T A
  let allowed' := capLengths allowed base
  have hd' (r : ρ ⊕ Unit) {s t} (hst : s ≤ t) (h : allowed' r t) : allowed' r s := by
    cases r with
    | inl r => exact hdown r hst h
    | inr r => exact hst.trans h
  have hz' (r : ρ ⊕ Unit) : allowed' r 0 := by
    cases r with
    | inl r => exact hzero r
    | inr r => exact zero_le
  have hcap : intervalAdmissible base S' T' allowed' h :=
    (cap_system_iff A).2 ⟨hh, cut_le_height hh.1 A⟩
  have hc' : coversEndpoints B S' T' allowed' h := by
    rintro t U ht ⟨j,hj,hjU⟩
    exact hcover t U ht ⟨j, ((cap_system_iff A).1 hj).1, hjU⟩
  obtain ⟨C,v,hv,hcv⟩ := finiteSuccessorAdvance B hd' hz' hcap hc' (n+1)
  obtain ⟨hv0,hvA⟩ := (cap_system_iff A).1 hv
  refine ⟨v,hv0,hvA,?_⟩
  rintro U ⟨j,hj,hjU⟩
  have hjU' := (cut_le_height hj.1 U).antisymm hjU
  obtain ⟨j',hj',hj'A,hj'U⟩ := cap_last_block_preserves_reach
    Ordinal.isPrincipal_add_omega0 Ordinal.omega0_pos hdown hj U A hjU' (hA j hj)
  have ha' : intervalAdmissible top S' T' allowed' j' := (cap_system_iff A).2 ⟨hj',hj'A⟩
  have hr' : reaches top S' T' allowed' (qs n) U :=
    ⟨j', ha', (hqs n).2.le.trans_eq hj'U.symm⟩
  have hre := trunc_reaches hd' (le_refl (qs n)) hr'
  exact (cut_le_height hv0.1 U).antisymm (hcv _ U C.top_endpt hre)

theorem card_le_aleph0_below_omega_square {a : Ordinal.{u}}
    (ha : a < Ordinal.omega0 * Ordinal.omega0) : a.card ≤ Cardinal.aleph0 := by
  have h := Ordinal.card_le_card ha.le
  rwa [Ordinal.card_mul, Ordinal.card_omega0, Cardinal.aleph0_mul_aleph0] at h

theorem cappedSmall_nil {ι ρ : Type*} (a t : Ordinal.{u})
    (S T : ρ → Set ι) (allowed : ρ → Ordinal.{u} → Prop) :
    cappedSmall a S T allowed [] t =
      (fun (U : Set ι) => ∀ j, intervalAdmissible a S T allowed j → cut j U < t) := by
  funext U
  apply propext
  simp [cappedSmall, underCaps]

def omegaSmall {ι ρ : Type*} (a : Ordinal.{u}) (S T : ρ → Set ι)
    (allowed : ρ → Ordinal.{u} → Prop) : Prop :=
  ∀ k : ℕ, 0 < k → Ordinal.omega0 * (k : Ordinal.{u}) ≤ a →
    CountablyGeneratedSmall (cappedSmall a S T allowed [] (Ordinal.omega0 * (k : Ordinal.{u})))

theorem omegaSmall_lowerHeight {ι ρ : Type*} {a b : Ordinal.{u}}
    {S T : ρ → Set ι} {allowed : ρ → Ordinal.{u} → Prop}
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s)
    (h : omegaSmall a S T allowed) (hba : b ≤ a) : omegaSmall b S T allowed := by
  intro k hk ht
  rw [cappedSmall_lowerHeight hdown hba ht []]
  exact h k hk (ht.trans hba)

theorem attainEveryEndpointBelowOmegaSquare {ι : Type v} {ρ : Type w}
    (a : Ordinal.{u}) (S T : ρ → Set ι) (allowed : ρ → Ordinal.{u} → Prop)
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s) (hzero : ∀ r, allowed r 0) :
    a < Ordinal.omega0 * Ordinal.omega0 → omegaSmall a S T allowed →
    ∀ B : BlockTape a, ∃ v, intervalAdmissible a S T allowed v ∧
      coversEndpoints B S T allowed v := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ha hs B
    cases B with
    | zero =>
      refine ⟨fun _ => 0, ⟨fun _ => le_rfl, ?_⟩, ?_⟩
      · intro r
        simp only [cut_zero, tail, Ordinal.sub_self]
        exact hzero r
      · intro q A hq _
        change q = 0 at hq
        simp only [hq, zero_le]
    | @append base B len hlen hp =>
      have hbt : base < base + len := by
        simpa only [add_zero] using add_lt_add_right hlen base
      obtain ⟨v, hv, hcv⟩ := ih base hbt (hbt.trans ha)
        (omegaSmall_lowerHeight hdown hs hbt.le) B
      rcases principal_below_omega_square hp hlen ((self_le_add_left _ _).trans_lt ha)
        with rfl | rfl
      · exact attain_successor_block B hdown hzero hv hcv
      · have hl := Ordinal.isSuccLimit_add base (Ordinal.isSuccLimit_omega0 : IsSuccLimit (Ordinal.omega0 : Ordinal.{u}))
        obtain ⟨k,hk,he⟩ := limit_below_omega_square hl ha
        have hg := hs k hk he.ge
        rw [← he, cappedSmall_nil] at hg
        exact attainLimitOmegaWithOriginalBank B hdown hzero hv hcv hg

/-- Book Theorem 1.5.2 (intro:small), below the second power of omega.
Only the original ideals at positive finite multiples of omega enter.
All cap systems in the forward construction are advanced from their
automatic cap at the preceding block by finitely many successor steps. -/
theorem extremalBelowOmegaSquare {ι : Type v} {ρ : Type w}
    (a : Ordinal.{u}) (ha : a < Ordinal.omega0 * Ordinal.omega0)
    (S T : ρ → Set ι) (allowed : ρ → Ordinal.{u} → Prop)
    (hdown : ∀ r {s t}, s ≤ t → allowed r t → allowed r s) (hzero : ∀ r, allowed r 0) :
    (∃ v, intervalAdmissible a S T allowed v ∧ ∀ U,
      tail a (cut v U) = minResidual (intervalAdmissible a S T allowed) a U) ↔
      omegaSmall a S T allowed := by
  constructor
  · rintro ⟨v,hv,hopt⟩ k hk ht
    let t := Ordinal.omega0 * (k : Ordinal.{u})
    have htlim : IsSuccLimit t := Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (by exact_mod_cast hk)
    have hStrict := strict_omega_multiple ha k hk ht
    let w (i : ι) := min (v i) t
    have hw : intervalAdmissible t S T allowed w := admissible_truncate hdown hv
    rw [← cappedSmall_lowerHeight hdown ht le_rfl [], cappedSmall_nil]
    apply countablyGeneratedSmall_of_universal_top
      (countable_Iio_of_le (countable_Iio_of_card_le (card_le_aleph0_below_omega_square ha)) ht)
      htlim (intervalAdmissible t S T allowed) w hw.1 hw
    intro U hr
    have hr' : reaches a S T allowed t U := by
      obtain ⟨j,hj,hjU⟩ := hr
      exact ⟨j,⟨fun i => (hj.1 i).trans ht, hj.2⟩,hjU⟩
    change t ≤ cut (fun i => min (v i) t) U
    rw [cut_truncate hv.1]
    exact le_min (extremal_reaches_strict hopt hStrict U hr') le_rfl
  · intro hs
    obtain ⟨B⟩ := existsBlockTape a
    obtain ⟨v,hv,hcov⟩ := attainEveryEndpointBelowOmegaSquare a S T allowed hdown hzero ha hs B
    exact ⟨v,hv, extremal_of_coversEndpoints B hv hcov⟩

end
end InvariantsUniversality.Chapter1
