import HostScott
import HostRoster
import HostLayerColor

/-!
# A fixed finite-arity reader on bounded Scott layers

For §3.3.1 (the fixed host reader only), see `ScottPalette.fixed`.
`Scott.jointCode` takes its anchor as a measurable variable. The reader tests
shared witnesses for whole columns directly with `Scott.Approx`. The theorem
`ScottPalette.reader_fiber` identifies the result with the meet closure of the
coded ranges for any common anchor, whether or not it occurs in the tuple.

`ScottPalette.reader_pair_ne_full` recovers the given binary color.
`ScottPalette.list_host` proves realization on the injective-list host. This
module does not assert canonization or realization on every copy.
-/

/-! ## Joint real codes for words -/

namespace InvariantsUniversality.HomogeneousHost.Scott

open Set Function MeasureTheory
open scoped Classical

private abbrev JointKey {I : Type*} [Preorder I] (i : I) := Probe ⊕ (Iio i × Word)

variable {X : Type*} {I : Type*} [LinearOrder I] [WellFoundedLT I]

/-- An atomic test or a one-point extension matched against an anchor word. -/
private def jointTest (M : X → Diagram) (i : I) (p x : X) (u : Word) : JointKey i → Prop
  | .inl z => test (M x) u z
  | .inr (j, w) => ∃ a : ℕ, Approx j.val (M x) (a :: u) (M p) w

variable [Countable I]

omit [WellFoundedLT I] in
private theorem jointKeys (i : I) : ∃ f : ℕ → JointKey i, Surjective f := by
  let _ : Nonempty (JointKey i) := ⟨.inl (.inl 0)⟩
  exact exists_surjective_nat (JointKey i)

/-- The enumeration depends only on the layer. Both the anchor and the point
are inputs to each bit, so no family of fixed-anchor readers is selected. -/
noncomputable def jointCode (M : X → Diagram) (i : I) (p x : X) (u : Word) (n : ℕ) : Bool :=
  decide (jointTest M i p x u ((jointKeys i).choose n))

private theorem jointTest_borel [MeasurableSpace X] {M : X → Diagram} (m : Measurable M)
    (i : I) (u : Word) (k : JointKey i) :
    MeasurableSet {z : X × X | jointTest M i z.1 z.2 u k} := by
  rcases k with t | ⟨j, w⟩
  · exact test_borel (m.comp measurable_snd) u t
  · change MeasurableSet {z : X × X | ∃ a : ℕ, Approx j.val (M z.2) (a :: u) (M z.1) w}
    exact exB fun a => approx_borel j.val (m.comp measurable_snd) (m.comp measurable_fst)
      (a :: u) w

theorem measurable_jointCode [MeasurableSpace X] {M : X → Diagram} (m : Measurable M)
    (i : I) : Measurable (fun z : X × X => jointCode M i z.1 z.2) := by
  refine measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr fun n => ?_
  let k := (jointKeys i).choose n
  have h := jointTest_borel m i u k
  refine measurable_to_countable' fun b => ?_
  change MeasurableSet {z : X × X | decide (jointTest M i z.1 z.2 u k) = b}
  cases b
  · simp only [decide_eq_false_iff_not]
    exact h.compl
  · simp only [decide_eq_true_eq]
    exact h

/-- Equality of the real codes detects exactly the node relation. Lower
inclusion into the anchor suffices for reconstructing the two extension moves. -/
theorem jointCode_eq_iff {M : X → Diagram} {i : I} {p x y : X}
    (hx : ∀ j, j < i → leLayer M j x p) (hy : ∀ j, j < i → leLayer M j y p)
    (u v : Word) :
    jointCode M i p x u = jointCode M i p y v ↔ Approx i (M x) u (M y) v := by
  rw [approx_eq]
  constructor
  · intro eq
    have same (k : JointKey i) : jointTest M i p x u k ↔ jointTest M i p y v k := by
      obtain ⟨n, rfl⟩ := (jointKeys i).choose_spec k
      have h := congrFun eq n
      unfold jointCode at h
      exact ⟨fun a => of_decide_eq_true (h.symm.trans (decide_eq_true a)),
        fun b => of_decide_eq_true (h.trans (decide_eq_true b))⟩
    refine ⟨fun z => same (.inl z), fun j => ⟨?_, ?_⟩⟩
    · intro a
      obtain ⟨w, aw⟩ := hx j.val j.property (a :: u)
      obtain ⟨b, bw⟩ := (same (.inr (j, w))).mp ⟨a, aw⟩
      exact ⟨b, approx_trans aw (approx_symm bw)⟩
    · intro b
      obtain ⟨w, bw⟩ := hy j.val j.property (b :: v)
      obtain ⟨a, aw⟩ := (same (.inr (j, w))).mpr ⟨b, bw⟩
      exact ⟨a, approx_trans aw (approx_symm bw)⟩
  · rintro ⟨atom, moves⟩
    have same (k : JointKey i) : jointTest M i p x u k ↔ jointTest M i p y v k := by
      rcases k with z | ⟨j, w⟩
      · exact atom z
      constructor
      · rintro ⟨a, aw⟩
        obtain ⟨b, ab⟩ := (moves j).1 a
        exact ⟨b, approx_trans (approx_symm ab) aw⟩
      · rintro ⟨b, bw⟩
        obtain ⟨a, ab⟩ := (moves j).2 b
        exact ⟨a, approx_trans ab bw⟩
    funext n
    exact congrArg (fun q : Prop => decide q) (propext (same ((jointKeys i).choose n)))

/-- Test membership of one and the same node in each of the tuple ranges. -/
theorem jointCode_mem_iff {M : X → Diagram} {i : I} {p x y : X}
    (hx : ∀ j, j < i → leLayer M j x p) (hy : ∀ j, j < i → leLayer M j y p)
    (u : Word) : jointCode M i p x u ∈ range (jointCode M i p y) ↔
      ∃ v, Approx i (M x) u (M y) v := by
  exact exists_congr fun v => eq_comm.trans (jointCode_eq_iff hx hy u v)

theorem jointCode_subset_iff {M : X → Diagram} {i : I} {p x y : X}
    (hx : ∀ j, j < i → leLayer M j x p) (hy : ∀ j, j < i → leLayer M j y p) :
    leLayer M i x y ↔ range (jointCode M i p x) ⊆ range (jointCode M i p y) := by
  constructor
  · rintro h _ ⟨u, rfl⟩
    exact (jointCode_mem_iff hx hy u).mpr (h u)
  · intro sub u
    exact (jointCode_mem_iff hx hy u).mp (sub (mem_range_self u))

end InvariantsUniversality.HomogeneousHost.Scott

/-! ## Finite families and the action on positions -/

namespace InvariantsUniversality.HomogeneousHost.ScottPalette
open Set Function MeasureTheory
open scoped Classical

variable {n : ℕ} {X : Type*}

/-- Candidate families on the finite set of positions. -/
abbrev Family (n : ℕ) := Set (Set (Fin n))

def Closed (H : Family n) : Prop :=
  ∅ ∈ H ∧ univ ∈ H ∧ ∀ a ∈ H, ∀ b ∈ H, a ∩ b ∈ H

def IsPalette (H : Family n) : Prop :=
  Closed H ∧ ∀ a b : Fin n, (∀ d ∈ H, a ∈ d ↔ b ∈ d) → a = b

abbrev Palette (n : ℕ) := {H : Family n // IsPalette H}

def hull (F : Family n) : Family n :=
  {d | ∀ H : Family n, Closed H → F ⊆ H → d ∈ H}

def shape {A : Type*} (T : Fin n → Set A) : Family n :=
  hull (range (fun z => {a | z ∈ T a}))

def relabel (σ : Equiv.Perm (Fin n)) (H : Family n) : Family n :=
  {d | σ.symm ⁻¹' d ∈ H}

def Distinct (E : Setoid X) (x : Fin n → X) : Prop :=
  ∀ a b, E.r (x a) (x b) → a = b

theorem relabel_palette (σ : Equiv.Perm (Fin n)) {H : Family n} (h : IsPalette H) :
    IsPalette (relabel σ H) := by
  refine ⟨⟨h.1.1, h.1.2.1, fun a ha b hb => h.1.2.2 _ ha _ hb⟩, ?_⟩
  intro a b same
  apply σ.injective
  apply h.2
  intro d hd
  exact same (σ ⁻¹' d) (by simpa [relabel, preimage_preimage] using hd)

end InvariantsUniversality.HomogeneousHost.ScottPalette

/-! ## The fixed reader on host tuples -/

namespace InvariantsUniversality.HomogeneousHost.ScottPalette

open Set Function MeasureTheory Scott
open scoped Classical

variable {n : ℕ} {X I : Type*} [LinearOrder I] [WellFoundedLT I]

/-- One word at one position supplies the same node for every membership test. -/
def column (M : X → Diagram) (i : I) (x : Fin n → X) (a : Fin n) (u : Word) : Set (Fin n) :=
  {b | ∃ v, Approx i (M (x a)) u (M (x b)) v}

def layerShape (M : X → Diagram) (i : I) (x : Fin n → X) : Family n :=
  hull {d | ∃ a u, column M i x a u = d}

def Agree (M : X → Diagram) (i : I) (x : Fin n → X) : Prop :=
  ∀ a b, hostLayerAgreement (leLayer M) i (x a) (x b)

def First (M : X → Diagram) (i : I) (x : Fin n → X) : Prop :=
  (∀ j : Iio i, Agree M j.val x) ∧ ¬ Agree M i x

def Separated (M : X → Diagram) (i : I) (x : Fin n → X) : Prop :=
  ∀ a b, hostLayerAgreement (leLayer M) i (x a) (x b) → a = b

/-- The least differing layer is unique. If there is no such layer or some
positions tie there, the implication is vacuous for every subset. -/
def reader (M : X → Diagram) (x : Fin n → X) : Family n :=
  {d | ∀ i : I, First M i x → Separated M i x → d ∈ layerShape M i x}

end InvariantsUniversality.HomogeneousHost.ScottPalette

/-! ## Borel tests on representatives -/

namespace InvariantsUniversality.HomogeneousHost.ScottPalette

open Set Function MeasureTheory Scott
open scoped Classical

variable {X I : Type*} [LinearOrder I] [WellFoundedLT I] [MeasurableSpace X] [Countable I]
  {M : X → Diagram} (m : Measurable M)

include m

/-- Each position tests existence of a matching word in the same approximation. -/
theorem measurable_column (i : I) {n : ℕ} (a : Fin n) (u : Word) :
    Measurable (fun x : Fin n → X => column M i x a u) := by
  refine measurable_set_iff.mpr fun b => measurableSet_setOfPred.mp ?_
  exact exB fun v => approx_borel i (m.comp (measurable_pi_apply a))
    (m.comp (measurable_pi_apply b)) u v

/-- Enumerate all occupied columns before applying the finite meet closure. -/
theorem measurable_layerShape (i : I) (n : ℕ) :
    Measurable (layerShape M i : (Fin n → X) → Family n) := by
  apply (measurable_of_countable (hull (n := n))).comp
    (f := fun x : Fin n → X => {d | ∃ a u, column M i x a u = d})
  refine measurable_set_iff.mpr fun d => measurableSet_setOfPred.mp ?_
  exact exB fun a => exB fun u => (measurable_column m i a u) (measurableSet_singleton d)

theorem agreementAt_borel (i : I) {n : ℕ} (a b : Fin n) :
    MeasurableSet {x : Fin n → X | hostLayerAgreement (leLayer M) i (x a) (x b)} :=
  (hostLayerAgreement_borel (leLayer M) (layer_borel m) i).preimage
    (f := fun x : Fin n → X => (x a, x b))
    ((measurable_pi_apply a).prodMk (measurable_pi_apply b))

theorem agree_borel (i : I) (n : ℕ) :
    MeasurableSet {x : Fin n → X | Agree M i x} :=
  allB fun a => allB fun b => agreementAt_borel m i a b

theorem first_borel (i : I) (n : ℕ) :
    MeasurableSet {x : Fin n → X | First M i x} :=
  (allB fun j : Iio i => agree_borel m j.val n).inter (agree_borel m i n).compl

theorem separated_borel (i : I) (n : ℕ) :
    MeasurableSet {x : Fin n → X | Separated M i x} :=
  allB fun a => allB fun b =>
    (agreementAt_borel m i a b).imp (constB (Y := Fin n → X) (a = b))

theorem measurable_reader (n : ℕ) :
    Measurable (reader M (I := I) : (Fin n → X) → Family n) := by
  refine measurable_set_iff.mpr fun d => measurableSet_setOfPred.mp ?_
  apply allB
  intro i
  exact (first_borel m i n).imp ((separated_borel m i n).imp
    ((measurable_layerShape m i n) (measurableSet_mem d)))

theorem reader_fiber_borel {n : ℕ} (H : Family n) :
    MeasurableSet {x : Fin n → X | reader M (I := I) x = H} :=
  (measurable_reader m (I := I) n) (measurableSet_singleton H)

end InvariantsUniversality.HomogeneousHost.ScottPalette

/-! ## The least layer and the common-fiber identity -/

namespace InvariantsUniversality.HomogeneousHost.ScottPalette
open Set Function MeasureTheory Scott
open scoped Classical

variable {n : ℕ} {X A : Type*}

theorem hull_closed (F : Family n) : Closed (hull F) :=
  ⟨fun _ h _ => h.1, fun _ h _ => h.2.1,
    fun _ ha _ hb H h s => h.2.2 _ (ha H h s) _ (hb H h s)⟩

theorem shape_valid {T : Fin n → Set A} (inj : Injective T) : IsPalette (shape T) := by
  refine ⟨hull_closed _, fun a b h => inj (Set.ext fun z => ?_)⟩
  exact h {k | z ∈ T k} (fun _ _ s => s (mem_range_self z))

theorem full_valid : IsPalette (univ : Family n) :=
  ⟨⟨trivial, trivial, fun _ _ _ _ => trivial⟩, fun a b h =>
    ((h {b} (mem_univ _)).mpr (mem_singleton b) : a = b)⟩

theorem shape_small (T : Fin n → Set A) (hn : n ≤ 1) : shape T = univ := by
  refine eq_univ_of_forall fun d H h _ => ?_
  rcases d.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact h.1
  have e : d = univ := eq_univ_of_forall fun b => (show a = b by omega) ▸ ha
  rw [e]
  exact h.2.1

theorem shape_permute (T : Fin n → Set A) (σ : Equiv.Perm (Fin n)) :
    shape (T ∘ σ) = relabel σ (shape T) := by
  have one (U : Fin n → Set A) (τ : Equiv.Perm (Fin n)) {d : Set (Fin n)}
      (hd : d ∈ shape U) : τ ⁻¹' d ∈ shape (U ∘ τ) := by
    intro H h s
    apply hd (relabel τ.symm H) ⟨h.1, h.2.1, fun _ ha _ hb => h.2.2 _ ha _ hb⟩
    rintro _ ⟨z, rfl⟩
    exact s (mem_range_self z)
  ext d
  change d ∈ shape (T ∘ σ) ↔ σ.symm ⁻¹' d ∈ shape T
  constructor
  · intro h
    simpa [comp_def] using one (T ∘ σ) σ.symm h
  · intro h
    simpa [preimage_preimage] using one T σ h

variable {I : Type*} [LinearOrder I] [WellFoundedLT I]
variable {M : X → Diagram} {i : I} {p : X} {x y : Fin n → X}

theorem agreement_refl (M : X → Diagram) (i : I) (a : X) :
    hostLayerAgreement (leLayer M) i a a := by
  have r : leLayer M i a a := fun u =>
    ⟨_, approx_iso i (Equiv.refl _) (M := M a) (N := M a) (by simp) u⟩
  exact ⟨r, r⟩

theorem first_unique {k : I} (hi : First M i x) (hk : First M k x) : i = k := by
  rcases lt_trichotomy i k with h | h | h
  · exact (hi.2 (hk.1 ⟨i, h⟩)).elim
  · exact h
  · exact (hk.2 (hi.1 ⟨k, h⟩)).elim

theorem first_exists (h : ∃ i : I, ¬Agree M i x) : ∃! i : I, First M i x := by
  obtain ⟨i, hi, min⟩ := wellFounded_lt.has_min {i : I | ¬Agree M i x} h
  have f : First M i x := ⟨fun j => Classical.byContradiction fun g => min j.val g j.property, hi⟩
  exact ⟨i, f, fun _ g => first_unique g f⟩

theorem reader_first (hi : First M i x) (s : Separated M i x) :
    reader (I := I) M x = layerShape M i x := by
  ext d
  refine ⟨fun h => h i hi s, ?_⟩
  intro hd k hk _
  exact first_unique hi hk ▸ hd

theorem reader_tie (hi : First M i x) (s : ¬Separated M i x) :
    reader (I := I) M x = univ := by
  refine eq_univ_of_forall fun _ k hk sep => ?_
  exact (s (first_unique hk hi ▸ sep)).elim

theorem reader_no_difference (same : ∀ i : I, Agree M i x) :
    reader (I := I) M x = univ :=
  eq_univ_of_forall fun _ i hi _ => (hi.2 (same i)).elim

theorem reader_one (M : X → Diagram) (x : Fin 1 → X) :
    reader (I := I) M x = univ := by
  apply reader_no_difference
  intro i a b
  rw [Subsingleton.elim a b]
  exact agreement_refl M i (x b)

/-- An arbitrary common lower-layer fiber, with an external anchor allowed. -/
def Fiber (M : X → Diagram) (i : I) (p : X) (x : Fin n → X) : Prop :=
  ∀ a j, j < i → hostLayerAgreement (leLayer M) j (x a) p

theorem Fiber.lower (h : Fiber M i p x) : ∀ j : Iio i, Agree M j.val x := by
  intro j a b
  have ha := h a j.val j.property
  have hb := h b j.val j.property
  exact ⟨layer_trans M _ _ _ _ ha.1 hb.2, layer_trans M _ _ _ _ hb.1 ha.2⟩

theorem First.fiber (hi : First M i x) (b : Fin n) : Fiber M i (x b) x :=
  fun a j hj => hi.1 ⟨j,hj⟩ a b

variable [Countable I]

def ranges (M : X → Diagram) (i : I) (p : X) (x : Fin n → X) (a : Fin n) : Set (ℕ → Bool) :=
  range (jointCode M i p (x a))

/-- Full simultaneous incidence, including negative coordinates. -/
theorem column_eq (h : Fiber M i p x) (a : Fin n) (u : Word) :
    column M i x a u = {b | jointCode M i p (x a) u ∈ ranges M i p x b} :=
  Set.ext fun b => (jointCode_mem_iff (fun j hj => (h a j hj).1)
    (fun j hj => (h b j hj).1) u).symm

theorem agreement_iff (h : Fiber M i p x) (a b : Fin n) :
    hostLayerAgreement (leLayer M) i (x a) (x b) ↔
      ranges M i p x a = ranges M i p x b := by
  have sub (c d : Fin n) : leLayer M i (x c) (x d) ↔ ranges M i p x c ⊆ ranges M i p x d :=
    jointCode_subset_iff (fun j hj => (h c j hj).1) (fun j hj => (h d j hj).1)
  exact ((sub a b).and (sub b a)).trans le_antisymm_iff.symm

theorem separated_iff (h : Fiber M i p x) :
    Separated M i x ↔ Injective (ranges M i p x) :=
  ⟨fun s a b e => s a b ((agreement_iff h a b).mpr e),
    fun inj a b e => inj ((agreement_iff h a b).mp e)⟩

/-- A real outside every range contributes only the already included empty column. -/
theorem layerShape_eq (h : Fiber M i p x) :
    layerShape M i x = shape (ranges M i p x) := by
  refine Subset.antisymm ?_ ?_
  · intro d hd H closed sub
    apply hd H closed
    rintro _ ⟨a, u, rfl⟩
    rw [column_eq h]
    exact sub (mem_range_self _)
  · intro d hd H closed sub
    apply hd H closed
    rintro _ ⟨z, rfl⟩
    change {b | z ∈ ranges M i p x b} ∈ H
    rcases ({b | z ∈ ranges M i p x b} : Set (Fin n)).eq_empty_or_nonempty with e | ⟨a, ha⟩
    · rw [e]
      exact closed.1
    · obtain ⟨u, rfl⟩ := ha
      exact sub ⟨a, u, column_eq h a u⟩

theorem first_of_injective (hn : 1 < n) (h : Fiber M i p x)
    (inj : Injective (ranges M i p x)) : First M i x := by
  refine ⟨h.lower, fun same => ?_⟩
  have e := (separated_iff h).mpr inj ⟨0, by omega⟩ ⟨1,hn⟩ (same _ _)
  exact Nat.zero_ne_one (congrArg Fin.val e)

/-- The fixed reader agrees with the shape on every common lower-layer fiber,
also for a singleton, whose shape necessarily consists of both endpoints. -/
theorem reader_fiber (h : Fiber M i p x) (inj : Injective (ranges M i p x)) :
    reader (I := I) M x = shape (ranges M i p x) := by
  rcases le_or_gt n 1 with hn | hn
  · rw [shape_small _ hn]
    apply reader_no_difference
    intro j a b
    rw [show a = b by omega]
    exact agreement_refl M j _
  · rw [reader_first (first_of_injective hn h inj) ((separated_iff h).mpr inj), layerShape_eq h]

theorem reader_valid (M : X → Diagram) (x : Fin n → X) :
    IsPalette (reader (I := I) M x) := by
  by_cases diff : ∃ i : I, ¬Agree M i x
  · obtain ⟨i, hi, _⟩ := first_exists diff
    by_cases s : Separated M i x
    · obtain ⟨a, _⟩ := not_forall.mp hi.2
      have h := hi.fiber a
      rw [reader_first hi s, layerShape_eq h]
      exact shape_valid ((separated_iff h).mp s)
    · rw [reader_tie hi s]
      exact full_valid
  · rw [reader_no_difference (not_exists_not.mp diff)]
    exact full_valid

end InvariantsUniversality.HomogeneousHost.ScottPalette

/-! ## Implications in a meet family -/

namespace InvariantsUniversality.HomogeneousHost.ScottPalette

open Set
open scoped Classical

variable {n : ℕ}

/-- Every column containing the first position also contains the second. -/
def Implies (H : Family n) (a b : Fin n) : Prop :=
  ∀ d ∈ H, a ∈ d → b ∈ d

def Comparable (H : Family n) (a b : Fin n) : Prop :=
  Implies H a b ∨ Implies H b a

/-- Passing from the columns to their meet closure preserves each implication. -/
theorem shape_implies_iff {A : Type*} (T : Fin n → Set A) (a b : Fin n) :
    Implies (shape T) a b ↔ T a ⊆ T b := by
  constructor
  · intro h z hz
    exact h {j | z ∈ T j} (fun _ _ incl => incl (mem_range_self z)) hz
  · intro sub d hd
    have cl : Closed {c : Set (Fin n) | a ∈ c → b ∈ c} :=
      ⟨fun ha => ha.elim, fun _ => mem_univ b, fun _ hu _ hv ha => ⟨hu ha.1, hv ha.2⟩⟩
    apply hd _ cl
    rintro _ ⟨z, rfl⟩ ha
    exact sub ha

theorem shape_comparable_iff {A : Type*} (T : Fin n → Set A) (a b : Fin n) :
    Comparable (shape T) a b ↔ T a ⊆ T b ∨ T b ⊆ T a :=
  or_congr (shape_implies_iff T a b) (shape_implies_iff T b a)

/-- In arity two, failure of both implications supplies both singleton columns. -/
theorem comparable_iff_ne_full {H : Family 2} (h : IsPalette H) {a b : Fin 2} (ne : a ≠ b) :
    Comparable H a b ↔ H ≠ univ := by
  constructor
  · rintro (ab | ba) rfl
    · exact ne (ab {a} (mem_univ _) rfl).symm
    · exact ne (ba {b} (mem_univ _) rfl)
  · intro diff
    by_contra nc
    have witness (i j : Fin 2) (no : ¬ Implies H i j) : ∃ d ∈ H, i ∈ d ∧ j ∉ d := by
      unfold Implies at no
      push Not at no
      exact no
    obtain ⟨u, hu, au, bu⟩ := witness a b (fun ab => nc (.inl ab))
    obtain ⟨v, hv, bv, av⟩ := witness b a (fun ba => nc (.inr ba))
    apply diff
    apply eq_univ_of_forall
    intro d
    have copy (c : Set (Fin 2)) (hc : c ∈ H) (ha : a ∈ d ↔ a ∈ c)
        (hb : b ∈ d ↔ b ∈ c) : d ∈ H := by
      have eq : d = c := by
        ext i
        rcases (show i = a ∨ i = b by omega) with rfl | rfl
        · exact ha
        · exact hb
      exact eq.symm ▸ hc
    by_cases ad : a ∈ d <;> by_cases bd : b ∈ d
    · exact copy univ h.1.2.1 (iff_of_true ad (mem_univ _)) (iff_of_true bd (mem_univ _))
    · exact copy u hu (iff_of_true ad au) (iff_of_false bd bu)
    · exact copy v hv (iff_of_false ad av) (iff_of_true bd bv)
    · exact copy ∅ h.1.1 (iff_of_false ad (notMem_empty _)) (iff_of_false bd (notMem_empty _))

end InvariantsUniversality.HomogeneousHost.ScottPalette

/-! ## Permutation quotients of distinct inputs and of colors -/

namespace InvariantsUniversality.HomogeneousHost.ScottPalette

open Set Function MeasureTheory
open scoped Classical

variable {X : Type*} {n : ℕ}

/-- Unordered distinct tuples of classes, presented entirely on representatives. -/
def tupleOrbit (E : Setoid X) (n : ℕ) : Setoid {x : Fin n → X // Distinct E x} where
  r x y := ∃ σ : Equiv.Perm (Fin n), ∀ a, E.r (x.val (σ a)) (y.val a)
  iseqv := by
    refine ⟨fun x => ⟨Equiv.refl _, fun a => E.refl (x.val a)⟩, ?_, ?_⟩
    · rintro x y ⟨σ, h⟩
      exact ⟨σ.symm, fun a => E.symm (by simpa using h (σ.symm a))⟩
    · rintro x y z ⟨σ, h⟩ ⟨τ, k⟩
      exact ⟨τ.trans σ, fun a => E.trans (h (τ a)) (k a)⟩

/-- Colors are identified precisely up to a permutation of the positions. -/
def paletteOrbit (n : ℕ) : Setoid (Palette n) where
  r H K := ∃ σ : Equiv.Perm (Fin n), relabel σ H.val = K.val
  iseqv := by
    refine ⟨fun H => ⟨Equiv.refl _, rfl⟩, ?_, ?_⟩
    · rintro H K ⟨σ, h⟩
      refine ⟨σ.symm, ?_⟩
      rw [← h]
      ext d
      simp [relabel, preimage_preimage]
    · rintro H K L ⟨σ, h⟩ ⟨τ, k⟩
      exact ⟨τ.trans σ, (congrArg (relabel τ) h).trans k⟩

abbrev Unordered (E : Setoid X) (n : ℕ) := Quotient (tupleOrbit E n)
abbrev Orbit (n : ℕ) := Quotient (paletteOrbit n)

variable (E : Setoid X) (R : (Fin n → X) → Family n)
  (hvalid : ∀ x, IsPalette (R x))
  (hinv : ∀ x y, (∀ a, E.r (x a) (y a)) → R x = R y)
  (hperm : ∀ x (σ : Equiv.Perm (Fin n)), R (x ∘ σ) = relabel σ (R x))

/-- The same fixed reader on unordered inputs, with values in the orbit palette. -/
def descend : Unordered E n → Orbit n :=
  Quotient.lift (fun x => Quotient.mk (paletteOrbit n) ⟨R x.val, hvalid x.val⟩) (by
    rintro x y ⟨σ, h⟩
    exact Quotient.sound ⟨σ, (hperm x.val σ).symm.trans (hinv _ _ h)⟩)

theorem descend_mk (x : {x : Fin n → X // Distinct E x}) :
    descend E R hvalid hinv hperm (Quotient.mk _ x) =
      Quotient.mk (paletteOrbit n) ⟨R x.val, hvalid x.val⟩ :=
  rfl

theorem descend_eq_iff (x y : {x : Fin n → X // Distinct E x}) :
    descend E R hvalid hinv hperm (Quotient.mk _ x) =
      descend E R hvalid hinv hperm (Quotient.mk _ y) ↔
      ∃ σ : Equiv.Perm (Fin n), relabel σ (R x.val) = R y.val :=
  Quotient.eq

/-- The quotient σ-algebra on inputs and the discrete finite orbit palette suffice. -/
theorem measurable_descend [MeasurableSpace X] (mR : Measurable R) :
    Measurable (descend E R hvalid hinv hperm) :=
  measurable_from_quotient.mpr
    (measurable_quotient_mk''.comp (mR.comp measurable_subtype_coe).subtype_mk)

theorem surjective_descend
    (onto : ∀ H, IsPalette H → ∃ x, Distinct E x ∧ R x = H) :
    Surjective (descend E R hvalid hinv hperm) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ H =>
    obtain ⟨x, hx, e⟩ := onto H.val H.property
    exact ⟨Quotient.mk _ ⟨x, hx⟩, Quotient.sound ⟨Equiv.refl _, e⟩⟩

end InvariantsUniversality.HomogeneousHost.ScottPalette

/-! ## Realization by infinite sets and by enumerations -/

namespace InvariantsUniversality.HomogeneousHost.ScottPalette
open Set Function
open scoped Classical

variable {n : ℕ}

/-- Give every allowed column its own infinite pool of Cantor reals.
The full column makes every row infinite, and separation distinguishes rows. -/
theorem realize {H : Family n} (h : IsPalette H) :
    ∃ T : Fin n → Set (ℕ → Bool), Injective T ∧
      (∀ a, (T a).Countable ∧ (T a).Infinite) ∧ shape T = H := by
  obtain ⟨f, hf⟩ := exists_injective_nat (H × ℕ)
  let e (p : H × ℕ) (k : ℕ) := decide (f p = k)
  have he : Injective e := by
    intro p q eq
    apply hf
    simpa [e] using congrFun eq (f q)
  let T (a : Fin n) := {z | ∃ p : H × ℕ, e p = z ∧ a ∈ p.1.val}
  have mem (a : Fin n) (p : H × ℕ) : e p ∈ T a ↔ a ∈ p.1.val := by
    refine ⟨?_, fun ha => ⟨p, rfl, ha⟩⟩
    rintro ⟨q, eq, hq⟩
    exact he eq ▸ hq
  refine ⟨T, ?_, ?_, Subset.antisymm ?_ ?_⟩
  · intro a b eq
    apply h.2 a b
    intro d hd
    let p : H × ℕ := (⟨d, hd⟩, 0)
    exact (mem a p).symm.trans (eq ▸ mem b p)
  · intro a
    refine ⟨(countable_range e).mono ?_, ?_⟩
    · rintro z ⟨p, rfl, _⟩
      exact mem_range_self p
    · let top : H := ⟨univ, h.1.2.1⟩
      have inj : Injective (fun k : ℕ => e (top, k)) :=
        fun _ _ eq => congrArg Prod.snd (he eq)
      apply (infinite_range_of_injective inj).mono
      rintro z ⟨k, rfl⟩
      exact (mem a (top, k)).mpr (mem_univ a)
  · intro d hd
    apply hd H h.1
    rintro _ ⟨z, rfl⟩
    change {a | z ∈ T a} ∈ H
    by_cases hz : z ∈ range e
    · obtain ⟨p, rfl⟩ := hz
      have occ : {a | e p ∈ T a} = p.1.val := Set.ext fun a => mem a p
      exact occ.symm ▸ p.1.property
    · have empty : {a | z ∈ T a} = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro a ⟨p, hp, _⟩
        exact hz ⟨p, hp⟩
      exact empty.symm ▸ h.1.1
  · intro d hd K _ sub
    let p : H × ℕ := (⟨d, hd⟩, 0)
    exact sub ⟨e p, Set.ext fun a => mem a p⟩

/-- The same realization presented by injective enumerations, with no blanks. -/
theorem realizeLists {H : Family n} (h : IsPalette H) :
    ∃ L : Fin n → ℕ → ℕ → Bool, (∀ a, Injective (L a)) ∧
      Injective (fun a => range (L a)) ∧ shape (fun a => range (L a)) = H := by
  obtain ⟨T, inj, rows, eq⟩ := realize h
  have enum (a : Fin n) : ∃ f : ℕ → ℕ → Bool, Injective f ∧ range f = T a := by
    let : Countable (T a) := (rows a).1.to_subtype
    let : Infinite (T a) := infinite_coe_iff.mpr (rows a).2
    obtain ⟨e⟩ : Nonempty (ℕ ≃ T a) := inferInstance
    refine ⟨fun k => (e k).val, Subtype.val_injective.comp e.injective, ?_⟩
    exact Subset.antisymm (by rintro _ ⟨k, rfl⟩; exact (e k).property)
      (fun z hz => ⟨e.symm ⟨z, hz⟩, by simp⟩)
  choose L il ranges using enum
  refine ⟨L, il, ?_⟩
  rw [show (fun a => range (L a)) = T from funext ranges]
  exact ⟨inj, eq⟩

end InvariantsUniversality.HomogeneousHost.ScottPalette

/-! ## Changing representatives and permuting positions -/

namespace InvariantsUniversality.HomogeneousHost.ScottPalette
open Set Function MeasureTheory Scott
open scoped Classical

variable {n : ℕ} {X I : Type*} [LinearOrder I] [WellFoundedLT I]
variable {M : X → Diagram} {i : I} {p : X} {x y : Fin n → X}

theorem agreement_trans {a b c : X}
    (h : hostLayerAgreement (leLayer M) i a b) (k : hostLayerAgreement (leLayer M) i b c) :
    hostLayerAgreement (leLayer M) i a c :=
  ⟨layer_trans M i _ _ _ h.1 k.1, layer_trans M i _ _ _ k.2 h.2⟩

/-- All ranks are compared with the *same* classifier. -/
def Classifies (E : Setoid X) (M : X → Diagram) : Prop :=
  ∀ a b, E.r a b ↔ ∀ i : I, hostLayerAgreement (leLayer M) i a b

variable {E : Setoid X}

theorem first_of_distinct (c : Classifies (I := I) E M) (hn : 1 < n) (d : Distinct E x) :
    ∃! i : I, First M i x := by
  apply first_exists
  by_contra! h
  have eq := d ⟨0,by omega⟩ ⟨1,hn⟩ ((c _ _).mpr fun i => h i _ _)
  exact Nat.zero_ne_one (congrArg Fin.val eq)

theorem first_transport (c : Classifies (I := I) E M) (σ : Equiv.Perm (Fin n))
    (h : ∀ a, E.r (x (σ a)) (y a)) : First M i x ↔ First M i y := by
  have e (a : Fin n) (j : I) := (c _ _).mp (h a) j
  have same (j : I) : Agree M j x ↔ Agree M j y := by
    constructor
    · intro hx a b
      exact agreement_trans (e a j).symm (agreement_trans (hx _ _) (e b j))
    · intro hy a b
      obtain ⟨a,rfl⟩ := σ.surjective a
      obtain ⟨b,rfl⟩ := σ.surjective b
      exact agreement_trans (e a j) (agreement_trans (hy _ _) (e b j).symm)
  exact and_congr (forall_congr' fun j : Iio i => same j.val) (not_congr (same i))

variable [Countable I]

/-- Transport the entire tuple using one anchor, without aligning words by
a selection of isomorphisms. -/
theorem ranges_transport (c : Classifies (I := I) E M) (σ : Equiv.Perm (Fin n))
    (h : ∀ a, E.r (x (σ a)) (y a)) (hy : Fiber M i p y) :
    Fiber M i p x ∧ ranges M i p y = ranges M i p x ∘ σ := by
  have e (a : Fin n) (j : I) := (c _ _).mp (h a) j
  have hx : Fiber M i p x := by
    intro b j hj
    obtain ⟨a, rfl⟩ := σ.surjective b
    exact agreement_trans (e a j) (hy a j hj)
  refine ⟨hx, funext fun a => Subset.antisymm ?_ ?_⟩
  · exact (jointCode_subset_iff (fun j hj => (hy a j hj).1)
      (fun j hj => (hx (σ a) j hj).1)).mp (e a i).2
  · exact (jointCode_subset_iff (fun j hj => (hx (σ a) j hj).1)
      (fun j hj => (hy a j hj).1)).mp (e a i).1

theorem reader_transport (c : Classifies (I := I) E M) (σ : Equiv.Perm (Fin n))
    (h : ∀ a, E.r (x (σ a)) (y a)) :
    reader (I := I) M y = relabel σ (reader (I := I) M x) := by
  have one {s t : Fin n → X} (τ : Equiv.Perm (Fin n)) (r : ∀ a, E.r (s (τ a)) (t a))
      {d : Set (Fin n)} (hd : d ∈ reader (I := I) M s) : τ ⁻¹' d ∈ reader (I := I) M t := by
    intro j first sep
    obtain ⟨a, _⟩ := not_forall.mp first.2
    have ht := first.fiber a
    obtain ⟨hs, eq⟩ := ranges_transport c τ r ht
    have inj := (separated_iff ht).mp sep
    rw [eq] at inj
    have inj' : Injective (ranges M j (t a) s) := by
      simpa [comp_def] using inj.comp τ.symm.injective
    rw [reader_fiber hs inj'] at hd
    rw [layerShape_eq ht, eq, shape_permute]
    change τ.symm ⁻¹' τ ⁻¹' d ∈ shape (ranges M j (t a) s)
    simpa [preimage_preimage] using hd
  ext d
  change d ∈ reader (I := I) M y ↔ σ.symm ⁻¹' d ∈ reader (I := I) M x
  constructor
  · exact one σ.symm (fun a => E.symm (by simpa using h (σ.symm a)))
  · intro hd
    simpa [preimage_preimage] using one σ h hd

theorem reader_invariant (c : Classifies (I := I) E M) (x y : Fin n → X)
    (h : ∀ a, E.r (x a) (y a)) :
    reader (I := I) M x = reader (I := I) M y :=
  (reader_transport (x := x) (y := y) c (Equiv.refl _) h).symm

theorem reader_permute (M : X → Diagram) (x : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    reader (I := I) M (x ∘ σ) = relabel σ (reader (I := I) M x) := by
  let S : Setoid X := ⟨fun a b => ∀ i : I, hostLayerAgreement (leLayer M) i a b,
    ⟨fun a i => agreement_refl M i a, fun h i => (h i).symm,
      fun h k i => agreement_trans (h i) (k i)⟩⟩
  exact reader_transport (E := S) (fun _ _ => Iff.rfl) σ (fun a => S.refl (x (σ a)))

end InvariantsUniversality.HomogeneousHost.ScottPalette

/-! ## Pair comparison and the simultaneous host theorem -/

namespace InvariantsUniversality.HomogeneousHost.ScottPalette
open Set Function MeasureTheory Scott
open scoped Classical

variable {n : ℕ} {X I : Type*} [LinearOrder I] [WellFoundedLT I] [Countable I]
variable {M : X → Diagram} {i : I} {p : X} {x : Fin n → X} {E : Setoid X}

/-- On a separated layer each implication reads the oriented inclusion. -/
theorem reader_implies (h : Fiber M i p x) (inj : Injective (ranges M i p x)) (a b : Fin n) :
    Implies (reader (I := I) M x) a b ↔ leLayer M i (x a) (x b) := by
  rw [reader_fiber h inj, shape_implies_iff]
  exact (jointCode_subset_iff (fun j hj => (h a j hj).1) (fun j hj => (h b j hj).1)).symm

theorem reader_comparable (h : Fiber M i p x) (inj : Injective (ranges M i p x))
    {a b : Fin n} (ne : a ≠ b) :
    Comparable (reader (I := I) M x) a b ↔
      hostFirstComparable (leLayer M (I := I)) (x a) (x b) := by
  have diff : ¬hostLayerAgreement (leLayer M) i (x a) (x b) :=
    fun e => ne ((separated_iff h).mpr inj _ _ e)
  rw [hostFirstComparable_at _ i (fun j hj => h.lower ⟨j,hj⟩ a b) diff]
  exact or_congr (reader_implies h inj a b) (reader_implies h inj b a)

omit [Countable I] in
/-- A first disagreement at two positions cannot be a tie. -/
theorem pair_separated {z : Fin 2 → X} (f : First M i z) : Separated M i z := by
  intro a b e
  by_contra ne
  apply f.2
  intro c d
  by_cases cd : c = d
  · rw [cd]
    exact agreement_refl M i _
  rcases (show (c = a ∧ d = b) ∨ (c = b ∧ d = a) by omega) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact e
  · exact e.symm

theorem reader_pair (c : Classifies (I := I) E M) {z : Fin 2 → X} (d : Distinct E z)
    {a b : Fin 2} (ne : a ≠ b) :
    Comparable (reader (I := I) M z) a b ↔
      hostFirstComparable (leLayer M (I := I)) (z a) (z b) := by
  obtain ⟨j, f, _⟩ := first_of_distinct c (by decide) d
  exact reader_comparable (f.fiber a) ((separated_iff (f.fiber a)).mp (pair_separated f)) ne

theorem reader_pair_ne_full (c : Classifies (I := I) E M) {z : Fin 2 → X} (d : Distinct E z)
    {a b : Fin 2} (ne : a ≠ b) :
    reader (I := I) M z ≠ univ ↔ hostFirstComparable (leLayer M (I := I)) (z a) (z b) :=
  (comparable_iff_ne_full (reader_valid M z) ne).symm.trans (reader_pair c d ne)

/-- The domain of distinct ordered presentations is itself Borel. -/
theorem distinct_borel [MeasurableSpace X] (mE : MeasurableSet {q : X × X | E.r q.1 q.2})
    (n : ℕ) : MeasurableSet {x : Fin n → X | Distinct E x} :=
  allB fun a => allB fun b =>
    (mE.preimage (f := fun x : Fin n → X => (x a, x b))
      ((measurable_pi_apply a).prodMk (measurable_pi_apply b))).imp
        (constB (Y := Fin n → X) (a = b))

def ordered (M : X → Diagram) (E : Setoid X) (n : ℕ) :
    {x : Fin n → X // Distinct E x} → Palette n :=
  fun x => ⟨reader (I := I) M x.val, reader_valid M x.val⟩

theorem measurable_ordered [MeasurableSpace X] (m : Measurable M) (E : Setoid X) (n : ℕ) :
    Measurable (ordered (I := I) M E n) :=
  ((measurable_reader (I := I) m n).comp measurable_subtype_coe).subtype_mk

def unordered (c : Classifies (I := I) E M) (n : ℕ) : Unordered E n → Orbit n :=
  descend E (reader (I := I) M) (reader_valid M) (reader_invariant c) (reader_permute M)

theorem unordered_mk (c : Classifies (I := I) E M) (z : {x : Fin n → X // Distinct E x}) :
    unordered c n (Quotient.mk _ z) = Quotient.mk (paletteOrbit n) (ordered (I := I) M E n z) :=
  rfl

theorem unordered_eq_iff (c : Classifies (I := I) E M) (z w : {x : Fin n → X // Distinct E x}) :
    unordered c n (Quotient.mk _ z) = unordered c n (Quotient.mk _ w) ↔
      ∃ σ : Equiv.Perm (Fin n), relabel σ (reader (I := I) M z.val) = reader (I := I) M w.val :=
  descend_eq_iff E _ _ _ _ z w

theorem measurable_unordered [MeasurableSpace X] (m : Measurable M)
    (c : Classifies (I := I) E M) (n : ℕ) : Measurable (unordered c n) :=
  measurable_descend E _ _ _ _ (measurable_reader m n)

theorem unordered_surjective (c : Classifies (I := I) E M)
    (onto : Surjective (ordered (I := I) M E n)) : Surjective (unordered c n) := by
  apply surjective_descend
  intro H h
  obtain ⟨x, e⟩ := onto ⟨H,h⟩
  exact ⟨x.val, x.property, congrArg Subtype.val e⟩

/-- One fixed choice of classifier and countable order serves every finite arity. -/
theorem fixed [MeasurableSpace X] [StandardBorelSpace X] (E : Setoid X)
    (mE : MeasurableSet {q : X × X | E.r q.1 q.2}) (cl : Classifiable E) :
    ∃ M : X → Diagram, Measurable M ∧ (∀ a b, E.r a b ↔ Isomorphic (M a) (M b)) ∧
    ∃ κ : Set Ordinal.{0}, ∃ _ : Countable κ, ∃ _ : WellFoundedLT (WithTop κ),
    ∃ c : Classifies (I := WithTop κ) E M, ∀ n : ℕ,
      Measurable (ordered (I := WithTop κ) M E n) ∧ Measurable (unordered c n) ∧
      (∀ x y : Fin n → X, (∀ a, E.r (x a) (y a)) →
        reader (I := WithTop κ) M x = reader (I := WithTop κ) M y) ∧
      (∀ x : Fin n → X, ∀ σ : Equiv.Perm (Fin n),
        reader (I := WithTop κ) M (x ∘ σ) = relabel σ (reader (I := WithTop κ) M x)) ∧
      (∀ (i : WithTop κ) p (x : Fin n → X), Fiber M i p x →
        Injective (ranges M i p x) → reader (I := WithTop κ) M x = shape (ranges M i p x)) := by
  obtain ⟨M, m, iso⟩ := cl
  obtain ⟨κ, ct, wf, c⟩ := layers E mE m iso
  exact ⟨M, m, iso, κ, ct, wf, c, fun n =>
    ⟨measurable_ordered m E n, measurable_unordered m c n, reader_invariant c,
      reader_permute M, fun _ _ _ => reader_fiber⟩⟩

end InvariantsUniversality.HomogeneousHost.ScottPalette

/-! ## The measurable minimum and exact incidence -/

namespace InvariantsUniversality.HomogeneousHost.ScottPalette
open Set Function MeasureTheory Scott
open scoped Classical

variable {n : ℕ} {X I : Type*} [LinearOrder I] [WellFoundedLT I]
  {M : X → Diagram} {i : I} {p : X} {x y : Fin n → X} {E : Setoid X}

/-- The actual minimum, with no sentinel rank when all layers agree. -/
noncomputable def leastLayer (M : X → Diagram) (x : Fin n → X) : Option I :=
  if h : ∃ i : I, ¬Agree M i x then
    some (wellFounded_lt.min {i : I | ¬Agree M i x} h)
  else none

theorem leastLayer_some :
    leastLayer M x = some i ↔ First M i x := by
  unfold leastLayer
  split
  · rename_i h
    have f : First M (wellFounded_lt.min {i : I | ¬Agree M i x} h) x :=
      ⟨fun j => Classical.byContradiction fun e =>
        wellFounded_lt.not_lt_min {i : I | ¬Agree M i x} (x := j.val) e j.property,
        wellFounded_lt.min_mem _ h⟩
    exact ⟨fun eq => Option.some.inj eq ▸ f, fun g => congrArg some (first_unique f g)⟩
  · rename_i h
    exact ⟨fun eq => (nomatch eq), fun f => (h ⟨i,f.2⟩).elim⟩

theorem leastLayer_none :
    leastLayer M x = (none : Option I) ↔ ∀ i : I, Agree M i x := by
  simp [leastLayer]

theorem leastLayer_transport (c : Classifies (I := I) E M) (σ : Equiv.Perm (Fin n))
    (h : ∀ a, E.r (x (σ a)) (y a)) : leastLayer (I := I) M x = leastLayer (I := I) M y := by
  have eq (j : I) : leastLayer M x = some j ↔ leastLayer M y = some j := by
    rw [leastLayer_some, leastLayer_some, first_transport c σ h]
  cases hx : leastLayer (I := I) M x with
  | some j => exact ((eq j).mp hx).symm
  | none =>
    cases hy : leastLayer (I := I) M y with
    | none => rfl
    | some j => exact hx.symm.trans ((eq j).mpr hy)

variable [Countable I]

theorem measurable_leastLayer [MeasurableSpace X] (m : Measurable M) (n : ℕ) :
    @Measurable (Fin n → X) (Option I) _ ⊤ (leastLayer M) := by
  let : MeasurableSpace (Option I) := ⊤
  refine measurable_to_countable' ?_
  rintro (_ | i)
  · change MeasurableSet {x : Fin n → X | leastLayer M x = (none : Option I)}
    simp only [leastLayer_none]
    exact allB fun i => agree_borel m i n
  · change MeasurableSet {x : Fin n → X | leastLayer M x = some i}
    simp only [leastLayer_some]
    exact first_borel m i n

/-- Nonempty Venn cells are detected by a single word and position,
with every positive and negative membership fixed simultaneously. -/
theorem occupied_iff (h : Fiber M i p x) {d : Set (Fin n)} (hd : d.Nonempty) :
    (∃ a u, column M i x a u = d) ↔
      ∃ z, ∀ b, z ∈ ranges M i p x b ↔ b ∈ d := by
  constructor
  · rintro ⟨a, u, rfl⟩
    exact ⟨jointCode M i p (x a) u, fun b => (Set.ext_iff.mp (column_eq h a u) b).symm⟩
  · rintro ⟨z,hz⟩
    obtain ⟨a, ha⟩ := hd
    obtain ⟨u, rfl⟩ := (hz a).mpr ha
    exact ⟨a, u, (column_eq h a u).trans (Set.ext hz)⟩

theorem reader_at_least (least : leastLayer M x = some i) (h : Fiber M i p x) :
    reader (I := I) M x =
      if Injective (ranges M i p x) then shape (ranges M i p x) else univ := by
  split
  · exact reader_fiber h ‹_›
  · exact reader_tie (leastLayer_some.mp least) (mt (separated_iff h).mp ‹_›)

end InvariantsUniversality.HomogeneousHost.ScottPalette

/-! ## Surjectivity from a shape realization -/

namespace InvariantsUniversality.HomogeneousHost.ScottPalette
open Set Function MeasureTheory Scott
open scoped Classical

variable {n : ℕ} {X I : Type*} [LinearOrder I] [WellFoundedLT I] [Countable I]
  {M : X → Diagram} {E : Setoid X}

/-- A shape-preserving realization in common lower fibers suffices for both
surjections. It need not identify the codes themselves with the input reals. -/
theorem surjective_of_fiber_shapes (c : Classifies (I := I) E M)
    (lift : ∀ L : Fin n → ℕ → ℕ → Bool, (∀ a, Injective (L a)) →
      Injective (fun a => range (L a)) →
      ∃ (i : I) (p : X) (x : Fin n → X), Fiber M i p x ∧
        shape (ranges M i p x) = shape (fun a => range (L a))) :
    Surjective (ordered (I := I) M E n) ∧ Surjective (unordered c n) := by
  suffices onto : Surjective (ordered (I := I) M E n) from ⟨onto, unordered_surjective c onto⟩
  intro H
  obtain ⟨L, inj, diff, eq⟩ := realizeLists H.property
  obtain ⟨i,p,x,h,s⟩ := lift L inj diff
  have valid : IsPalette (shape (ranges M i p x)) := (s.trans eq).symm ▸ H.property
  have unique : Injective (ranges M i p x) := by
    intro a b e
    apply valid.2
    intro d hd
    exact ⟨(shape_implies_iff _ a b).mpr e.subset d hd,
      (shape_implies_iff _ b a).mpr e.symm.subset d hd⟩
  have distinct : Distinct E x :=
    fun a b e => (separated_iff h).mpr unique a b ((c _ _).mp e i)
  exact ⟨⟨x, distinct⟩, Subtype.ext ((reader_fiber h unique).trans (s.trans eq))⟩

end InvariantsUniversality.HomogeneousHost.ScottPalette

/-! ## Realization on actual unary diagrams -/

namespace InvariantsUniversality.HomogeneousHost.ScottPalette
open Set Function Scott

/-- A sequence of real labels as unary relations on the universe ℕ. -/
def unaryDiagram (L : ℕ → ℕ → Bool) : Diagram := fun t =>
  match t with
  | [a] => L a
  | _ => fun _ => false

/-- Matching a finite word is precisely simultaneous membership of its labels. -/
theorem unary_match {L K : ℕ → ℕ → Bool} (hL : Injective L) (hK : Injective K)
    (u : Word) : (∃ v, Atomic (unaryDiagram L) u (unaryDiagram K) v) ↔
      ∀ a ∈ u, L a ∈ range K := by
  constructor
  · rintro ⟨v, hv⟩ a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have len : v.length = u.length := (hv (.inl u.length)).mp rfl
    have hi' : i < v.length := len.symm ▸ hi
    refine ⟨v[i], ?_⟩
    funext n
    apply Bool.eq_iff_iff.mpr
    simpa [test, unaryDiagram, hi, hi', atNum, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hi'] using (hv (.inr (.inr ([i], n)))).symm
  · intro labels
    let f := invFun K ∘ L
    have same (a : ℕ) (ha : a ∈ u) : K (f a) = L a := by
      obtain ⟨b, hb⟩ := labels a ha
      unfold f
      rw [comp_apply, ← hb, leftInverse_invFun hK b]
    refine ⟨u.map f, ?_⟩
    rintro (n | (⟨i, j⟩ | ⟨w, n⟩))
    · simp [test]
    · have lift (k : ℕ) : (u.map f)[k]?.map K = u[k]?.map L := by
        have eq : (u.map f).map K = u.map L := by
          rw [List.map_map]
          exact List.map_congr_left same
        rw [← List.getElem?_map, eq, List.getElem?_map]
      constructor
      · intro eq
        apply Option.map_injective hK
        rw [lift, lift, show u[i]? = u[j]? from eq]
      · intro eq
        apply Option.map_injective hL
        rw [← lift, ← lift, show (u.map f)[i]? = (u.map f)[j]? from eq]
    · simp only [test, List.length_map]
      apply and_congr_right
      intro valid
      rcases w with _ | ⟨i, _ | ⟨j, w⟩⟩
      · rfl
      · have hi : i < u.length := valid i (by simp)
        simp [unaryDiagram, atNum, List.getElem?_map, List.getElem?_eq_getElem hi,
          same _ (List.getElem_mem hi)]
      · rfl

end InvariantsUniversality.HomogeneousHost.ScottPalette

/-! ## The standard Borel list host -/

namespace InvariantsUniversality.HomogeneousHost.ScottPalette

open Scott Set Function MeasureTheory

/-- Injective enumerations of countably infinite sets of Cantor reals. -/
abbrev Lists := {L : ℕ → ℕ → Bool // Injective L}

def listE : Setoid Lists where
  r L K := range L.val = range K.val
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

def listM (L : Lists) : Diagram := unaryDiagram L.val

theorem lists_standard : StandardBorelSpace Lists := by
  suffices h : MeasurableSet {L : ℕ → ℕ → Bool | Injective L} from h.standardBorel
  change MeasurableSet {L : ℕ → ℕ → Bool | ∀ a b, L a = L b → a = b}
  refine allB fun a => allB fun b => ?_
  by_cases h : a = b
  · simp [h]
  · simp only [h, imp_false]
    exact (measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)).compl

theorem listE_borel : MeasurableSet {q : Lists × Lists | listE.r q.1 q.2} :=
  InvariantsUniversality.GregoryPairs.measurable_rawRangeSetoid.preimage
    (measurable_fst.subtype_coe.prodMk measurable_snd.subtype_coe)

theorem measurable_listM : Measurable listM := by
  refine measurable_pi_iff.mpr ?_
  rintro (_ | ⟨a, _ | ⟨b, t⟩⟩)
  · exact measurable_const
  · exact (measurable_pi_apply a).comp measurable_subtype_coe
  · exact measurable_const

theorem listM_classifies (L K : Lists) :
    listE.r L K ↔ Isomorphic (listM L) (listM K) := by
  change range L.val = range K.val ↔ _
  constructor
  · intro h
    let f := (Equiv.ofInjective L.val L.property).trans
      (Equiv.subtypeEquivRight (Set.ext_iff.mp h))
    let g := Equiv.ofInjective K.val K.property
    refine ⟨f.trans g.symm, ?_⟩
    rintro (_ | ⟨a, _ | ⟨b, t⟩⟩)
    · rfl
    · exact congrArg Subtype.val (g.apply_symm_apply (f a)).symm
    · rfl
  · rintro ⟨e, he⟩
    have eq : L.val = K.val ∘ e := funext fun a => he [a]
    exact (congrArg range eq).trans (e.surjective.range_comp K.val)

end InvariantsUniversality.HomogeneousHost.ScottPalette

/-! ## Surjectivity for the fixed reader on that host -/

namespace InvariantsUniversality.HomogeneousHost.ScottPalette
open Set Function MeasureTheory Scott
open scoped Classical

variable {I : Type*} [LinearOrder I] [WellFoundedLT I] {i : I} {n : ℕ}

/-- At the bottom rank, the actual approximation consists precisely of the probes. -/
theorem bottom_atomic (lo : ∀ j, ¬j < i) (P Q : Diagram) (u v : Word) :
    Approx i P u Q v ↔ Atomic P u Q v := by
  rw [approx_eq]
  exact ⟨And.left, fun h => ⟨h, fun j => (lo _ j.property).elim⟩⟩

theorem list_column (lo : ∀ j, ¬j < i) (x : Fin n → Lists) (a b : Fin n) (u : Word) :
    b ∈ column listM i x a u ↔ ∀ k ∈ u, (x a).val k ∈ range (x b).val :=
  (exists_congr fun v => bottom_atomic lo (listM (x a)) (listM (x b)) u v).trans
    (unary_match (x a).property (x b).property u)

/-- The columns from longer words are exactly finite intersections of
columns from individual labels. Singleton words recover all occupied columns. -/
theorem list_layerShape (lo : ∀ j, ¬j < i) (x : Fin n → Lists) :
    layerShape listM i x = shape (fun a => range (x a).val) := by
  refine Subset.antisymm ?_ ?_
  · intro d hd H closed sub
    apply hd H closed
    rintro _ ⟨a, u, rfl⟩
    induction u with
    | nil =>
      have e : column listM i x a [] = univ :=
        eq_univ_of_forall fun b => (list_column lo x a b []).mpr (by simp)
      rw [e]
      exact closed.2.1
    | cons k u ih =>
      have e : column listM i x a (k :: u) =
          {b | (x a).val k ∈ range (x b).val} ∩ column listM i x a u := by
        ext b
        simp only [list_column lo, List.forall_mem_cons, mem_inter_iff, mem_ofPred_eq]
      rw [e]
      exact closed.2.2 _ (sub (mem_range_self _)) _ ih
  · intro d hd H closed sub
    apply hd H closed
    rintro _ ⟨z, rfl⟩
    change {b | z ∈ range (x b).val} ∈ H
    rcases ({b | z ∈ range (x b).val} : Set (Fin n)).eq_empty_or_nonempty with e | ⟨a, ha⟩
    · rw [e]
      exact closed.1
    · obtain ⟨k, rfl⟩ := ha
      refine sub ⟨a, [k], Set.ext fun b => ?_⟩
      simp [list_column lo]

theorem list_reader [Nonempty I] (x : Fin n → Lists) (d : Distinct listE x) :
    reader (I := I) listM x = shape (fun a => range (x a).val) := by
  obtain ⟨i, _, min⟩ := wellFounded_lt.has_min (univ : Set I) univ_nonempty
  have lo (j) := min j (mem_univ _)
  have s : Separated listM i x := by
    intro a b h
    have inc (p q : Fin n) (e : leLayer listM i (x p) (x q)) :
        range (x p).val ⊆ range (x q).val := by
      rintro _ ⟨k, rfl⟩
      exact (list_column lo x p q [k]).mp (e [k]) k (by simp)
    exact d a b (Subset.antisymm (inc a b h.1) (inc b a h.2))
  rcases le_or_gt n 1 with hn | hn
  · rw [shape_small _ hn]
    apply reader_no_difference
    intro j a b
    rw [show a = b by omega]
    exact agreement_refl listM j _
  · have first : First listM i x := by
      refine ⟨fun j => (lo _ j.property).elim, fun same => ?_⟩
      exact Nat.zero_ne_one (congrArg Fin.val (s ⟨0,by omega⟩ ⟨1,hn⟩ (same _ _)))
    rw [reader_first first s, list_layerShape lo]

theorem list_ordered_surjective [Countable I] [Nonempty I] (n : ℕ) :
    Surjective (ordered (I := I) listM listE n) := by
  intro H
  obtain ⟨L, inj, diff, eq⟩ := realizeLists H.property
  let x (a : Fin n) : Lists := ⟨L a, inj a⟩
  have d : Distinct listE x := fun _ _ h => diff h
  exact ⟨⟨x, d⟩, Subtype.ext ((list_reader (I := I) x d).trans eq)⟩

/-- For this concrete host, the same bounded classifier realizes the entire
ordered and unordered palettes in all arities. -/
theorem list_host :
    ∃ κ : Set Ordinal.{0}, ∃ _ : Countable κ, ∃ _ : WellFoundedLT (WithTop κ),
    ∃ c : Classifies (I := WithTop κ) listE listM, ∀ n : ℕ,
      Measurable (ordered (I := WithTop κ) listM listE n) ∧
      Surjective (ordered (I := WithTop κ) listM listE n) ∧
      Measurable (unordered c n) ∧ Surjective (unordered c n) := by
  let := lists_standard
  obtain ⟨κ, ct, wf, c⟩ := layers listE listE_borel measurable_listM listM_classifies
  refine ⟨κ, ct, wf, c, fun n => ?_⟩
  have onto := list_ordered_surjective (I := WithTop κ) n
  exact ⟨measurable_ordered measurable_listM _ _, onto, measurable_unordered measurable_listM c n,
    unordered_surjective c onto⟩

end InvariantsUniversality.HomogeneousHost.ScottPalette
