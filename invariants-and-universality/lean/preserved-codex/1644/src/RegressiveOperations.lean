import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Finset
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Data.Fintype.EquivFin

open Set Function
open scoped Cardinal

namespace InvariantsUniversality.Boundary.RegressiveOperations

universe u v

def Embeds {A : Type u} {B : Type v} (g : A → A → A) (F : B → B → B) : Prop :=
  ∃ e : A ↪ B, ∀ x y, F (e x) (e y) = e (g x y)

def Regressive {A : Type u} [LinearOrder A] [OrderBot A] (g : A → A → A) : Prop :=
  ∀ x y, ¬ (x = ⊥ ∧ y = ⊥) → g x y < max x y

def Universal {A : Type u} (F : A → A → A) : Prop := ∀ g : A → A → A, Embeds g F

def RegressiveUniversal {A : Type u} [LinearOrder A] [OrderBot A] (F : A → A → A) : Prop :=
  ∀ g : A → A → A, Regressive g → Embeds g F

private abbrev BirthHistory := ℕ × ℕ × Finset (ℕ × ℕ × ℕ)

private def initialTable (g : ℕ → ℕ → ℕ) (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).image fun p => (p.1, p.2, g p.1 p.2)

private theorem mem_initialTable (g : ℕ → ℕ → ℕ) (n i j k : ℕ) :
    (i, j, k) ∈ initialTable g n ↔ i < n ∧ j < n ∧ g i j = k := by
  simp only [initialTable, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, he⟩
    have hai : a = i := congrArg (fun t : ℕ × ℕ × ℕ => t.1) he
    have hbj : b = j := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) he
    have heq : g a b = k := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) he
    subst a
    subst b
    exact ⟨ha, hb, heq⟩
  · rintro ⟨hi, hj, hk⟩
    exact ⟨(i,j), ⟨hi,hj⟩, by rw [hk]⟩

private def birth (g : ℕ → ℕ → ℕ) (i : ℕ) : ℕ := max (g 0 0+1) (i+1)

private def history (g : ℕ → ℕ → ℕ) (i : ℕ) : BirthHistory :=
  (birth g i, i, initialTable g (birth g i))

private theorem history_injective (g : ℕ → ℕ → ℕ) : Injective (history g) :=
  fun _ _ h => congrArg (fun z : BirthHistory => z.2.1) h

private theorem closed_initial_history {g : ℕ → ℕ → ℕ} (h : Regressive g)
    {n i j : ℕ} (hn : g 0 0 < n) (hi : i < n) (hj : j < n) : g i j < n := by
  by_cases h0 : i = 0 ∧ j = 0
  · rcases h0 with ⟨rfl, rfl⟩
    exact hn
  · exact (h i j h0).trans (max_lt_iff.mpr ⟨hi, hj⟩)

/-- The exact later birth history determines the product's own birth history.
This proves well-definedness even for two different original regressive tables. -/
private theorem history_product_unique {g f : ℕ → ℕ → ℕ} (hg : Regressive g)
    {i j i' j' : ℕ} (hI : history g i = history f i') (hJ : history g j = history f j') :
    history g (g i j) = history f (f i' j') := by
  have hi : i = i' := congrArg (fun z : BirthHistory => z.2.1) hI
  have hj : j = j' := congrArg (fun z : BirthHistory => z.2.1) hJ
  subst i'
  subst j'
  let w := max i j
  have hW : history g w = history f w := by
    rcases le_total i j with h | h
    · simpa only [w, max_eq_right h] using hJ
    · simpa only [w, max_eq_left h] using hI
  let n := birth g w
  have hN : birth f w = n := (congrArg (fun z : BirthHistory => z.1) hW).symm
  have hT : initialTable g n = initialTable f n := by
    have he := congrArg (fun z : BirthHistory => z.2.2) hW
    change initialTable g n = initialTable f (birth f w) at he
    rwa [hN] at he
  have hw : w < n := Nat.lt_of_succ_le (le_max_right _ _)
  have h00 : g 0 0 < n := Nat.lt_of_succ_le (le_max_left _ _)
  have hRead (a b : ℕ) (ha : a < n) (hb : b < n) : g a b = f a b := by
    have hMem := (mem_initialTable g n a b (g a b)).mpr ⟨ha, hb, rfl⟩
    rw [hT] at hMem
    exact ((mem_initialTable f n a b (g a b)).mp hMem).2.2.symm
  have hZ : g 0 0 = f 0 0 := hRead 0 0 ((Nat.zero_le w).trans_lt hw) ((Nat.zero_le w).trans_lt hw)
  have hInI : i < n := (le_max_left i j).trans_lt hw
  have hInJ : j < n := (le_max_right i j).trans_lt hw
  have hP : g i j = f i j := hRead i j hInI hInJ
  let k := birth g (g i j)
  have hk : k ≤ n := max_le (Nat.succ_le_of_lt h00)
    (Nat.succ_le_of_lt (closed_initial_history hg h00 hInI hInJ))
  have hK : birth f (f i j) = k := by simp only [birth, k, hZ, hP]
  have hTk : initialTable g k = initialTable f k := by
    ext z
    obtain ⟨a,b,c⟩ := z
    simp only [mem_initialTable]
    constructor
    · rintro ⟨ha, hb, he⟩
      exact ⟨ha, hb, (hRead a b (ha.trans_le hk) (hb.trans_le hk)).symm.trans he⟩
    · rintro ⟨ha, hb, he⟩
      exact ⟨ha, hb, (hRead a b (ha.trans_le hk) (hb.trans_le hk)).trans he⟩
  change (k, g i j, initialTable g k) = (birth f (f i j), f i j, initialTable f (birth f (f i j)))
  rw [hK, hP, hTk]

private def HistoryProduct (x y z : BirthHistory) : Prop :=
  ∃ g : ℕ → ℕ → ℕ, Regressive g ∧ ∃ i j : ℕ,
    history g i = x ∧ history g j = y ∧ history g (g i j) = z

private noncomputable def historyOp (x y : BirthHistory) : BirthHistory := by
  classical
  exact if h : ∃ z, HistoryProduct x y z then Classical.choose h else x

private theorem historyOp_reads (g : ℕ → ℕ → ℕ) (hg : Regressive g) (i j : ℕ) :
    historyOp (history g i) (history g j) = history g (g i j) := by
  classical
  have h : ∃ z, HistoryProduct (history g i) (history g j) z :=
    ⟨history g (g i j), g, hg, i, j, rfl, rfl, rfl⟩
  simp only [historyOp, dite_eq_left h]
  obtain ⟨f, _, i', j', hi, hj, hres⟩ := Classical.choose_spec h
  exact hres.symm.trans (history_product_unique hg hi.symm hj.symm).symm

theorem native_countable_regressive_history_universal :
    ∃ F : ℕ → ℕ → ℕ, RegressiveUniversal F := by
  classical
  let f : ℕ → BirthHistory := fun n => (0,n,∅)
  let _ : Infinite BirthHistory := Infinite.of_injective f (fun _ _ h =>
    congrArg (fun z : BirthHistory => z.2.1) h)
  obtain ⟨e⟩ : Nonempty (BirthHistory ≃ ℕ) := Cardinal.eq.mp
    ((Cardinal.mk_eq_aleph0 BirthHistory).trans (Cardinal.mk_eq_aleph0 ℕ).symm)
  refine ⟨fun x y => e (historyOp (e.symm x) (e.symm y)), fun g hg => ?_⟩
  refine ⟨⟨e ∘ history g, e.injective.comp (history_injective g)⟩, ?_⟩
  intro x y
  change e (historyOp (e.symm (e (history g x))) (e.symm (e (history g y)))) =
    e (history g (g x y))
  rw [e.symm_apply_apply, e.symm_apply_apply, historyOp_reads g hg]

/-- The printed one-generator binary tables. The single generator's image and
successive diagonals determine every bit of the guest. -/
def realGuest (η : ℕ → Bool) (i j : ℕ) : ℕ :=
  if i = j then i+1 else if j = i+1 then (if η i then 1 else 0) else 0

theorem no_native_countable_fully_universal (F : ℕ → ℕ → ℕ) : ¬ Universal F := by
  classical
  intro hU
  let d : ℕ → ℕ := fun x => F x x
  let η (n : ℕ) : Bool := decide (F (d^[n] n) (d^[n+1] n) = n)
  obtain ⟨e, hE⟩ := hU (realGuest η)
  have hIter (n : ℕ) : e n = d^[n] (e 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have he : F (e n) (e n) = e (n+1) := by
        simpa [realGuest] using hE n n
      rw [Function.iterate_succ_apply', ← ih]
      exact he.symm
  let n := e 0
  have hPair : F (e n) (e (n+1)) = e (if η n then 1 else 0) := by
    simpa [realGuest, Nat.ne_of_lt (Nat.lt_succ_self n)] using hE n (n+1)
  rw [hIter n, hIter (n+1)] at hPair
  change F (d^[n] n) (d^[n+1] n) = e (if η n then 1 else 0) at hPair
  by_cases h : F (d^[n] n) (d^[n+1] n) = n
  · have hη : η n = true := decide_eq_true h
    have hEnd : F (d^[n] n) (d^[n+1] n) = e 1 := by simpa [hη] using hPair
    exact Nat.zero_ne_one (e.injective (show e 0 = e 1 from h.symm.trans hEnd))
  · have hη : η n = false := decide_eq_false h
    apply h
    simpa [hη] using hPair

#print axioms native_countable_regressive_history_universal
#print axioms no_native_countable_fully_universal

end InvariantsUniversality.Boundary.RegressiveOperations

open Set Function
open scoped Cardinal

namespace InvariantsUniversality.Boundary.RegressiveOperations

universe u

def diagonal {A : Type u} (F : A → A → A) (x : A) : A := F x x

def EventuallyPeriodic {A : Type u} (F : A → A → A) (x : A) : Prop :=
  ∃ i j : ℕ, i < j ∧ (diagonal F)^[i] x = (diagonal F)^[j] x

private theorem periodic_next {A : Type u} {F : A → A → A} {x : A}
    (h : EventuallyPeriodic F x) : EventuallyPeriodic F (diagonal F x) := by
  obtain ⟨i,j,hij,he⟩ := h
  refine ⟨i,j,hij,?_⟩
  rw [← Function.iterate_succ_apply (diagonal F) i x,
    ← Function.iterate_succ_apply (diagonal F) j x]
  simpa only [Function.iterate_succ_apply'] using congrArg (diagonal F) he

private theorem every_regressive_orbit_periodic {A : Type u}
    [LinearOrder A] [OrderBot A] [WellFoundedLT A] {g : A → A → A} (hg : Regressive g) :
    ∀ x : A, EventuallyPeriodic g x := by
  have hit (x : A) : ∃ n : ℕ, (diagonal g)^[n] x = ⊥ := by
    have wf : WellFounded ((· < ·) : A → A → Prop) := wellFounded_lt
    refine wf.induction (C := fun z => ∃ n : ℕ, (diagonal g)^[n] z = ⊥) x ?_
    intro x ih
    by_cases h : x = ⊥
    · exact ⟨0,h⟩
    · have hlt : diagonal g x < x := by
        simpa only [diagonal, max_self] using hg x x (fun h' => h h'.1)
      obtain ⟨n,hn⟩ := ih (diagonal g x) hlt
      exact ⟨n+1, (Function.iterate_succ_apply (diagonal g) n x).trans hn⟩
  intro x
  obtain ⟨i, hi⟩ := hit x
  obtain ⟨j, hj⟩ := hit (diagonal g (⊥ : A))
  have hCycle : (diagonal g)^[j+1] (⊥ : A) = ⊥ :=
    (Function.iterate_succ_apply (diagonal g) j (⊥ : A)).trans hj
  refine ⟨i,(j+1)+i,by omega,?_⟩
  rw [Function.iterate_add_apply, hi, hCycle]

private theorem embedding_diagonal_reads {A : Type u} {B : Type u}
    {g : A → A → A} {F : B → B → B} (e : A ↪ B)
    (he : ∀ x y, F (e x) (e y) = e (g x y)) (x : A) (n : ℕ) :
    (diagonal F)^[n] (e x) = e ((diagonal g)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact he _ _

abbrev PeriodicCarrier {A : Type u} (F : A → A → A) := {x : A // EventuallyPeriodic F x}

noncomputable def periodicRestriction {A : Type u} (F : A → A → A)
    (x y : PeriodicCarrier F) : PeriodicCarrier F := by
  classical
  exact if h : EventuallyPeriodic F (F x.val y.val) then ⟨F x.val y.val,h⟩ else x

private theorem periodicRestriction_diag_val {A : Type u} {F : A → A → A}
    (x : PeriodicCarrier F) :
    (diagonal (periodicRestriction F) x).val = diagonal F x.val := by
  classical
  have h : EventuallyPeriodic F (F x.val x.val) := periodic_next x.property
  simp only [diagonal, periodicRestriction, dite_eq_left h]

private theorem periodicRestriction_iterate_val {A : Type u} {F : A → A → A}
    (x : PeriodicCarrier F) (n : ℕ) :
    ((diagonal (periodicRestriction F))^[n] x).val = (diagonal F)^[n] x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      periodicRestriction_diag_val, ih]

theorem every_restriction_orbit_periodic {A : Type u} (F : A → A → A)
    (x : PeriodicCarrier F) : EventuallyPeriodic (periodicRestriction F) x := by
  obtain ⟨i,j,hij,he⟩ := x.property
  refine ⟨i,j,hij,Subtype.ext ?_⟩
  rw [periodicRestriction_iterate_val, periodicRestriction_iterate_val, he]

/-- Every guest copy survives in exactly the old periodic-carrier restriction. -/
theorem every_regressive_copy_survives {A : Type u} [LinearOrder A] [OrderBot A]
    [WellFoundedLT A] {F g : A → A → A} (hg : Regressive g) (e : A ↪ A)
    (he : ∀ x y, F (e x) (e y) = e (g x y)) : Embeds g (periodicRestriction F) := by
  classical
  have hPer (x : A) : EventuallyPeriodic F (e x) := by
    obtain ⟨i,j,hij,hh⟩ := every_regressive_orbit_periodic hg x
    exact ⟨i,j,hij,(embedding_diagonal_reads e he x i).trans
      ((congrArg e hh).trans (embedding_diagonal_reads e he x j).symm)⟩
  let r (x : A) : PeriodicCarrier F := ⟨e x,hPer x⟩
  refine ⟨⟨r,fun _ _ h => e.injective (congrArg Subtype.val h)⟩, ?_⟩
  intro x y
  have h : EventuallyPeriodic F (F (e x) (e y)) := (he x y).symm ▸ hPer (g x y)
  apply Subtype.ext
  change (periodicRestriction F (r x) (r y)).val = e (g x y)
  simp only [periodicRestriction, r, dite_eq_left h]
  exact he x y

private noncomputable def shiftOnChosenSequence {A : Type u} (a : ℕ ↪ A) (x : A) : A := by
  classical
  exact if h : x ∈ Set.range a then a ((Classical.choose h)+1) else x

private theorem shiftOnChosenSequence_at {A : Type u} (a : ℕ ↪ A) (n : ℕ) :
    shiftOnChosenSequence a (a n) = a (n+1) := by
  classical
  have h : a n ∈ Set.range a := Set.mem_range_self n
  have he : Classical.choose h = n := a.injective (Classical.choose_spec h)
  simp only [shiftOnChosenSequence, dite_eq_left h, he]

/-- The omitted guest is the actual binary algebra whose diagonal has the
chosen infinite injective orbit. -/
theorem periodicRestriction_omits_guest {A : Type u} [Infinite A] (F : A → A → A) :
    ∃ g : A → A → A, ¬ Embeds g (periodicRestriction F) := by
  let a : ℕ ↪ A := Infinite.natEmbedding A
  let g : A → A → A := fun x _ => shiftOnChosenSequence a x
  have hOrbit (n : ℕ) : (diagonal g)^[n] (a 0) = a n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      exact shiftOnChosenSequence_at a n
  refine ⟨g, ?_⟩
  rintro ⟨e, he⟩
  obtain ⟨i,j,hij,hPer⟩ := every_restriction_orbit_periodic F (e (a 0))
  rw [embedding_diagonal_reads e he (a 0) i, embedding_diagonal_reads e he (a 0) j,
    hOrbit i, hOrbit j] at hPer
  exact (Nat.ne_of_lt hij) (a.injective (e.injective hPer))

theorem periodicRestriction_same_size {A : Type u} [LinearOrder A] [OrderBot A] [WellFoundedLT A]
    {F : A → A → A} (hF : Universal F) : #(PeriodicCarrier F) = #A := by
  let g : A → A → A := fun _ _ => ⊥
  have hg : Regressive g := by
    intro x y h
    by_contra! hn
    exact h ⟨bot_unique ((le_max_left x y).trans hn), bot_unique ((le_max_right x y).trans hn)⟩
  obtain ⟨e,he⟩ := hF g
  obtain ⟨r,_⟩ := every_regressive_copy_survives hg e he
  exact le_antisymm (Cardinal.mk_le_of_injective Subtype.val_injective)
    (Cardinal.mk_le_of_injective r.injective)

theorem native_periodic_restriction_counterexample {A : Type u}
    [LinearOrder A] [OrderBot A] [WellFoundedLT A] [Infinite A]
    (F : A → A → A) (hF : Universal F) :
    #(PeriodicCarrier F) = #A ∧ ∃ U : A → A → A, RegressiveUniversal U ∧ ¬ Universal U := by
  classical
  have hCard := periodicRestriction_same_size hF
  obtain ⟨q⟩ := Cardinal.eq.mp hCard.symm
  let U : A → A → A := fun x y => q.symm (periodicRestriction F (q x) (q y))
  refine ⟨hCard,U,?_⟩
  constructor
  · intro g hg
    obtain ⟨e,he⟩ := hF g
    obtain ⟨r,hr⟩ := every_regressive_copy_survives hg e he
    refine ⟨⟨q.symm ∘ r,q.symm.injective.comp r.injective⟩,?_⟩
    intro x y
    change q.symm (periodicRestriction F (q (q.symm (r x))) (q (q.symm (r y)))) = q.symm (r (g x y))
    rw [q.apply_symm_apply, q.apply_symm_apply, hr]
  · intro hU
    obtain ⟨g, hO⟩ := periodicRestriction_omits_guest F
    obtain ⟨e,he⟩ := hU g
    apply hO
    refine ⟨⟨q ∘ e,q.injective.comp e.injective⟩,?_⟩
    intro x y
    have hz := congrArg q (he x y)
    change q (q.symm (periodicRestriction F (q (e x)) (q (e y)))) = q (e (g x y)) at hz
    change periodicRestriction F (q (e x)) (q (e y)) = q (e (g x y))
    simpa only [q.apply_symm_apply] using hz

private theorem initialOrdinal_infinite (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) : Infinite κ.ord.ToType :=
  Cardinal.aleph0_le_mk_iff.mp (by simpa only [Cardinal.mk_toType, Cardinal.card_ord] using hκ.le)

@[instance_reducible] private noncomputable def initialOrdinalZero (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) :
    OrderBot κ.ord.ToType := by
  let _ : Infinite κ.ord.ToType := initialOrdinal_infinite κ hκ
  exact WellFoundedLT.toOrderBot _

/-- The printed uncountable case, on the actual initial ordinal and exact original
hypothesis that this cardinal admits a fully universal binary operation. -/
theorem printed_1644_same_operation_counterexample (κ : Cardinal.{u})
    (_hReg : κ.IsRegular) (hκ : ℵ₀ < κ)
    (F : κ.ord.ToType → κ.ord.ToType → κ.ord.ToType) (hF : Universal F) :
    letI : OrderBot κ.ord.ToType := initialOrdinalZero κ hκ
    #(PeriodicCarrier F) = κ ∧
      ∃ U : κ.ord.ToType → κ.ord.ToType → κ.ord.ToType, RegressiveUniversal U ∧ ¬ Universal U := by
  let _ : OrderBot κ.ord.ToType := initialOrdinalZero κ hκ
  let _ : Infinite κ.ord.ToType := initialOrdinal_infinite κ hκ
  simpa only [Cardinal.mk_toType, Cardinal.card_ord] using native_periodic_restriction_counterexample F hF

theorem printed_1644_countable_regressive_not_full :
    (∃ F : ℕ → ℕ → ℕ, RegressiveUniversal F) ∧ ∀ F : ℕ → ℕ → ℕ, ¬ Universal F :=
  ⟨native_countable_regressive_history_universal, no_native_countable_fully_universal⟩

#print axioms printed_1644_countable_regressive_not_full
#print axioms printed_1644_same_operation_counterexample

end InvariantsUniversality.Boundary.RegressiveOperations
