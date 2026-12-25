import IU232Lists
import IU232Sections
import Mathlib.SetTheory.Cardinal.Aleph

/-! Least-Supports 693–719 at arbitrary fixed countable depth.
Published records the pinned signatures from StructureCore and
RelativeTupleCodes. IU232Native supplies those declarations. -/

open Set Filter Function MeasureTheory Ordinal
open scoped Classical
namespace InvariantsUniversality.PrimeExtension.SingleRows
noncomputable section

abbrev Ar (k : ℕ) := Fin k → ℕ
abbrev Model := (Σ k : ℕ, ℕ × Ar k) → Bool
abbrev Depth := Iio (ω₁ : Ordinal.{0})
abbrev Test := ∀ (_ : Ordinal.{0}) {k : ℕ}, Model → Ar k → Model → Ar k → Prop
abbrev Iso (M N : Model) := ∃ e : ℕ ≃ ℕ, ∀ n i (u : Ar n), M ⟨n,i,u⟩ = N ⟨n,i,e ∘ u⟩
abbrev Has (B : Test) (b : Ordinal.{0}) (M N : Model) :=
  ∀ k (u : Ar k), ∃ v, B b M u N v

def Guard (B : Test) (a : Depth) (R M : Model) :=
  ∀ b : Iio a.val, Has B b.val M R

structure Published (B : Test) : Prop where
  sym : Equivalence Iso
  trans : ∀ {b : Ordinal.{0}} {M N R}, Has B b M N → Has B b N R → Has B b M R
  iso : ∀ (b : Ordinal.{0}) {M N : Model} (e : ℕ ≃ ℕ),
    (∀ n i (u : Ar n), M ⟨n,i,u⟩ = N ⟨n,i,e ∘ u⟩) →
    ∀ {k : ℕ} (u : Ar k), B b M u N (e ∘ u)
  borel : ∀ (b : Ordinal.{0}), b < ω₁ → ∀ {k : ℕ} (u v : Ar k),
    MeasurableSet {p : Model × Model | B b p.1 u p.2 v}
  lists : ∀ (a : Depth) (R : Model) (k : ℕ),
    ∃ g : ℕ → Model → Tape, (∀ i, Measurable (g i)) ∧
      (∀ M N, Iso M N → range (fun i => g i M) = range (fun i => g i N)) ∧
      ∀ M N, Guard B a R M → Guard B a R N →
        range (fun i => g i M) = range (fun i => g i N) →
        ∀ u : Ar k, ∃ v, B a.val M u N v

variable {B : Test} {L : Law} {σ : Action} {F : Tape → Model}

theorem has_borel (d : Published B) (b : Depth) :
    MeasurableSet {p : Model × Model | Has B b.val p.1 p.2} :=
  (Measurable.forall fun k => Measurable.forall fun u : Ar k => Measurable.exists fun v =>
    measurableSet_setOfPred.mp (d.borel b.val b.property u v)).setOf

theorem guard_borel (d : Published B) (a : Depth) (R : Model) :
    MeasurableSet {M | Guard B a R M} := by
  let : Countable (Iio a.val) := (Cardinal.countable_Iio_of_lt_omega_one a.property).to_subtype
  exact (Measurable.forall fun b : Iio a.val => measurableSet_setOfPred.mp
    ((has_borel d ⟨b.val,mem_Iio.mpr ((mem_Iio.mp b.property).trans (mem_Iio.mp a.property))⟩).preimage
      (measurable_id.prodMk (measurable_const (a := R))))).setOf

theorem guard_iso (d : Published B) (a : Depth) (R M N : Model) (h : Iso M N) :
    Guard B a R M ↔ Guard B a R N := by
  have pull {X Y : Model} (e : Iso X Y) (hy : Guard B a R Y) : Guard B a R X := by
    obtain ⟨p,hp⟩ := e
    exact fun b => d.trans (fun _ u => ⟨_,d.iso b.val p hp u⟩) (hy b)
  exact ⟨pull (d.sym.symm h), pull h⟩

def Symmetric (σ : Action) (F : Tape → Model) :=
  ∀ x y, Moves σ x y → Iso (F x) (F y)

def Invisible (L : Law) (F : Tape → Model) (n : ℕ) :=
  ∀ᶠ p in L.two, Iso (F p.1) (F (mix {n} p.2 p.1))

/-- Every index is absent on failure. Both inputs are tested against R,
including in the paired singleton experiment. -/
theorem guarded_layer (d : Published B) (ls : LeastSupport L σ)
    (m : Measurable F) (sym : Symmetric σ F) (single : ∀ n, Invisible L F n)
    (a : Depth) (R : Model) (k : ℕ) :
    ∃ S : Set Tape, S ∈ L.one ∧ ∀ x ∈ S, ∀ y ∈ S,
      Guard B a R (F x) → Guard B a R (F y) →
      ∀ u : Ar k, ∃ v, B a.val (F x) u (F y) v := by
  obtain ⟨g,mg,inv,read⟩ := d.lists a R k
  let A : Roster := ⟨fun _ => {x | Guard B a R (F x)}, fun i => g i ∘ F,
    fun _ => (guard_borel d a R).preimage m, fun i => (mg i).comp m⟩
  have spec (x : Tape) : A.labels x =
      if Guard B a R (F x) then range (fun i => g i (F x)) else ∅ := by
    ext z
    by_cases h : Guard B a R (F x) <;> simp [A,Roster.labels,h,mem_range]
  have same (x y : Tape) (h : Iso (F x) (F y)) : A.labels x = A.labels y := by
    rw [spec x, spec y, propext (guard_iso d a R _ _ h), inv _ _ h]
  obtain ⟨z,hz⟩ := constant_list (A := A) ls (fun x y h => same x y (sym x y h))
    (fun n => (single n).mono fun p hp => same _ _ hp)
  refine ⟨{x | A.labels x = A.labels z},hz,fun x hx y hy gx gy => ?_⟩
  have eq : A.labels x = A.labels y := Eq.trans hx (Eq.symm hy)
  rw [spec x, spec y, ite_eq_left gx, ite_eq_left gy] at eq
  exact read _ _ gx gy eq

def Both (B : Test) (b : Ordinal.{0}) (M N : Model) :=
  Has B b M N ∧ Has B b N M

def Through (B : Test) (a : Depth) (M N : Model) :=
  ∀ b : Ordinal.{0}, b ≤ a.val → Both B b M N

theorem through_borel (d : Published B) (a : Depth) :
    MeasurableSet {p : Model × Model | Through B a p.1 p.2} := by
  have cnt : (Iic a.val).Countable := by
    rw [← Iio_union_right]
    exact (Cardinal.countable_Iio_of_lt_omega_one a.property).union (countable_singleton _)
  let : Countable (Iic a.val) := cnt.to_subtype
  have h (b : Iic a.val) := has_borel d
    ⟨b.val, mem_Iio.mpr ((mem_Iic.mp b.property).trans_lt (mem_Iio.mp a.property))⟩
  have eq : {p : Model × Model | Through B a p.1 p.2} =
      ⋂ b : Iic a.val, {p | Both B b.val p.1 p.2} := by
    ext p
    simp [Through]
  rw [eq]
  exact MeasurableSet.iInter fun b => (h b).inter ((h b).preimage measurable_swap)

/-- At zero the lower intersection is empty-indexed. At a limit we use
every smaller ordinal. First choose one bank r for all lower types, then
select s in that same set intersected with the new arity tests. -/
theorem bank (d : Published B) (ls : LeastSupport L σ)
    (m : Measurable F) (sym : Symmetric σ F) (single : ∀ n, Invisible L F n)
    (a : Depth) : ∃ z, ∀ᶠ x in L.one, Through B a (F x) (F z) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    let : Countable (Iio a.val) := (Cardinal.countable_Iio_of_lt_omega_one a.property).to_subtype
    choose t ht using fun b : Iio a.val =>
      ih ⟨b.val,mem_Iio.mpr ((mem_Iio.mp b.property).trans (mem_Iio.mp a.property))⟩ b.property
    have prev := eventually_countable_forall.mpr ht
    obtain ⟨r,hr⟩ := prev.exists
    have lower : ∀ᶠ x in L.one, ∀ b : Iio a.val, Both B b.val (F x) (F r) :=
      prev.mono fun x hx b =>
        ⟨d.trans (hx b _ le_rfl).1 (hr b _ le_rfl).2,
         d.trans (hr b _ le_rfl).1 (hx b _ le_rfl).2⟩
    choose S hs read using guarded_layer d ls m sym single a (F r)
    have common := lower.and (eventually_countable_forall.mpr
      (show ∀ k, ∀ᶠ x in L.one, x ∈ S k from hs))
    obtain ⟨s,h⟩ := common.exists
    refine ⟨s, common.mono fun x hx b hb => ?_⟩
    rcases hb.eq_or_lt with rfl | lt
    · have gx : Guard B a (F r) (F x) := fun c => (hx.1 c).1
      have gs : Guard B a (F r) (F s) := fun c => (h.1 c).1
      exact ⟨fun k => read k x (hx.2 k) s (h.2 k) gx gs,
        fun k => read k s (h.2 k) x (hx.2 k) gs gx⟩
    · exact ⟨d.trans (hx.1 ⟨b,lt⟩).1 (h.1 ⟨b,lt⟩).2,
        d.trans (h.1 ⟨b,lt⟩).1 (hx.1 ⟨b,lt⟩).2⟩

theorem independent (d : Published B) (ls : LeastSupport L σ)
    (m : Measurable F) (sym : Symmetric σ F) (single : ∀ n, Invisible L F n)
    (a : Depth) : ∀ᶠ p in L.two, Through B a (F p.1) (F p.2) := by
  obtain ⟨z,hz⟩ := bank d ls m sym single a
  refine L.join ((through_borel d a).preimage
    ((m.comp measurable_fst).prodMk (m.comp measurable_snd))) ?_
  exact hz.mono fun _ hx => hz.mono fun _ hy b hb =>
    ⟨d.trans (hx b hb).1 (hy b hb).2, d.trans (hy b hb).1 (hx b hb).2⟩

theorem at_empty {a : Depth} {M N : Model} (h : Through B a M N) :
    B a.val M (Fin.elim0 : Ar 0) N Fin.elim0 := by
  obtain ⟨v,hv⟩ := (h a.val le_rfl).1 0 Fin.elim0
  rwa [show v = Fin.elim0 from funext fun i => Fin.elim0 i] at hv

theorem section_moves {a : Set ℕ} (e : ℕ ≃ a) (x : Tape) {y z : Tape}
    (h : Moves σ y z) : Moves σ (freeze e x y) (freeze e x z) := by
  cases σ with
  | bits =>
    intro n
    by_cases hn : n ∈ a
    · simpa [freeze,hn] using h (e.symm ⟨n,hn⟩)
    · simp [freeze,hn]
  | perm =>
    obtain ⟨p,hp⟩ := h
    let q : Equiv.Perm a := (e.symm.trans p).trans e
    refine ⟨Equiv.Perm.ofSubtype q,fun n i => ?_⟩
    by_cases hn : n ∈ a
    · rw [Equiv.Perm.ofSubtype_apply_of_mem q hn]
      simp [freeze,hn,q,hp]
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem q hn]
      simp [freeze,hn]

/-- Freeze an arbitrary infinite selection. Only the fixed-depth Borel
test crosses the reverse section implication. -/
theorem on_rows (d : Published B) (cf : CanFreeze L) (ls : LeastSupport L σ)
    (m : Measurable F) (sym : Symmetric σ F) {a : Set ℕ} (ha : a.Infinite)
    (single : ∀ n ∈ a, Invisible L F n) (b : Depth) :
    ∀ᶠ p in L.two, Through B b (F p.1) (F (mix a p.2 p.1)) := by
  let : Infinite a := ha.to_subtype
  obtain ⟨e⟩ : Nonempty (ℕ ≃ a) := nonempty_equiv_of_countable
  have each (n : ℕ) : ∀ᶠ x in L.one, Invisible L (F ∘ freeze e x) n := by
    have eq : {k | (e k).val ∈ ({(e n).val} : Set ℕ)} = {n} := by
      ext k
      exact (Subtype.val_injective.comp e.injective).eq_iff
    have h := freeze_forward cf e (singleton_subset_iff.mpr (e n).property)
      (P := fun u v => Iso (F u) (F v)) (single _ (e n).property)
    rw [eq] at h
    exact h
  apply unfreeze cf e (P := fun u v => Through B b (F u) (F v))
    ((through_borel d b).preimage ((m.comp measurable_fst).prodMk (m.comp measurable_snd)))
  exact (eventually_countable_forall.mpr each).mono fun x hx =>
    independent d ls (m.comp (measurable_freeze e x))
      (fun _ _ h => sym _ _ (section_moves e x h)) hx b

def RowAction (σ : Action) (X Y : Rows) : Prop :=
  match σ with
  | .bits => ∀ n, {i | X n i ≠ Y n i}.Finite
  | .perm => ∃ e : Equiv.Perm ℕ, ∀ n, X (e n) = Y n

theorem row_symmetry {f : Rows → Model}
    (h : ∀ X Y, RowAction σ X Y → Iso (f X) (f Y)) : Symmetric σ (f ∘ rows) := by
  intro x y w
  apply h
  cases σ with
  | bits => exact w
  | perm =>
    obtain ⟨e,he⟩ := w
    exact ⟨e,fun n => funext (he n)⟩

theorem row_single {f : Rows → Model} {n : ℕ}
    (h : ∀ᶠ p in Filter.map (Prod.map rows rows) L.two,
      Iso (f p.1) (f (replace {n} p.1 p.2))) : Invisible L (f ∘ rows) n := by
  refine (eventually_map.mp h).mono fun p hp => ?_
  change Iso (f (rows p.1)) (f (rows (mix {n} p.2 p.1)))
  rw [rows_mix]
  exact hp

end
#print axioms row_symmetry
#print axioms row_single
#print axioms guard_borel
#print axioms guard_iso
#print axioms guarded_layer
#print axioms bank
#print axioms independent
#print axioms at_empty
#print axioms on_rows
end InvariantsUniversality.PrimeExtension.SingleRows
