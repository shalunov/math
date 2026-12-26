import IUActualIndiscernibleTransitiveCollapse
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.ModelTheory.Encoding


/-!
# Relative levels and collapsed indiscernible term hulls

External set-level results for §13.B.4 of Invariants and Universality.
The hierarchy is an operation variable with explicit satisfaction equations.
The last theorem separates the consequences of goodness alone from those
requiring two formula definitions in the original structure. It does not
assert an internal sharp criterion or supply the missing hierarchy import.

Direct dependency on the original transitive collapse brings in the
original term quotient, membership, named constants and unary readback.
-/

namespace IU.CardinalFoundation.Relative

open FirstOrder FirstOrder.Language
universe u

/-- The relational language of membership with one unary predicate. -/
inductive Rel : ℕ → Type
  | mem : Rel 2
  | pred : Rel 1

abbrev language : Language.{0,0} := ⟨fun _ => Empty, Rel⟩

/-- The predicate is restricted to the domain, including at the empty stage. -/
@[instance_reducible] def structureOn (A X : ZFSet.{u}) : language.Structure ↥X where
  funMap := fun {_} f => nomatch f
  RelMap := fun {_} R v => match R with
    | Rel.mem => (v 0).val ∈ (v 1).val
    | Rel.pred => (v 0).val ∈ A

/-- The distinguished variable comes first, followed by a finite tuple from X. -/
def DefinableOver (A X y : ZFSet.{u}) : Prop :=
  y ⊆ X ∧ ∃ (n : ℕ) (φ : language.Formula (Fin (n + 1))) (p : Fin n → ↥X),
    ∀ x : X, x.val ∈ y ↔ @Formula.Realize language ↥X (structureOn A X) _ φ (Fin.cons x p)

/-- Observations of a supplied family of stages. No existence assumption is built
into the language or its satisfaction relation. -/
structure LevelObservation (level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}) : Prop where
  zero : ∀ A, level A 0 = ∅
  succ : ∀ A a y, y ∈ level A (a + 1) ↔ DefinableOver A (level A a) y
  limit : ∀ A a, Order.IsSuccLimit a →
    level A a = ZFSet.iUnion fun b : Set.Iio a => level A b.val

theorem definable_self (A X : ZFSet.{u}) : DefinableOver A X X := by
  let := structureOn A X
  refine ⟨fun _ h => h, 0, ⊤, Fin.elim0, fun x => ?_⟩
  exact iff_of_true x.property (Formula.realize_top.mpr trivial)

theorem definable_member (A X y : ZFSet.{u}) (hX : X.IsTransitive) (hy : y ∈ X) :
    DefinableOver A X y := by
  let := structureOn A X
  refine ⟨hX.subset_of_mem hy, 1, Relations.formula₂ (L := language) Rel.mem
    (.var 0) (.var 1), fun _ => ⟨y, hy⟩, fun x => ?_⟩
  rw [Formula.realize_rel₂]
  rfl

theorem definable_predicate (A X : ZFSet.{u}) : DefinableOver A X (A ∩ X) := by
  let := structureOn A X
  refine ⟨fun _ h => (ZFSet.mem_inter.mp h).2, 0,
    Relations.formula₁ (L := language) Rel.pred (.var 0), Fin.elim0, fun x => ?_⟩
  rw [Formula.realize_rel₁, ZFSet.mem_inter, and_iff_left x.property]
  rfl

/-- The two conjuncts assert transitivity of x and of each of its members. -/
def ordinalFormula : language.Formula (Fin 1) :=
  let m {n : ℕ} (x y : Fin 1 ⊕ Fin n) : language.BoundedFormula (Fin 1) n :=
    Relations.boundedFormula₂ (L := language) Rel.mem (.var x) (.var y)
  (.all (.all ((m (.inr 0) (.inl 0)).imp
    ((m (.inr 1) (.inr 0)).imp (m (.inr 1) (.inl 0))))) : language.BoundedFormula (Fin 1) 0) ⊓
  .all (.all (.all ((m (.inr 0) (.inl 0)).imp
    ((m (.inr 1) (.inr 0)).imp ((m (.inr 2) (.inr 1)).imp (m (.inr 2) (.inr 0)))))))

theorem realize_ordinalFormula (A X : ZFSet.{u}) (hX : X.IsTransitive) (x : X) :
    @Formula.Realize language ↥X (structureOn A X) _ ordinalFormula (Fin.cons x Fin.elim0) ↔
      x.val.IsOrdinal := by
  let := structureOn A X
  simp only [ordinalFormula, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_rel₂]
  change ((∀ y z : X, y.val ∈ x.val → z.val ∈ y.val → z.val ∈ x.val) ∧
    (∀ y z w : X, y.val ∈ x.val → z.val ∈ y.val → w.val ∈ z.val → w.val ∈ y.val)) ↔ _
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  constructor
  · rintro ⟨ht, hm⟩
    constructor
    · intro y hy z hz
      have hyX := hX.mem_trans hy x.property
      exact ht ⟨y, hyX⟩ ⟨z, hX.mem_trans hz hyX⟩ hy hz
    · intro y hy z hz w hw
      have hyX := hX.mem_trans hy x.property
      have hzX := hX.mem_trans hz hyX
      exact hm ⟨y, hyX⟩ ⟨z, hzX⟩ ⟨w, hX.mem_trans hw hzX⟩ hy hz hw
  · rintro ⟨ht, hm⟩
    exact ⟨fun _ _ hy hz => ht.mem_trans hz hy, fun _ _ _ hy hz hw => (hm _ hy).mem_trans hw hz⟩

namespace LevelObservation

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} (h : LevelObservation level)
include h

theorem limit_iff (A : ZFSet.{u}) {a : Ordinal.{u}} (ha : Order.IsSuccLimit a)
    (y : ZFSet.{u}) : y ∈ level A a ↔ ∃ b < a, y ∈ level A b := by
  rw [h.limit A a ha, ZFSet.mem_iUnion]
  exact ⟨fun ⟨b, hb⟩ => ⟨b.val, b.property, hb⟩, fun ⟨b, hb, hy⟩ => ⟨⟨b, hb⟩, hy⟩⟩

theorem unique {level' : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} (h' : LevelObservation level') :
    level = level' := by
  funext A a
  induction a using Ordinal.limitRecOn with
  | zero => rw [h.zero, h'.zero]
  | add_one a ih =>
    apply ZFSet.ext
    intro y
    rw [h.succ, h'.succ, ih]
  | limit a ha ih =>
    rw [h.limit A a ha, h'.limit A a ha]
    exact congrArg ZFSet.iUnion (funext fun b : Set.Iio a => ih b.val b.property)

theorem transitive (A : ZFSet.{u}) (a : Ordinal.{u}) : (level A a).IsTransitive := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [h.zero]; exact ZFSet.isTransitive_empty
  | add_one a ih =>
    intro x hx y hy
    exact (h.succ A a y).mpr
      (definable_member A _ y ih (((h.succ A a x).mp hx).1 hy))
  | limit a ha ih =>
    rw [h.limit A a ha]
    exact ZFSet.IsTransitive.iUnion (fun b => ih b.val b.property)

theorem mem_succ (A : ZFSet.{u}) (a : Ordinal.{u}) : level A a ∈ level A (a + 1) :=
  (h.succ A a _).mpr (definable_self A _)

theorem predicate_mem_succ (A : ZFSet.{u}) (a : Ordinal.{u}) :
    A ∩ level A a ∈ level A (a + 1) :=
  (h.succ A a _).mpr (definable_predicate A _)

theorem mem_of_lt (A : ZFSet.{u}) {a b : Ordinal.{u}} (hab : a < b) :
    level A a ∈ level A b := by
  induction b using Ordinal.limitRecOn with
  | zero => exact (not_lt_of_ge bot_le hab).elim
  | add_one b ih =>
    rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hab
    rcases hab.eq_or_lt with rfl | hab
    · exact h.mem_succ A _
    · exact (h.transitive A _).mem_trans (ih hab) (h.mem_succ A _)
  | limit b hb ih =>
    exact (h.limit_iff A hb _).mpr ⟨a + 1, hb.add_one_lt hab, h.mem_succ A a⟩

theorem monotone (A : ZFSet.{u}) : Monotone (level A) :=
  monotone_iff_forall_lt.mpr fun _ b hab =>
    (h.transitive A b).subset_of_mem (h.mem_of_lt A hab)

theorem mem_iff_lt (A : ZFSet.{u}) {a b : Ordinal.{u}} :
    level A a ∈ level A b ↔ a < b :=
  ⟨fun hab => lt_of_not_ge fun hba => ZFSet.not_subset_of_mem hab (h.monotone A hba),
    h.mem_of_lt A⟩

theorem rank_le (A : ZFSet.{u}) (a : Ordinal.{u}) : (level A a).rank ≤ a := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [h.zero]; exact ZFSet.rank_le_iff.mpr fun _ hy => (ZFSet.notMem_empty _ hy).elim
  | add_one a ih =>
    apply ZFSet.rank_le_iff.mpr
    intro y hy
    rw [← Order.succ_eq_add_one, Order.lt_succ_iff]
    exact (ZFSet.rank_mono ((h.succ A a y).mp hy).1).trans ih
  | limit a ha ih =>
    apply ZFSet.rank_le_iff.mpr
    intro y hy
    obtain ⟨b, hb, hyb⟩ := (h.limit_iff A ha y).mp hy
    exact lt_of_le_of_lt ((ZFSet.rank_lt_of_mem hyb).le.trans (ih b hb)) hb

/-- The ordinals of a stage form a definable subset, with no parameters. -/
theorem ordinals_mem_succ (A : ZFSet.{u}) (a : Ordinal.{u}) :
    ZFSet.sep ZFSet.IsOrdinal (level A a) ∈ level A (a + 1) := by
  refine (h.succ A a _).mpr ⟨ZFSet.sep_subset, 0, ordinalFormula, Fin.elim0, fun x => ?_⟩
  rw [ZFSet.mem_sep, and_iff_right x.property, realize_ordinalFormula A _ (h.transitive A a)]

theorem toZFSet_subset (A : ZFSet.{u}) (a : Ordinal.{u}) : a.toZFSet ⊆ level A a := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [Ordinal.toZFSet_zero]; exact ZFSet.empty_subset _
  | add_one a ih =>
    have eq : ZFSet.sep ZFSet.IsOrdinal (level A a) = a.toZFSet := by
      apply ZFSet.ext
      intro y
      rw [ZFSet.mem_sep]
      constructor
      · rintro ⟨hy, ho⟩
        exact Ordinal.mem_toZFSet_iff.mpr ⟨y.rank,
          lt_of_lt_of_le (ZFSet.rank_lt_of_mem hy) (h.rank_le A a), ho.toZFSet_rank_eq⟩
      · intro hy
        exact ⟨ih hy, (ZFSet.isOrdinal_toZFSet a).mem hy⟩
    have ha := h.ordinals_mem_succ A a
    rw [eq] at ha
    rw [Ordinal.toZFSet_add_one]
    intro y hy
    rcases ZFSet.mem_insert_iff.mp hy with rfl | hy
    · exact ha
    · exact (h.transitive A _).mem_trans hy ha
  | limit a ha ih =>
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    have hs := ha.add_one_lt hb
    refine (h.limit_iff A ha _).mpr ⟨_, hs, ih _ hs (Ordinal.toZFSet_mem_toZFSet_iff.mpr ?_)⟩
    rw [← Order.succ_eq_add_one, Order.lt_succ_iff]

theorem rank_eq (A : ZFSet.{u}) (a : Ordinal.{u}) : (level A a).rank = a := by
  refine le_antisymm (h.rank_le A a) ?_
  simpa only [Ordinal.rank_toZFSet] using ZFSet.rank_mono (h.toZFSet_subset A a)

theorem toZFSet_mem_iff (A : ZFSet.{u}) {a b : Ordinal.{u}} :
    b.toZFSet ∈ level A a ↔ b < a := by
  constructor
  · intro hb
    simpa only [Ordinal.rank_toZFSet, h.rank_eq A] using ZFSet.rank_lt_of_mem hb
  · intro hb
    exact h.toZFSet_subset A a (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)

end LevelObservation

end IU.CardinalFoundation.Relative

namespace IU.CardinalFoundation.Mark

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u l r
noncomputable section

variable {γ : Ordinal.{u}} {A X Y : ZFSet.{u}}

/-- Adjoin the bound itself to the bounded predicate. -/
def marked (γ : Ordinal.{u}) (A : ZFSet.{u}) : ZFSet.{u} := insert γ.toZFSet A

theorem maximum_iff (hA : A ⊆ γ.toZFSet) (z : ZFSet.{u}) :
    (z ∈ marked γ A ∧ ∀ y ∈ marked γ A, y ∈ z ∨ y = z) ↔ z = γ.toZFSet := by
  constructor
  · rintro ⟨hz, h⟩
    rcases ZFSet.mem_insert_iff.mp hz with e | ha
    · exact e
    · exact ((h _ (ZFSet.mem_insert _ _)).resolve_left
        (ZFSet.mem_asymm (hA ha))).symm
  · rintro rfl
    refine ⟨ZFSet.mem_insert _ _, fun y hy => ?_⟩
    exact (ZFSet.mem_insert_iff.mp hy).symm.imp_left fun h => hA h

theorem unique_maximum (hA : A ⊆ γ.toZFSet) :
    ∃! z, z ∈ marked γ A ∧ ∀ y ∈ marked γ A, y ∈ z ∨ y = z :=
  ⟨γ.toZFSet, (maximum_iff hA _).mpr rfl, fun z hz => (maximum_iff hA z).mp hz⟩

theorem recover (hA : A ⊆ γ.toZFSet) :
    marked γ A \ {γ.toZFSet} = A := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_sdiff, ZFSet.mem_singleton, marked, ZFSet.mem_insert_iff]
  exact ⟨fun h => h.1.resolve_left h.2,
    fun h => ⟨Or.inr h, fun e => ZFSet.notMem_of_subset hA (e ▸ h)⟩⟩

theorem restrict (hA : A ⊆ γ.toZFSet) : marked γ A ∩ γ.toZFSet = A := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_inter, marked, ZFSet.mem_insert_iff]
  exact ⟨fun h => h.1.resolve_left (fun e => ZFSet.mem_irrefl _ (e ▸ h.2)),
    fun h => ⟨Or.inr h, hA h⟩⟩

theorem unmark_restriction (hA : A ⊆ γ.toZFSet) (Y : ZFSet.{u}) :
    (marked γ A ∩ Y) \ {γ.toZFSet} = A ∩ Y := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_sdiff, ZFSet.mem_inter, and_right_comm,
    ← ZFSet.mem_sdiff, recover hA, ZFSet.mem_inter]

theorem transitive_restriction (hA : A ⊆ γ.toZFSet)
    (hY : Y.IsTransitive) (hg : γ.toZFSet ∈ Y) :
    marked γ A ∩ Y = marked γ A ∧ (marked γ A ∩ Y) \ {γ.toZFSet} = A := by
  have sub : marked γ A ⊆ Y := by
    intro z hz
    rcases ZFSet.mem_insert_iff.mp hz with rfl | ha
    · exact hg
    · exact hY.mem_trans (hA ha) hg
  rw [ZFSet.inter_eq_left_of_subset sub, recover hA]
  exact ⟨rfl, rfl⟩

theorem marked_inj {δ : Ordinal.{u}} {D : ZFSet.{u}} (hA : A ⊆ γ.toZFSet)
    (hD : D ⊆ δ.toZFSet) (he : marked γ A = marked δ D) : γ = δ ∧ A = D := by
  have h := (maximum_iff hA _).mpr rfl
  rw [he] at h
  have hd := Ordinal.toZFSet_injective ((maximum_iff hD _).mp h)
  subst δ
  exact ⟨rfl, by rw [← recover hA, he, recover hD]⟩

variable {L : Language.{l, r}} (m : L.Relations 2) (b : L.Relations 1) (p : L.Formula (Fin 1))

/-- Test for the maximum of a parameter-free unary formula.
Allowing a formula here lets us apply the test again after removing a marker. -/
def maxOf : L.Formula (Fin 1) :=
  let x : L.Term (Fin 1 ⊕ Fin 1) := .var (.inl 0)
  let y : L.Term (Fin 1 ⊕ Fin 1) := .var (.inr 0)
  p ⊓ ((p.relabel Sum.inr).imp (m.formula₂ y x ⊔ y.equal x)).iAlls (Fin 1)

def removeMax : L.Formula (Fin 1) := p ⊓ (maxOf m p).not

def existsMaxOf : L.Sentence :=
  ((maxOf m p).relabel (Sum.inr : Fin 1 → Empty ⊕ Fin 1)).iExs (Fin 1)

theorem realize_maxOf {M : Type*} [L.Structure M] (v : Fin 1 → M) :
    (maxOf m p).Realize v ↔
      p.Realize v ∧ ∀ w : Fin 1 → M, p.Realize w → RelMap m ![w 0, v 0] ∨ w 0 = v 0 := by
  simp only [maxOf, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_sup, Formula.realize_equal, Formula.realize_relabel, Sum.elim_comp_inr,
    Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr]

theorem realize_existsMaxOf (M : Type*) [L.Structure M] :
    M ⊨ existsMaxOf m p ↔ ∃ v : Fin 1 → M, (maxOf m p).Realize v := by
  simp only [existsMaxOf, Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel,
    Sum.elim_comp_inr]

/-- Sentence preservation from the finite-tuple formula preservation law. -/
theorem transfer_sentence {M N : Type*} [L.Structure M] [L.Structure N] (e : M → N)
    (he : ∀ ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (v : Fin n → M),
      φ.Realize (e ∘ v) ↔ φ.Realize v) (φ : L.Sentence) :
    N ⊨ φ ↔ M ⊨ φ := by
  have h := he (φ.relabel (Empty.elim : Empty → Fin 0)) default
  rw [Formula.realize_relabel, Formula.realize_relabel, Unique.eq_default (_ ∘ _),
    Unique.eq_default (_ ∘ _)] at h
  exact h

def inclusion (h : Y ⊆ X) (y : Y) : X := ⟨y.val, h y.property⟩

variable [L.Structure ↥X]
  (hA : A ⊆ γ.toZFSet) (hγ : γ.toZFSet ∈ X)
  (hm : ∀ x y : X, RelMap m ![x, y] ↔ x.val ∈ y.val)
  (hb : ∀ x : X, RelMap b ![x] ↔ x.val ∈ marked γ A)
  (hp : ∀ v : Fin 1 → ↥X, p.Realize v ↔ (v 0).val ∈ marked γ A)

include hA hγ hm hp in
theorem defines_maxOf (v : Fin 1 → ↥X) :
    (maxOf m p).Realize v ↔ (v 0).val = γ.toZFSet := by
  rw [realize_maxOf, hp]
  constructor
  · rintro ⟨hx, h⟩
    rcases ZFSet.mem_insert_iff.mp hx with e | ha
    · exact e
    · let g : X := ⟨γ.toZFSet, hγ⟩
      have he := (h (fun _ => g) ((hp _).mpr (ZFSet.mem_insert _ _))).resolve_left
        (fun hmem => ZFSet.mem_asymm (hA ha) ((hm _ _).mp hmem))
      exact congrArg Subtype.val he.symm
  · intro hx
    have h := (maximum_iff hA _).mpr hx
    exact ⟨h.1, fun w hw => (h.2 _ ((hp w).mp hw)).imp (hm _ _).mpr Subtype.ext⟩

include hA hγ hm hp in
theorem defines_removeMax (v : Fin 1 → ↥X) :
    (removeMax m p).Realize v ↔ (v 0).val ∈ A := by
  rw [removeMax, Formula.realize_inf, hp, Formula.realize_not, defines_maxOf m p hA hγ hm hp]
  exact (ZFSet.mem_sdiff.trans (and_congr_right' ZFSet.mem_singleton.not)).symm.trans
    (by rw [recover hA])

variable [L.Structure ↥Y] (hYX : Y ⊆ X)
  (he : ∀ ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (v : Fin n → ↥Y),
    φ.Realize (inclusion hYX ∘ v) ↔ φ.Realize v)

include hA hγ hm hp he in
theorem elementary_formula :
    γ.toZFSet ∈ Y ∧
      (∀ y : Y, (maxOf m p).Realize ![y] ↔ y.val = γ.toZFSet) ∧
      (∀ y : Y, (removeMax m p).Realize ![y] ↔ y.val ∈ A) := by
  have hx : ↥X ⊨ existsMaxOf m p :=
    (realize_existsMaxOf m p ↥X).mpr
      ⟨fun _ => ⟨γ.toZFSet, hγ⟩, (defines_maxOf m p hA hγ hm hp _).mpr rfl⟩
  have hy := (transfer_sentence _ he (existsMaxOf m p)).mp hx
  obtain ⟨v, hv⟩ := (realize_existsMaxOf m p ↥Y).mp hy
  have em (w : Fin 1 → ↥Y) : (maxOf m p).Realize w ↔ (w 0).val = γ.toZFSet :=
    (he _ w).symm.trans (defines_maxOf m p hA hγ hm hp _)
  refine ⟨(em v).mp hv ▸ (v 0).property, fun y => em ![y], fun y => ?_⟩
  exact (he _ ![y]).symm.trans (defines_removeMax m p hA hγ hm hp _)

def atom : L.Formula (Fin 1) := b.formula₁ (.var 0)
def maxFormula := maxOf m (atom b)
def originalFormula := removeMax m (atom b)
def existsMax := existsMaxOf m (atom b)

include hb in
theorem read_atom (v : Fin 1 → ↥X) : (atom b).Realize v ↔ (v 0).val ∈ marked γ A :=
  Formula.realize_rel₁.trans (hb _)

include hA hγ hm hb in
theorem defines_max (v : Fin 1 → ↥X) :
    (maxFormula m b).Realize v ↔ (v 0).val = γ.toZFSet :=
  defines_maxOf m _ hA hγ hm (read_atom b hb) v

include hA hγ hm hb in
theorem defines_original (v : Fin 1 → ↥X) :
    (originalFormula m b).Realize v ↔ (v 0).val ∈ A :=
  defines_removeMax m _ hA hγ hm (read_atom b hb) v

include hA hγ hm hb he in
theorem elementary :
    γ.toZFSet ∈ Y ∧
      (∀ y : Y, (maxFormula m b).Realize ![y] ↔ y.val = γ.toZFSet) ∧
      (∀ y : Y, (originalFormula m b).Realize ![y] ↔ y.val ∈ A) :=
  elementary_formula m _ hA hγ hm (read_atom b hb) hYX he

/-- A second marker encodes a distinguished index by its ordinal offset.
The first marker is the delimiter even when the index is zero. -/
def tag (γ ξ : Ordinal.{u}) := γ + 1 + ξ

def rooted (γ ξ : Ordinal.{u}) (A : ZFSet.{u}) :=
  marked (tag γ ξ) (marked γ A)

theorem lt_tag (γ ξ : Ordinal.{u}) : γ < tag γ ξ :=
  (lt_add_one γ).trans_le le_self_add

theorem read_tag (γ ξ : Ordinal.{u}) : tag γ ξ - (γ + 1) = ξ :=
  Ordinal.add_sub_cancel _ _

theorem inner_subset (hA : A ⊆ γ.toZFSet) (ξ : Ordinal.{u}) :
    marked γ A ⊆ (tag γ ξ).toZFSet := by
  intro z hz
  rcases ZFSet.mem_insert_iff.mp hz with rfl | ha
  · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_tag _ _)
  · exact Ordinal.toZFSet_monotone (lt_tag _ _).le (hA ha)

theorem rooted_inj {δ ξ η : Ordinal.{u}} {D : ZFSet.{u}}
    (hA : A ⊆ γ.toZFSet) (hD : D ⊆ δ.toZFSet)
    (heq : rooted γ ξ A = rooted δ η D) : γ = δ ∧ ξ = η ∧ A = D := by
  obtain ⟨ht, hi⟩ := marked_inj (inner_subset hA ξ) (inner_subset hD η) heq
  obtain ⟨rfl, ha⟩ := marked_inj hA hD hi
  exact ⟨rfl, add_left_cancel ht, ha⟩

include hA hγ hm he in
/-- Both markers and the original predicate have parameter-free formulas.
The offset is decoded externally by ordinal subtraction. -/
theorem rooted_elementary {ξ : Ordinal.{u}} (ht : (tag γ ξ).toZFSet ∈ X)
    (hr : ∀ x : X, RelMap b ![x] ↔ x.val ∈ rooted γ ξ A) :
    (tag γ ξ).toZFSet ∈ Y ∧ γ.toZFSet ∈ Y ∧
      (∀ y : Y, (maxFormula m b).Realize ![y] ↔ y.val = (tag γ ξ).toZFSet) ∧
      (∀ y : Y, (maxOf m (originalFormula m b)).Realize ![y] ↔ y.val = γ.toZFSet) ∧
      (∀ y : Y, (removeMax m (originalFormula m b)).Realize ![y] ↔ y.val ∈ A) := by
  have top := elementary m b (inner_subset hA ξ) ht hm hr hYX he
  have inner := elementary_formula m _ hA hγ hm
    (defines_original m b (inner_subset hA ξ) ht hm hr) hYX he
  exact ⟨top.1, inner.1, top.2.1, inner.2⟩

include hA hm he in
theorem rooted_transitive {ξ : Ordinal.{u}} (hξ : ξ < γ) (hX : X.IsTransitive)
    (hY : Y.IsTransitive) (ht : (tag γ ξ).toZFSet ∈ X)
    (hr : ∀ x : X, RelMap b ![x] ↔ x.val ∈ rooted γ ξ A) :
    (tag γ ξ).toZFSet ∈ Y ∧ γ.toZFSet ∈ Y ∧ ξ.toZFSet ∈ Y ∧
      rooted γ ξ A ∩ Y = rooted γ ξ A ∧
      ((rooted γ ξ A ∩ Y) \ {(tag γ ξ).toZFSet}) \ {γ.toZFSet} = A := by
  have hg := hX.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_tag γ ξ)) ht
  have h := rooted_elementary m b hA hg hm hYX he ht hr
  have sub := transitive_restriction (inner_subset hA ξ) hY h.1
  exact ⟨h.1, h.2.1, hY.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ) h.2.1,
    sub.1, by rw [rooted, sub.2, recover hA]⟩

end
end IU.CardinalFoundation.Mark

namespace IU.CardinalFoundation.Relative

open FirstOrder FirstOrder.Language Mark

universe u

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A B : ZFSet.{u}}
  {γ i κ : Ordinal.{u}}

namespace LevelObservation

variable (h : LevelObservation level)
include h

/-- Cutting a predicate of ordinals at i leaves all stages through i unchanged. -/
theorem cut_level (hB : ∀ x ∈ B, x.IsOrdinal) {a : Ordinal.{u}} (ha : a ≤ i) :
    level (B ∩ i.toZFSet) a = level B a := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [h.zero, h.zero]
  | add_one a ih =>
    have hai := (lt_add_one a).trans_le ha
    have eq : structureOn (B ∩ i.toZFSet) (level B a) = structureOn B (level B a) := by
      refine Structure.ext rfl ?_
      funext n R v
      cases R with
      | mem => rfl
      | pred =>
        apply propext
        change (v 0).val ∈ B ∩ i.toZFSet ↔ (v 0).val ∈ B
        rw [ZFSet.mem_inter]
        refine ⟨And.left, fun hx => ⟨hx, ?_⟩⟩
        exact Ordinal.mem_toZFSet_iff.mpr ⟨(v 0).val.rank,
          (ZFSet.rank_lt_of_mem (v 0).property).trans_le ((h.rank_le B a).trans hai.le),
          (hB _ hx).toZFSet_rank_eq⟩
    apply ZFSet.ext
    intro y
    rw [h.succ, h.succ, ih hai.le]
    unfold DefinableOver
    rw [eq]
  | limit a hl ih =>
    rw [h.limit _ a hl, h.limit _ a hl]
    exact congrArg ZFSet.iUnion (funext fun j : Set.Iio a => ih _ j.property
      (j.property.le.trans ha))

theorem marked_inclusion (hA : A ⊆ γ.toZFSet) (hi : i < κ) :
    level (marked γ A ∩ i.toZFSet) i ⊆ level (marked γ A) κ := by
  have ho : ∀ x ∈ marked γ A, x.IsOrdinal := by
    intro x hx
    rcases ZFSet.mem_insert_iff.mp hx with rfl | ha
    · exact ZFSet.isOrdinal_toZFSet γ
    · exact (ZFSet.isOrdinal_toZFSet γ).mem (hA ha)
  rw [h.cut_level ho le_rfl]
  exact h.monotone _ hi.le

/-- The elementary inclusion uses the actual restricted predicate in the smaller
stage. The inclusion itself follows from the stage equations. -/
theorem marked_good (hA : A ⊆ γ.toZFSet) (hγ : γ < κ) (hi : i < κ)
    (he : ∀ ⦃n : ℕ⦄ (φ : language.Formula (Fin n))
      (v : Fin n → ↥(level (marked γ A ∩ i.toZFSet) i)),
      @Formula.Realize language _ (structureOn (marked γ A) (level (marked γ A) κ))
        _ φ (inclusion (h.marked_inclusion hA hi) ∘ v) ↔
      @Formula.Realize language _ (structureOn (marked γ A ∩ i.toZFSet)
        (level (marked γ A ∩ i.toZFSet) i)) _ φ v) :
    γ < i ∧ marked γ A ∩ i.toZFSet = marked γ A ∧
      (marked γ A ∩ i.toZFSet) \ {γ.toZFSet} = A := by
  let := structureOn (marked γ A) (level (marked γ A) κ)
  let := structureOn (marked γ A ∩ i.toZFSet) (level (marked γ A ∩ i.toZFSet) i)
  have hx := (h.toZFSet_mem_iff (marked γ A)).mpr hγ
  have hy := (Mark.elementary (L := language) Rel.mem Rel.pred hA hx
    (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) (h.marked_inclusion hA hi) he).1
  have hlt := (h.toZFSet_mem_iff _).mp hy
  exact ⟨hlt, transitive_restriction hA (ZFSet.isOrdinal_toZFSet i).isTransitive
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)⟩

end LevelObservation
end IU.CardinalFoundation.Relative

namespace IU.CardinalFoundation.Presentation

universe u
noncomputable section

variable {κ : Cardinal.{u}} {x T : ZFSet.{u}}

/-- The transitive closure of the singleton of x, separated inside the
first von Neumann stage containing x. -/
def carrier (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun y => ∀ S : ZFSet.{u}, S.IsTransitive → x ∈ S → y ∈ S)
    (ZFSet.vonNeumann (Order.succ x.rank))

theorem root_mem (x : ZFSet.{u}) : x ∈ carrier x :=
  ZFSet.mem_sep.mpr ⟨ZFSet.mem_vonNeumann_succ x, fun _ _ hx => hx⟩

theorem least (ht : T.IsTransitive) (hx : x ∈ T) : carrier x ⊆ T :=
  fun _ hy => (ZFSet.mem_sep.mp hy).2 T ht hx

theorem transitive (x : ZFSet.{u}) : (carrier x).IsTransitive := by
  intro y hy z hz
  obtain ⟨hyV, hyT⟩ := ZFSet.mem_sep.mp hy
  exact ZFSet.mem_sep.mpr ⟨(ZFSet.isTransitive_vonNeumann _).mem_trans hz hyV,
    fun S hS hx => hS.mem_trans hz (hyT S hS hx)⟩

theorem small (hκ : κ.IsInaccessible) (hx : x ∈ ZFSet.vonNeumann κ.ord) :
    carrier x ∈ ZFSet.vonNeumann κ.ord ∧ (carrier x).card < κ := by
  have h := (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).succ_lt (ZFSet.mem_vonNeumann.mp hx)
  have sub : carrier x ⊆ ZFSet.vonNeumann (Order.succ x.rank) := ZFSet.sep_subset
  refine ⟨ZFSet.mem_vonNeumann_of_subset sub (ZFSet.vonNeumann_mem_of_lt h),
    (ZFSet.card_mono sub).trans_lt ?_⟩
  rw [ZFSet.card_vonNeumann]
  exact (Cardinal.preBeth_strictMono h).trans_eq hκ.preBeth_ord

/-- The ordinal index type is small even though the member subtype lives
one universe higher. -/
def enumerate (T : ZFSet.{u}) : T.card.ord.ToType ≃ ↥T :=
  let f : T.card.ord.ToType ≃ Shrink.{u} ↥T :=
    Classical.choice (Cardinal.eq.mp (Cardinal.mk_ord_toType T.card))
  f.trans (equivShrink.{u} ↥T).symm

/-- Pull back actual membership. Transitivity ensures that every predecessor
is represented, which gives extensionality of the pullback. -/
theorem bounded (hκ : κ.IsInaccessible) (hx : x ∈ ZFSet.vonNeumann κ.ord) :
    ∃ T ∈ ZFSet.vonNeumann κ.ord, T.IsTransitive ∧ x ∈ T ∧
      (∀ S : ZFSet.{u}, S.IsTransitive → x ∈ S → T ⊆ S) ∧
      ∃ γ : Ordinal.{u}, γ < κ.ord ∧ γ = T.card.ord ∧
        ∃ (e : γ.ToType ≃ ↥T) (root : γ.ToType) (R : γ.ToType → γ.ToType → Prop),
          (e root).val = x ∧ (∀ i j, R i j ↔ (e i).val ∈ (e j).val) ∧
          WellFounded R ∧ (∀ i j, (∀ k, R k i ↔ R k j) → i = j) := by
  let T := carrier x
  let e := enumerate T
  let R := fun i j => (e i).val ∈ (e j).val
  have ht : T.IsTransitive := transitive x
  obtain ⟨hV, hc⟩ := small hκ hx
  refine ⟨T, hV, ht, root_mem x, fun _ hS h => least hS h, T.card.ord,
    Cardinal.ord_strictMono hc, rfl, e, e.symm ⟨x, root_mem x⟩, R, ?_,
    fun _ _ => Iff.rfl, InvImage.wf (fun i => (e i).val) ZFSet.mem_wf, ?_⟩
  · exact congrArg Subtype.val (e.apply_symm_apply _)
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    apply ZFSet.ext
    intro z
    have read (k : T.card.ord.ToType) : z ∈ (e k).val ↔
        ∃ l, (e l).val = z ∧ R l k := by
      constructor
      · intro hz
        obtain ⟨l, hl⟩ := e.surjective ⟨z, ht.mem_trans hz (e k).property⟩
        exact ⟨l, congrArg Subtype.val hl, by unfold R; rw [hl]; exact hz⟩
      · rintro ⟨l, rfl, hl⟩
        exact hl
    rw [read, read]
    exact exists_congr fun k => and_congr_right' (hij k)

end
end IU.CardinalFoundation.Presentation


namespace IU.CardinalFoundation.Relative

open FirstOrder FirstOrder.Language
universe u

/-- Ordinal height measured directly from the members of the set. -/
noncomputable def height (H : ZFSet.{u}) : Ordinal.{u} :=
  (ZFSet.sep ZFSet.IsOrdinal H).rank

theorem height_toZFSet {H : ZFSet.{u}} (ht : H.IsTransitive) :
    (height H).toZFSet = ZFSet.sep ZFSet.IsOrdinal H := by
  apply ZFSet.IsOrdinal.toZFSet_rank_eq
  refine ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr ⟨?_, fun _ hx => (ZFSet.mem_sep.mp hx).2⟩
  intro x hx y hy
  obtain ⟨hxH, ho⟩ := ZFSet.mem_sep.mp hx
  exact ZFSet.mem_sep.mpr ⟨ht.mem_trans hy hxH, ho.mem hy⟩

theorem mem_iff_lt_height {H : ZFSet.{u}} (ht : H.IsTransitive) {a : Ordinal.{u}} :
    a.toZFSet ∈ H ↔ a < height H := by
  rw [← Ordinal.toZFSet_mem_toZFSet_iff, height_toZFSet ht, ZFSet.mem_sep,
    and_iff_left (ZFSet.isOrdinal_toZFSet a)]

/-- Agreement of unary predicates on a domain gives identical first-order structures. -/
theorem structureOn_congr {A B X : ZFSet.{u}} (h : ∀ x ∈ X, x ∈ A ↔ x ∈ B) :
    structureOn A X = structureOn B X := by
  apply Structure.ext
  · rfl
  · funext n R v
    cases R with
    | mem => rfl
    | pred => exact propext (h (v 0).val (v 0).property)

theorem definableOver_restrict {A H X y : ZFSet.{u}} (hx : X ⊆ H) :
    DefinableOver (A ∩ H) X y ↔ DefinableOver A X y := by
  have eq : structureOn (A ∩ H) X = structureOn A X :=
    structureOn_congr fun _ h => ZFSet.mem_inter.trans (and_iff_left (hx h))
  unfold DefinableOver
  rw [eq]

/-- Local tests on a supplied family of sets, only at the ordinals belonging to H.
The successor test ranges over candidates in H. The separate fullness condition
requires H to contain each subset definable over the preceding stage. -/
structure InternalStages (A H : ZFSet.{u}) (stage : Ordinal.{u} → ZFSet.{u}) : Prop where
  inside : ∀ a : Ordinal.{u}, a.toZFSet ∈ H → stage a ∈ H
  zero : (0 : Ordinal.{u}).toZFSet ∈ H → stage 0 = ∅
  succ : ∀ a : Ordinal.{u}, (a + 1).toZFSet ∈ H → ∀ y ∈ H,
    y ∈ stage (a + 1) ↔ DefinableOver (A ∩ H) (stage a) y
  full : ∀ a : Ordinal.{u}, (a + 1).toZFSet ∈ H → ∀ y,
    DefinableOver (A ∩ H) (stage a) y → y ∈ H
  limit : ∀ a : Ordinal.{u}, a.toZFSet ∈ H → Order.IsSuccLimit a → ∀ y ∈ H,
    y ∈ stage a ↔ ∃ b < a, y ∈ stage b
  cover : ∀ y ∈ H, ∃ a : Ordinal.{u}, a.toZFSet ∈ H ∧ y ∈ stage a

namespace LevelObservation

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A H : ZFSet.{u}}
  {stage : Ordinal.{u} → ZFSet.{u}} (h : LevelObservation level)
  (ht : H.IsTransitive) (s : InternalStages A H stage)
include h ht s

theorem stage_eq {a : Ordinal.{u}} (ha : a.toZFSet ∈ H) : stage a = level A a := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [s.zero ha, h.zero]
  | add_one a ih =>
    have ha' : a.toZFSet ∈ H :=
      ht.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr
        (by rw [← Order.succ_eq_add_one, Order.lt_succ_iff])) ha
    apply ZFSet.ext
    intro y
    rw [h.succ, ← ih ha', ← definableOver_restrict (ht.subset_of_mem (s.inside a ha'))]
    exact ⟨fun hy => (s.succ a ha y (ht.mem_trans hy (s.inside _ ha))).mp hy,
      fun hy => (s.succ a ha y (s.full a ha y hy)).mpr hy⟩
  | limit a hl ih =>
    have below {b : Ordinal.{u}} (hb : b < a) : b.toZFSet ∈ H :=
      ht.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb) ha
    apply ZFSet.ext
    intro y
    rw [h.limit_iff A hl]
    constructor
    · intro hy
      obtain ⟨b, hb, hyb⟩ := (s.limit a ha hl y (ht.mem_trans hy (s.inside a ha))).mp hy
      exact ⟨b, hb, ih b hb (below hb) ▸ hyb⟩
    · rintro ⟨b, hb, hyb⟩
      rw [← ih b hb (below hb)] at hyb
      exact (s.limit a ha hl y (ht.mem_trans hyb (s.inside b (below hb)))).mpr ⟨b, hb, hyb⟩

theorem height_isSuccLimit (hne : H.Nonempty) : Order.IsSuccLimit (height H) := by
  obtain ⟨y, hy⟩ := ZFSet.nonempty_def H |>.mp hne
  obtain ⟨a, ha, -⟩ := s.cover y hy
  rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
  refine ⟨ne_of_gt (bot_le.trans_lt ((mem_iff_lt_height ht).mp ha)), ?_⟩
  intro b hb
  obtain ⟨c, hc, hbc⟩ := s.cover _ ((mem_iff_lt_height ht).mpr hb)
  rw [h.stage_eq ht s hc] at hbc
  exact lt_of_le_of_lt (Order.succ_le_iff.mpr ((h.toZFSet_mem_iff A).mp hbc))
    ((mem_iff_lt_height ht).mp hc)

/-- Conditional recognition. A family passing the tests covers exactly the stage
at the ordinal height computed from H. -/
theorem recognize : H = level A (height H) := by
  rcases ZFSet.eq_empty_or_nonempty H with he | hne
  · rw [he, height, ZFSet.sep_empty, ZFSet.rank_empty, h.zero]
  apply ZFSet.ext
  intro y
  rw [h.limit_iff A (h.height_isSuccLimit ht s hne)]
  constructor
  · intro hy
    obtain ⟨a, ha, hya⟩ := s.cover y hy
    exact ⟨a, (mem_iff_lt_height ht).mp ha, h.stage_eq ht s ha ▸ hya⟩
  · rintro ⟨a, ha, hya⟩
    have hm := (mem_iff_lt_height ht).mpr ha
    rw [← h.stage_eq ht s hm] at hya
    exact ht.mem_trans hya (s.inside a hm)

theorem rank_eq_height : H.rank = height H := by
  exact (congrArg ZFSet.rank (h.recognize ht s)).trans (h.rank_eq A _)

theorem recognize_unique : ∃! a, H = level A a := by
  refine ⟨height H, h.recognize ht s, fun a ha => ?_⟩
  exact (h.rank_eq A a).symm.trans ((congrArg ZFSet.rank ha).symm.trans (h.rank_eq_height ht s))

end LevelObservation

end IU.CardinalFoundation.Relative

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language

universe u
noncomputable section

namespace IndiscernibleTerms.Bank

variable {L : Language.{u, u}} {X : ZFSet.{u}} [L.Structure ↥X] {P : Type u}
  (B : Bank L X P) {a κ : Ordinal.{u}}

/-- The class of the variable at position i in the target order. -/
def generator (i : a.ToType) : B.Model a :=
  Quotient.mk (B.termSetoid a) (.var (.inl i))

private theorem transitive_collapse_of (r : B.Model a)
    (h : ∀ p q, B.Mem a p q → B.Mem a q r → B.Mem a p r) :
    (B.collapse r).IsTransitive := by
  intro y hy
  obtain ⟨q, hq, rfl⟩ := (B.mem_collapse y r).mp hy
  intro z hz
  obtain ⟨p, hp, rfl⟩ := (B.mem_collapse z q).mp hz
  exact (B.mem_collapse _ r).mpr ⟨p, h p q hp hq, rfl⟩

variable (ho : ∀ i, (B.point i).val.IsOrdinal)
  (hi : ∀ i j, i < j → (B.point i).val ∈ (B.point j).val)

include ho in
/-- Realize each chain together, including its top generator. This transfers
transitivity at the generator and at every one of its members. -/
theorem collapse_generator_isOrdinal (i : a.ToType) :
    (B.collapse (B.generator i)).IsOrdinal := by
  let g : Terms L P a := .var (.inl i)
  refine ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr ⟨?_, ?_⟩
  · apply B.transitive_collapse_of
    intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro t r htr hrg
    obtain ⟨f, -, H⟩ := B.simultaneous ![t, r, g]
    exact (H 0 2).2.mpr ((ho (f i)).mem_trans ((H 0 1).2.mp htr) ((H 1 2).2.mp hrg))
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := (B.mem_collapse z _).mp hz
    apply B.transitive_collapse_of
    intro p q
    revert hw
    refine Quotient.inductionOn₃ p q w ?_
    intro t r s hsg htr hrs
    obtain ⟨f, -, H⟩ := B.simultaneous ![t, r, s, g]
    exact (H 0 2).2.mpr ((ho (f i)).mem_trans'
      ((H 0 1).2.mp htr) ((H 1 2).2.mp hrs) ((H 2 3).2.mp hsg))

include hi in
theorem collapse_generator_mem {i j : a.ToType} (hij : i < j) :
    B.collapse (B.generator i) ∈ B.collapse (B.generator j) := by
  refine (B.mem_collapse _ _).mpr ⟨B.generator i, ?_, rfl⟩
  let s : Terms L P a := .var (.inl i)
  let t : Terms L P a := .var (.inl j)
  have h := place_strict.{u,u} _ (s.varFinsetLeft ∪ t.varFinsetLeft).countable_toSet
  exact hi _ _ (h (by simp [s]) (by simp [t]) hij)

include hi in
/-- Each position is at most the rank of its collapsed generator. -/
theorem le_generator_rank (δ : Ordinal.{u}) (hδ : δ < a) :
    δ ≤ (B.collapse (B.generator (Ordinal.ToType.mk ⟨δ, hδ⟩))).rank := by
  induction δ using (wellFounded_lt (α := Ordinal.{u})).induction with
  | h δ ih =>
    refine le_of_forall_lt fun η hη => ?_
    refine lt_of_le_of_lt (ih η hη (hη.trans hδ)) (ZFSet.rank_lt_of_mem ?_)
    exact B.collapse_generator_mem hi (Ordinal.ToType.mk.strictMono hη)

include ho hi

/-- The transitive hull contains every ordinal below its indexing order type. -/
theorem toZFSet_subset_hull (a : Ordinal.{u}) : a.toZFSet ⊆ B.hull a := by
  intro x hx
  obtain ⟨δ, hδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  let i : a.ToType := Ordinal.ToType.mk ⟨δ, hδ⟩
  have hg := B.collapse_generator_isOrdinal ho i
  have hm : B.collapse (B.generator i) ∈ B.hull a := ZFSet.mem_range_self _
  have hs : δ.toZFSet ⊆ B.collapse (B.generator i) := by
    rw [← (ZFSet.isOrdinal_toZFSet δ).rank_le_iff_subset hg, Ordinal.rank_toZFSet]
    exact B.le_generator_rank hi δ hδ
  obtain e | h := (ZFSet.isOrdinal_toZFSet δ).eq_or_mem_of_subset hg hs
  · exact e.symm ▸ hm
  · exact (B.hull_transitive a).mem_trans h hm

theorem mem_hull_below (hκ : Order.IsSuccLimit κ) {δ : Ordinal.{u}} (hδ : δ < κ) :
    ∃ a < κ, δ.toZFSet ∈ B.hull a :=
  ⟨Order.succ δ, hκ.succ_lt hδ, B.toZFSet_subset_hull ho hi _
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ δ))⟩

theorem toZFSet_subset_hull_union (hκ : Order.IsSuccLimit κ) :
    κ.toZFSet ⊆ ZFSet.iUnion (fun i : κ.ToType => B.hull i) := by
  intro x hx
  obtain ⟨δ, hδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  obtain ⟨a, ha, hm⟩ := B.mem_hull_below ho hi hκ hδ
  refine ZFSet.mem_iUnion.mpr ⟨Ordinal.ToType.mk ⟨a, ha⟩, ?_⟩
  simpa only [Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using hm

end IndiscernibleTerms.Bank
end
end IU.CardinalFoundation

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language

universe u
noncomputable section

namespace IndiscernibleTerms.Bank

variable {L : Language.{u, u}} {X : ZFSet.{u}} [L.Structure ↥X] {P : Type u}
  (B : Bank L X P) {a b c : Ordinal.{u}} {s : L.Functions 2}

theorem support_relabel (e : a.ToType ↪o b.ToType) (t : Terms L P a) :
    (t.relabel (Sum.map e id)).varFinsetLeft = t.varFinsetLeft.image e := by
  induction t with
  | var i => cases i <;> simp
  | func _ _ ih => simp [ih, Finset.biUnion_image]

theorem eval_relabel (e : a.ToType ↪o b.ToType) (t : Terms L P a)
    (f : b.ToType → Index.{u}) :
    B.eval f (t.relabel (Sum.map e id)) = B.eval (f ∘ e) t := by
  rw [eval, Term.realize_relabel, Sum.elim_comp_map]
  rfl

/-- Place the image of the joint support and pull that placement back along e.
The parameter summand uses the original valuation throughout. -/
theorem read_relabel (e : a.ToType ↪o b.ToType) (t r : Terms L P a) :
    (B.readEq (t.relabel (Sum.map e id)) (r.relabel (Sum.map e id)) ↔ B.readEq t r) ∧
    (B.readMem (t.relabel (Sum.map e id)) (r.relabel (Sum.map e id)) ↔ B.readMem t r) := by
  let f : b.ToType → Index.{u} :=
    pairPlacement (t.relabel (Sum.map e id)) (r.relabel (Sum.map e id))
  have hf : StrictMonoOn f ↑((t.varFinsetLeft ∪ r.varFinsetLeft).image e) := by
    rw [Finset.image_union, ← support_relabel, ← support_relabel]
    exact place_strict _ _
  have hp : StrictMonoOn (f ∘ e) ↑(t.varFinsetLeft ∪ r.varFinsetLeft) := fun _ hx _ hy h =>
    hf (Finset.mem_image_of_mem e hx) (Finset.mem_image_of_mem e hy) (e.strictMono h)
  unfold readEq readMem
  rw [B.eval_relabel, B.eval_relabel]
  exact B.independent t r (f ∘ e) (pairPlacement t r) hp (place_strict _ _)

/-- The induced embedding of the original membership quotients. -/
def modelMap (e : a.ToType ↪o b.ToType) : B.Mem a ↪r B.Mem b where
  toFun := Quotient.map (Term.relabel (Sum.map e id)) fun t r => (B.read_relabel e t r).1.mpr
  inj' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro t r h
    exact (B.eq_iff t r).mpr ((B.read_relabel e t r).1.mp (Quotient.exact h))
  map_rel_iff' := by
    intro x y
    exact Quotient.inductionOn₂ x y fun t r => (B.read_relabel e t r).2

theorem modelMap_mk (e : a.ToType ↪o b.ToType) (t : Terms L P a) :
    B.modelMap e (Quotient.mk _ t) = Quotient.mk _ (t.relabel (Sum.map e id)) := rfl

theorem modelMap_generator (e : a.ToType ↪o b.ToType) (i : a.ToType) :
    B.modelMap e (B.generator i) = B.generator (e i) := rfl

theorem modelMap_named (e : a.ToType ↪o b.ToType) (p : P) :
    B.modelMap e (B.named a p) = B.named b p := rfl

theorem modelMap_eq_iff (e : a.ToType ↪o b.ToType) (x y : B.Model a) :
    B.modelMap e x = B.modelMap e y ↔ x = y := (B.modelMap e).inj

theorem modelMap_mem_iff (e : a.ToType ↪o b.ToType) (x y : B.Model a) :
    B.Mem b (B.modelMap e x) (B.modelMap e y) ↔ B.Mem a x y := (B.modelMap e).map_rel_iff

theorem modelMap_refl (x : B.Model a) :
    B.modelMap (OrderEmbedding.id a.ToType) x = x := by
  refine Quotient.inductionOn x ?_
  intro t
  rw [B.modelMap_mk]
  change Quotient.mk _ (t.relabel (Sum.map id id)) = _
  rw [Sum.map_id_id, Term.relabel_id]

theorem modelMap_trans (e : a.ToType ↪o b.ToType) (d : b.ToType ↪o c.ToType)
    (x : B.Model a) : B.modelMap (e.trans d) x = B.modelMap d (B.modelMap e x) := by
  refine Quotient.inductionOn x ?_
  intro t
  rw [B.modelMap_mk, B.modelMap_mk, B.modelMap_mk, Term.relabel_relabel, Sum.map_comp_map]
  rfl

variable (hs : Separates X s)

/-- Conjugate the quotient map by the two original collapse isomorphisms. -/
def hullMap (e : a.ToType ↪o b.ToType) :
    (fun x y : B.hull a => x.val ∈ y.val) ↪r (fun x y : B.hull b => x.val ∈ y.val) :=
  ((B.collapseIso hs a).symm.toRelEmbedding.trans (B.modelMap e)).trans
    (B.collapseIso hs b).toRelEmbedding

include hs

theorem hullMap_collapseIso (e : a.ToType ↪o b.ToType) (x : B.Model a) :
    B.hullMap hs e (B.collapseIso hs a x) = B.collapseIso hs b (B.modelMap e x) := by
  change B.collapseIso hs b (B.modelMap e ((B.collapseIso hs a).symm (B.collapseIso hs a x))) = _
  rw [RelIso.symm_apply_apply]

theorem hullMap_refl (x : B.hull a) :
    B.hullMap hs (OrderEmbedding.id a.ToType) x = x := by
  obtain ⟨q, rfl⟩ := (B.collapseIso hs a).surjective x
  rw [B.hullMap_collapseIso, B.modelMap_refl]

theorem hullMap_trans (e : a.ToType ↪o b.ToType) (d : b.ToType ↪o c.ToType)
    (x : B.hull a) :
    B.hullMap hs (e.trans d) x = B.hullMap hs d (B.hullMap hs e x) := by
  obtain ⟨q, rfl⟩ := (B.collapseIso hs a).surjective x
  rw [B.hullMap_collapseIso, B.hullMap_collapseIso, B.hullMap_collapseIso, B.modelMap_trans]

end IndiscernibleTerms.Bank
end
end IU.CardinalFoundation

namespace IU.CardinalFoundation

universe u
noncomputable section

namespace IndiscernibleTerms.Bank

variable {a b c : Ordinal.{u}}

/-- The canonical inclusion, preserving each ordinal position. -/
def inc (h : a ≤ b) : a.ToType ↪o b.ToType :=
  OrderEmbedding.ofStrictMono
    (fun i : a.ToType => Ordinal.ToType.mk ⟨i, lt_of_lt_of_le i.toOrd.property h⟩)
    (fun _ _ hij => Ordinal.ToType.mk.strictMono ((@Ordinal.ToType.mk a).symm.strictMono hij))

theorem inc_toOrd (h : a ≤ b) (i : a.ToType) : (inc h i : Ordinal) = (i : Ordinal) := by
  change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).val = _
  rw [OrderIso.symm_apply_apply]

theorem inc_refl (a : Ordinal.{u}) : inc (le_refl a) = OrderEmbedding.id a.ToType := by
  apply RelEmbedding.ext
  intro i
  exact (@Ordinal.ToType.mk a).symm.injective (Subtype.ext (inc_toOrd le_rfl i))

theorem inc_trans (h : a ≤ b) (k : b ≤ c) : inc (h.trans k) = (inc h).trans (inc k) := by
  apply RelEmbedding.ext
  intro i
  apply (@Ordinal.ToType.mk c).symm.injective
  apply Subtype.ext
  change (inc (h.trans k) i : Ordinal) = (inc k (inc h i) : Ordinal)
  rw [inc_toOrd, inc_toOrd, inc_toOrd]

theorem finite_upper_bound (ha : Order.IsSuccLimit a) (T : Finset a.ToType) :
    ∃ i : a.ToType, ∀ j ∈ T, j < i := by
  by_cases h : T.Nonempty
  · let m := T.max' h
    let i : a.ToType := Ordinal.ToType.mk ⟨Order.succ (m : Ordinal), ha.succ_lt m.toOrd.property⟩
    have hm : m < i := by
      apply (@Ordinal.ToType.mk a).symm.lt_iff_lt.mp
      simp only [i, OrderIso.symm_apply_apply]
      exact Order.lt_succ (m : Ordinal)
    exact ⟨i, fun j hj => lt_of_le_of_lt (T.le_max' j hj) hm⟩
  · exact ⟨Ordinal.ToType.mk ⟨0, ha.pos⟩, fun j hj => (h ⟨j, hj⟩).elim⟩

/-- Leave the early block fixed and place the tail at finite offsets from i.
Only the restriction to S needs to be increasing. -/
theorem finite_compression (ha : Order.IsSuccLimit a) (h : a ≤ b) (i : a.ToType)
    (S : Finset b.ToType) :
    ∃ r : b.ToType → a.ToType, StrictMonoOn r ↑S ∧
      (∀ j ∈ S, j < inc h i → inc h (r j) = j) ∧
      (∀ j ∈ S, inc h i ≤ j → i ≤ r j) := by
  let n (j : b.ToType) : ℕ :=
    if hj : j ∈ S then ((S.orderIsoOfFin rfl).symm ⟨j, hj⟩).val else 0
  have hn : StrictMonoOn n ↑S := by
    intro j hj k hk hjk
    simp only [n, dite_eq_left (show j ∈ S from hj), dite_eq_left (show k ∈ S from hk)]
    exact (S.orderIsoOfFin rfl).symm.strictMono (show (⟨j, hj⟩ : S) < ⟨k, hk⟩ from hjk)
  have early (j : b.ToType) (hj : j < inc h i) : (j : Ordinal) < a := by
    have lt : (j : Ordinal) < (inc h i : Ordinal) := (@Ordinal.ToType.mk b).symm.strictMono hj
    rw [inc_toOrd] at lt
    exact lt.trans i.toOrd.property
  let tail (j : b.ToType) : a.ToType :=
    Ordinal.ToType.mk ⟨(i : Ordinal) + n j, ha.add_natCast_lt i.toOrd.property (n j)⟩
  let r (j : b.ToType) : a.ToType :=
    if hj : j < inc h i then Ordinal.ToType.mk ⟨j, early j hj⟩ else tail j
  have fix (j : b.ToType) (hj : j < inc h i) : inc h (r j) = j := by
    apply (@Ordinal.ToType.mk b).symm.injective
    apply Subtype.ext
    change (inc h (r j) : Ordinal) = (j : Ordinal)
    rw [inc_toOrd]
    simp only [r, dite_eq_left hj, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
  have high (j : b.ToType) (hj : inc h i ≤ j) : i ≤ r j := by
    apply (@Ordinal.ToType.mk a).symm.le_iff_le.mp
    simp only [r, dite_eq_right hj.not_gt, tail, OrderIso.symm_apply_apply]
    exact (show (i : Ordinal) ≤ (i : Ordinal) + n j from le_self_add)
  refine ⟨r, ?_, fun j _ => fix j, fun j _ => high j⟩
  intro j hj k hk hjk
  by_cases hk' : k < inc h i
  · apply (inc h).lt_iff_lt.mp
    rw [fix j (hjk.trans hk'), fix k hk']
    exact hjk
  by_cases hj' : j < inc h i
  · refine lt_of_lt_of_le ?_ (high k (le_of_not_gt hk'))
    exact (inc h).lt_iff_lt.mp ((fix j hj').symm ▸ hj')
  simp only [r, dite_eq_right hj', dite_eq_right hk', tail, OrderIso.lt_iff_lt]
  exact add_lt_add_right (Nat.cast_lt.mpr (hn hj hk hjk)) (i : Ordinal)

end IndiscernibleTerms.Bank
end
end IU.CardinalFoundation

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language

universe u
noncomputable section

namespace IndiscernibleTerms.Bank

variable {L : Language.{u, u}} {P : Type u} {a b : Ordinal.{u}}

/-- Factor the syntax itself. No default generator at the smaller stage is needed,
even when that stage is empty. -/
theorem term_of_bounded_support (h : a ≤ b) (t : Terms L P b)
    (ht : ∀ j ∈ t.varFinsetLeft, (j : Ordinal) < a) :
    ∃ r : Terms L P a, r.relabel (Sum.map (inc h) id) = t := by
  induction t with
  | var v =>
    cases v with
    | inr p => exact ⟨.var (.inr p), rfl⟩
    | inl j =>
      let i : a.ToType := Ordinal.ToType.mk ⟨j, ht j (by simp)⟩
      have hij : inc h i = j := by
        apply (@Ordinal.ToType.mk b).symm.injective
        apply Subtype.ext
        change (inc h i : Ordinal) = (j : Ordinal)
        rw [inc_toOrd]
        simp only [i, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
      exact ⟨.var (.inl i), congrArg (fun k => (Term.var (.inl k) : Terms L P b)) hij⟩
  | func F ts ih =>
    have sub (k) := ih k (fun j hj => ht j (by
      rw [Term.varFinsetLeft]
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hj⟩))
    obtain ⟨rs, hrs⟩ := Classical.axiomOfChoice sub
    exact ⟨.func F rs, congrArg (Term.func F) (funext hrs)⟩

variable {X : ZFSet.{u}} [L.Structure ↥X] (B : Bank L X P) {s : L.Functions 2}

/-- Every class at a limit stage comes from a smaller stage. -/
theorem modelMap_cover (hb : Order.IsSuccLimit b) (q : B.Model b) :
    ∃ (a : Ordinal.{u}) (h : a < b) (p : B.Model a), B.modelMap (inc h.le) p = q := by
  refine Quotient.inductionOn q ?_
  intro t
  obtain ⟨i, hi⟩ := finite_upper_bound hb t.varFinsetLeft
  have h : (i : Ordinal) < b := i.toOrd.property
  obtain ⟨r, hr⟩ := term_of_bounded_support h.le t
    (fun j hj => (@Ordinal.ToType.mk b).symm.strictMono (hi j hj))
  refine ⟨i, h, Quotient.mk _ r, ?_⟩
  rw [B.modelMap_mk, hr]

/-- Transport coverage through exactly the same collapse isomorphisms. -/
theorem hullMap_cover (hs : Separates X s) (hb : Order.IsSuccLimit b) (y : B.hull b) :
    ∃ (a : Ordinal.{u}) (h : a < b) (x : B.hull a), B.hullMap hs (inc h.le) x = y := by
  obtain ⟨q, rfl⟩ := (B.collapseIso hs b).surjective y
  obtain ⟨a, h, p, rfl⟩ := B.modelMap_cover hb q
  exact ⟨a, h, B.collapseIso hs a p, B.hullMap_collapseIso hs (inc h.le) p⟩

end IndiscernibleTerms.Bank
end
end IU.CardinalFoundation

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language
open scoped Cardinal

universe u
noncomputable section

namespace IndiscernibleTerms.Bank

variable {L : Language.{u, u}} {X : ZFSet.{u}} [L.Structure ↥X] {P : Type u}
  (B : Bank L X P) {κ : Cardinal.{u}} {a : Ordinal.{u}}

/-- The exact rank formula for a range takes a supremum of successor ranks.
Regularity keeps the supremum below the initial ordinal. -/
private theorem rank_range_lt {ι : Type u} (hκ : κ.IsInaccessible) (hι : #ι < κ)
    (f : ι → ZFSet.{u}) (hf : ∀ i, (f i).rank < κ.ord) :
    (ZFSet.range f).rank < κ.ord := by
  rw [ZFSet.rank_range]
  exact Ordinal.iSup_lt_of_lt_cof (hι.trans_le hκ.le_cof_ord)
    (fun i => (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).succ_lt (hf i))

variable (hκ : κ.IsInaccessible) (hP : #P < κ)
  (hL : #(Σ n, L.Functions n) < κ) (ha : a < κ.ord)

include hκ hP hL ha

/-- The term encoding counts the generators, parameters and function symbols. -/
theorem model_card_lt : #(B.Model a) < κ := by
  refine Cardinal.mk_quotient_le.trans_lt (Term.card_le.trans_lt (max_lt hκ.aleph0_lt ?_))
  simp only [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.mk_toType]
  exact Cardinal.add_lt_of_lt hκ.aleph0_lt.le
    (Cardinal.add_lt_of_lt hκ.aleph0_lt.le (Cardinal.lt_ord.mp ha) hP) hL

theorem collapse_rank_lt (q : B.Model a) : (B.collapse q).rank < κ.ord := by
  induction q using (IUActualIndiscernibleTermWellFounded B a).induction with
  | h q ih =>
    have small : #{p // B.Mem a p q} < κ :=
      (Cardinal.mk_subtype_le _).trans_lt (B.model_card_lt hκ hP hL ha)
    rw [collapse, WellFounded.fix_eq]
    exact rank_range_lt hκ small (fun p => B.collapse p.val) (fun p => ih p.val p.property)

theorem hull_rank_lt : (B.hull a).rank < κ.ord :=
  rank_range_lt hκ (B.model_card_lt hκ hP hL ha) B.collapse (B.collapse_rank_lt hκ hP hL ha)

theorem hull_mem_vonNeumann : B.hull a ∈ ZFSet.vonNeumann κ.ord :=
  ZFSet.mem_vonNeumann.mpr (B.hull_rank_lt hκ hP hL ha)

end IndiscernibleTerms.Bank
end
end IU.CardinalFoundation


namespace IU.CardinalFoundation.Relative.LevelObservation

open FirstOrder FirstOrder.Language IndiscernibleTerms
universe u

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A : ZFSet.{u}}
  {L : Language.{u,u}} {X : ZFSet.{u}} [L.Structure ↥X] {P : Type u}
  (h : LevelObservation level) (B : Bank L X P) {κ : Ordinal.{u}}
  (stages : ∀ a < κ, ∃ stage, InternalStages A (B.hull a) stage)
  (bound : ∀ a < κ, (B.hull a).rank < κ)

include h stages in
/-- Stage witnesses for the actual collapses are an explicit input. -/
theorem hull_eq_level_rank {a : Ordinal.{u}} (ha : a < κ) :
    B.hull a = level A (B.hull a).rank := by
  obtain ⟨stage, hs⟩ := stages a ha
  rw [h.rank_eq_height (B.hull_transitive a) hs]
  exact h.recognize (B.hull_transitive a) hs

include h stages bound in
theorem hull_unique_earlier_level {a : Ordinal.{u}} (ha : a < κ) :
    ∃! b, b < κ ∧ B.hull a = level A b := by
  refine ⟨_, ⟨bound a ha, h.hull_eq_level_rank B stages ha⟩, ?_⟩
  rintro b ⟨-, hb⟩
  exact (h.rank_eq A b).symm.trans (congrArg ZFSet.rank hb).symm

include h stages bound in
theorem hull_proper {a : Ordinal.{u}} (ha : a < κ) :
    B.hull a ∈ level A κ ∧ B.hull a ⊂ level A κ := by
  have hm : B.hull a ∈ level A κ := by
    rw [h.hull_eq_level_rank B stages ha]
    exact h.mem_of_lt A (bound a ha)
  exact ⟨hm, (h.transitive A κ).subset_of_mem hm, ZFSet.not_subset_of_mem hm⟩

variable (ho : ∀ i, (B.point i).val.IsOrdinal)
  (hi : ∀ i j, i < j → (B.point i).val ∈ (B.point j).val)
  (hκ : Order.IsSuccLimit κ)
include ho hi hκ

/-- Arbitrarily large ordinals below κ occur as actual members of the hulls.
Thus the ranks of the hulls exceed each such ordinal somewhere. -/
theorem hull_ranks_unbounded {b : Ordinal.{u}} (hb : b < κ) :
    ∃ a < κ, b < (B.hull a).rank := by
  obtain ⟨a, ha, hm⟩ := B.mem_hull_below ho hi hκ hb
  exact ⟨a, ha, by simpa only [Ordinal.rank_toZFSet] using ZFSet.rank_lt_of_mem hm⟩

include h stages bound in
/-- Conditional identification of the literal union of the earlier collapses.
No compatibility of chosen presentations of the stages is required. -/
theorem hull_union_eq :
    ZFSet.iUnion (fun i : κ.ToType => B.hull i) = level A κ := by
  apply ZFSet.ext
  intro y
  rw [ZFSet.mem_iUnion, h.limit_iff A hκ]
  constructor
  · rintro ⟨i, hy⟩
    have hiκ : (i : Ordinal.{u}) < κ := i.toOrd.property
    exact ⟨_, bound _ hiκ, h.hull_eq_level_rank B stages hiκ ▸ hy⟩
  · rintro ⟨b, hb, hy⟩
    obtain ⟨a, ha, hba⟩ := hull_ranks_unbounded B ho hi hκ hb
    have hy' : y ∈ B.hull a := by
      rw [h.hull_eq_level_rank B stages ha]
      exact h.monotone A hba.le hy
    refine ⟨Ordinal.ToType.mk ⟨a, ha⟩, ?_⟩
    simpa only [Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using hy'

end IU.CardinalFoundation.Relative.LevelObservation


namespace IU.CardinalFoundation.Relative.LevelObservation

open FirstOrder FirstOrder.Language IndiscernibleTerms
open scoped Cardinal Ordinal
universe u

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A : ZFSet.{u}}
  {L : Language.{u,u}} {X : ZFSet.{u}} [L.Structure ↥X] {P : Type u}
  (h : LevelObservation level) (B : Bank L X P) {κ : Cardinal.{u}}
  (hκ : κ.IsInaccessible) (hP : #P < κ) (hL : #(Σ n, L.Functions n) < κ)

include hκ in
/-- The limit indices below κ are cofinal, witnessed by b + ω. -/
theorem later_limit {b : Ordinal.{u}} (hb : b < κ.ord) :
    ∃ a < κ.ord, Order.IsSuccLimit a ∧ b < a := by
  refine ⟨b + ω, ?_, Ordinal.isSuccLimit_add b Ordinal.isSuccLimit_omega0,
    lt_add_of_pos_right b Ordinal.omega0_pos⟩
  rw [Cardinal.lt_ord, Ordinal.card_add, Ordinal.card_omega0]
  exact Cardinal.add_lt_of_lt hκ.aleph0_lt.le (Cardinal.lt_ord.mp hb) hκ.aleph0_lt

include h hκ hP hL

/-- Recognition at a single index suffices for this proper earlier level.
The rank bound is obtained from the size of the syntax. -/
theorem hull_earlier_level {a : Ordinal.{u}} (ha : a < κ.ord)
    (hs : ∃ stage, InternalStages A (B.hull a) stage) :
    (∃! b, b < κ.ord ∧ B.hull a = level A b) ∧
    B.hull a ∈ level A κ.ord ∧ B.hull a ⊂ level A κ.ord := by
  obtain ⟨stage, hstage⟩ := hs
  have eq : B.hull a = level A (B.hull a).rank := by
    rw [h.rank_eq_height (B.hull_transitive a) hstage]
    exact h.recognize (B.hull_transitive a) hstage
  have hr := B.hull_rank_lt hκ hP hL ha
  have hm : B.hull a ∈ level A κ.ord := eq.symm ▸ h.mem_of_lt A hr
  refine ⟨⟨_, ⟨hr, eq⟩, ?_⟩, hm, (h.transitive A κ.ord).subset_of_mem hm,
    ZFSet.not_subset_of_mem hm⟩
  rintro b ⟨-, hb⟩
  exact (h.rank_eq A b).symm.trans (congrArg ZFSet.rank hb).symm

variable (ho : ∀ i, (B.point i).val.IsOrdinal)
  (hi : ∀ i j, i < j → (B.point i).val ∈ (B.point j).val)
include ho hi

theorem hull_union_inaccessible
    (stages : ∀ a < κ.ord, ∃ stage, InternalStages A (B.hull a) stage) :
    ZFSet.iUnion (fun i : κ.ord.ToType => B.hull i) = level A κ.ord :=
  h.hull_union_eq B stages (fun _ ha => B.hull_rank_lt hκ hP hL ha) ho hi
    (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le)

/-- For the union of limit-indexed hulls, no stage witnesses at successor
indices or at zero are needed. -/
theorem limit_hull_union_inaccessible
    (stages : ∀ a < κ.ord, Order.IsSuccLimit a → ∃ stage, InternalStages A (B.hull a) stage) :
    ZFSet.iUnion (fun i : {b : Set.Iio κ.ord // Order.IsSuccLimit b.val} => B.hull i.val.val) =
      level A κ.ord := by
  apply ZFSet.ext
  intro y
  rw [ZFSet.mem_iUnion]
  constructor
  · rintro ⟨i, hy⟩
    exact (h.hull_earlier_level B hκ hP hL i.val.property
      (stages _ i.val.property i.property)).2.2.1 hy
  · intro hy
    obtain ⟨b, hb, hyb⟩ :=
      (h.limit_iff A (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le) y).mp hy
    obtain ⟨a, ha, hl, hba⟩ := later_limit hκ hb
    have hm : b.toZFSet ∈ B.hull a :=
      B.toZFSet_subset_hull ho hi a (Ordinal.toZFSet_mem_toZFSet_iff.mpr hba)
    obtain ⟨c, ⟨-, eq⟩, -⟩ := (h.hull_earlier_level B hκ hP hL ha (stages a ha hl)).1
    refine ⟨⟨⟨a, ha⟩, hl⟩, ?_⟩
    change y ∈ B.hull a
    rw [eq] at hm ⊢
    exact h.monotone A ((h.toZFSet_mem_iff A).mp hm).le hyb

end IU.CardinalFoundation.Relative.LevelObservation

namespace IU.CardinalFoundation
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open IndiscernibleTerms Relative

universe u
noncomputable section
variable {L : Language.{u, u}} {X A : ZFSet.{u}} [L.Structure ↥X] {P : Type u}
  {B : Bank L X P} {s : L.Functions 2} {a : Ordinal.{u}} {m n : ℕ}

/-- A symbol of the original language selects a counterexample whenever there is one.
Only the actual structure on X occurs in this condition. -/
def HasWitnesses (L : Language.{u, u}) (X A : ZFSet.{u}) [L.Structure ↥X] : Prop :=
  let := structureOn A X
  ∀ {m n : ℕ} (φ : language.BoundedFormula (Fin m) (n + 1)),
    ∃ k : L.Functions (m + n), ∀ (v : Fin m → ↥X) (w : Fin n → ↥X),
      φ.Realize v (Fin.snoc w (funMap k (Fin.append v w))) →
      ∀ x : X, φ.Realize v (Fin.snoc w x)

namespace IndiscernibleTerms.Bank

def atHull (B : Bank L X P) (t : Terms L P a) : B.hull a :=
  ⟨B.collapse (Quotient.mk (B.termSetoid a) t), ZFSet.mem_range_self _⟩

private theorem var_only {α : Type} (t : language.Term α) : ∃ i, t = .var i := by
  cases t with
  | var i => exact ⟨i, rfl⟩
  | func k _ => exact Empty.elim k

private theorem eval_pair (B : Bank L X P) (hs : Separates X s)
    {S : Finset a.ToType} {f : a.ToType → Index.{u}} (hf : StrictMonoOn f ↑S)
    {t r : Terms L P a} (ht : t.varFinsetLeft ⊆ S) (hr : r.varFinsetLeft ⊆ S) :
    (B.atHull t = B.atHull r ↔ B.eval f t = B.eval f r) ∧
    ((B.atHull t).val ∈ (B.atHull r).val ↔ (B.eval f t).val ∈ (B.eval f r).val) := by
  have sub := Finset.union_subset ht hr
  have h := B.independent t r (pairPlacement t r) f (place_strict _ _)
    (fun _ hi _ hj hij => hf (sub hi) (sub hj) hij)
  change (B.collapseIso hs a (Quotient.mk _ t) = B.collapseIso hs a (Quotient.mk _ r) ↔ _) ∧
    (B.collapse (Quotient.mk _ t) ∈ B.collapse (Quotient.mk _ r) ↔ _)
  rw [(B.collapseIso hs a).injective.eq_iff, B.eq_iff, B.collapse_mem_iff hs, B.mem_iff]
  exact h

private theorem eval_snoc {S : Finset a.ToType} {v : Fin n → Terms L P a}
    (hv : ∀ i, (v i).varFinsetLeft ⊆ S) {t : Terms L P a} (ht : t.varFinsetLeft ⊆ S) :
    ∀ i, (Fin.snoc (α := fun _ => Terms L P a) v t i).varFinsetLeft ⊆ S := by
  intro i
  cases i using Fin.lastCases with
  | last => simpa using ht
  | cast j => simpa using hv j

private theorem covers_app {S : Finset a.ToType} {v : Fin m → Terms L P a}
    {w : Fin n → Terms L P a} (hv : ∀ i, (v i).varFinsetLeft ⊆ S)
    (hw : ∀ i, (w i).varFinsetLeft ⊆ S) (k : L.Functions (m + n)) :
    (Term.func k (Fin.append v w)).varFinsetLeft ⊆ S := by
  intro i hi
  rw [Term.varFinsetLeft, Finset.mem_biUnion] at hi
  obtain ⟨j, -, hj⟩ := hi
  cases j using Fin.addCases with
  | left j => rw [Fin.append_left] at hj; exact hv j hj
  | right j => rw [Fin.append_right] at hj; exact hw j hj

private theorem eval_app (B : Bank L X P) (f : a.ToType → Index.{u})
    (v : Fin m → Terms L P a) (w : Fin n → Terms L P a) (k : L.Functions (m + n)) :
    B.eval f (Term.func k (Fin.append v w)) =
      funMap k (Fin.append (B.eval f ∘ v) (B.eval f ∘ w)) := by
  unfold eval
  rw [Term.realize_func]
  apply congrArg (funMap k)
  funext i
  cases i using Fin.addCases <;> simp

private theorem var_realize {M : Type*} [language.Structure M] {α : Type*}
    (u : α → M) (v : Fin m → α) (w : Fin n → α) (i : Fin m ⊕ Fin n) :
    (Term.var (L := language) i).realize (Sum.elim (u ∘ v) (u ∘ w)) = u (Sum.elim v w i) := by
  cases i <;> rfl

private theorem union_support {S : Finset a.ToType} {v : Fin m → Terms L P a}
    {w : Fin n → Terms L P a} (hv : ∀ i, (v i).varFinsetLeft ⊆ S)
    (hw : ∀ i, (w i).varFinsetLeft ⊆ S) (i : Fin m ⊕ Fin n) :
    (Sum.elim v w i).varFinsetLeft ⊆ S := by
  cases i with
  | inl i => exact hv i
  | inr i => exact hw i

theorem atHull_surjective (B : Bank L X P) (a : Ordinal.{u}) :
    Function.Surjective (B.atHull (a := a)) := by
  intro x
  obtain ⟨q, e⟩ := ZFSet.mem_range.mp x.property
  refine ⟨q.out, Subtype.ext ?_⟩
  change B.collapse (Quotient.mk _ q.out) = x.val
  rwa [Quotient.out_eq]

/-- Transfer a formula at any placement of its term parameters. At a quantifier
the witness term still uses the old support. A second placement can therefore
include an arbitrary new representative without moving the truth of this test. -/
theorem transfer_bd (U : B.Unary A) (hs : Separates X s) (hwit : HasWitnesses L X A)
    (φ : language.BoundedFormula (Fin m) n)
    (v : Fin m → Terms L P a) (w : Fin n → Terms L P a)
    {S : Finset a.ToType} (hv : ∀ i, (v i).varFinsetLeft ⊆ S)
    (hw : ∀ i, (w i).varFinsetLeft ⊆ S) (f : a.ToType → Index.{u}) (hf : StrictMonoOn f ↑S) :
    @BoundedFormula.Realize language ↥(B.hull a) (structureOn (U.predImage a) (B.hull a)) _ _
      φ (B.atHull ∘ v) (B.atHull ∘ w) ↔
    @BoundedFormula.Realize language ↥X (structureOn A X) _ _ φ (B.eval f ∘ v) (B.eval f ∘ w) := by
  let := structureOn A X
  let := structureOn (U.predImage a) (B.hull a)
  induction φ generalizing S f with
  | falsum => exact Iff.rfl
  | equal t r =>
    obtain ⟨i, rfl⟩ := var_only t
    obtain ⟨j, rfl⟩ := var_only r
    rw [BoundedFormula.Realize, BoundedFormula.Realize]
    simp only [var_realize]
    exact (B.eval_pair hs hf (union_support hv hw i) (union_support hv hw j)).1
  | rel R ts =>
    cases R with
    | mem =>
      obtain ⟨i, hi⟩ := var_only (ts 0)
      obtain ⟨j, hj⟩ := var_only (ts 1)
      rw [BoundedFormula.Realize, BoundedFormula.Realize]
      change ((ts 0).realize (Sum.elim (B.atHull ∘ v) (B.atHull ∘ w))).val ∈ ((ts 1).realize (Sum.elim (B.atHull ∘ v) (B.atHull ∘ w))).val ↔
        ((ts 0).realize (Sum.elim (B.eval f ∘ v) (B.eval f ∘ w))).val ∈ ((ts 1).realize (Sum.elim (B.eval f ∘ v) (B.eval f ∘ w))).val
      simp only [hi, hj, var_realize]
      exact (B.eval_pair hs hf (union_support hv hw i) (union_support hv hw j)).2
    | pred =>
      obtain ⟨i, hi⟩ := var_only (ts 0)
      rw [BoundedFormula.Realize, BoundedFormula.Realize]
      change ((ts 0).realize (Sum.elim (B.atHull ∘ v) (B.atHull ∘ w))).val ∈ U.predImage a ↔ ((ts 0).realize (Sum.elim (B.eval f ∘ v) (B.eval f ∘ w))).val ∈ A
      simp only [hi, var_realize]
      have sub := union_support hv hw i
      exact (U.mem_predImage hs (Quotient.mk _ (Sum.elim v w i))).trans
        (U.pred_mk _ f (fun _ hx _ hy hxy => hf (sub hx) (sub hy) hxy))
  | imp _ _ ih jh =>
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp]
    exact imp_congr (ih w hv hw f hf) (jh w hv hw f hf)
  | @all n φ ih =>
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    obtain ⟨k, hk⟩ := hwit φ
    let t := Term.func k (Fin.append v w)
    have bridge {D : Finset a.ToType} (hD : S ⊆ D) (g : a.ToType → Index.{u})
        (hg : StrictMonoOn g ↑D) (r : Terms L P a) (hr : r.varFinsetLeft ⊆ D) :
        φ.Realize (B.atHull ∘ v) (Fin.snoc (B.atHull ∘ w) (B.atHull r)) ↔
        φ.Realize (B.eval g ∘ v) (Fin.snoc (B.eval g ∘ w) (B.eval g r)) := by
      rw [← Fin.comp_snoc, ← Fin.comp_snoc]
      exact ih _ (fun i => (hv i).trans hD) (eval_snoc (fun i => (hw i).trans hD) hr) g hg
    have ht : t.varFinsetLeft ⊆ S := covers_app hv hw k
    have b := bridge (Finset.Subset.refl S) f hf t ht
    constructor
    · intro h
      apply hk
      rw [← B.eval_app]
      exact b.mp (h _)
    · intro h x
      obtain ⟨r, rfl⟩ := B.atHull_surjective a x
      let D := S ∪ r.varFinsetLeft
      let g : a.ToType → Index.{u} := place _ D.countable_toSet
      have bg := bridge (D := D) Finset.subset_union_left g (place_strict _ _)
      apply (bg r Finset.subset_union_right).mpr
      apply hk
      rw [← B.eval_app]
      exact (bg t (ht.trans Finset.subset_union_left)).mp (b.mpr (h _))

/-- Transfer in the two-relation language with actual set membership. -/
theorem transfer_formula (U : B.Unary A) (hs : Separates X s) (hwit : HasWitnesses L X A)
    (φ : language.Formula (Fin m)) (v : Fin m → Terms L P a)
    {S : Finset a.ToType} (hv : ∀ i, (v i).varFinsetLeft ⊆ S)
    (f : a.ToType → Index.{u}) (hf : StrictMonoOn f ↑S) :
    @Formula.Realize language ↥(B.hull a) (structureOn (U.predImage a) (B.hull a)) _
      φ (B.atHull ∘ v) ↔
    @Formula.Realize language ↥X (structureOn A X) _ φ (B.eval f ∘ v) := by
  have h := transfer_bd U hs hwit φ v Fin.elim0 hv (fun i => Fin.elim0 i) f hf
  unfold Formula.Realize
  convert h using 2

theorem ordinal_eval (U : B.Unary A) (hs : Separates X s) (hwit : HasWitnesses L X A)
    (ht : X.IsTransitive) (t : Terms L P a) (f : a.ToType → Index.{u})
    (hf : StrictMonoOn f ↑t.varFinsetLeft) :
    (B.atHull t).val.IsOrdinal ↔ (B.eval f t).val.IsOrdinal := by
  rw [← realize_ordinalFormula (U.predImage a) _ (B.hull_transitive a),
    ← realize_ordinalFormula A _ ht]
  have e := transfer_formula U hs hwit ordinalFormula (fun _ => t)
    (fun _ => Finset.Subset.refl _) f hf
  convert e using 2 <;> funext i <;> rw [Fin.eq_zero i] <;> rfl

variable {b : Ordinal.{u}}

/-- Every order embedding of indices induces an elementary map between the
actual collapsed structures for the membership and predicate language. -/
theorem hullMap_elementary (U : B.Unary A) (hs : Separates X s) (hwit : HasWitnesses L X A)
    (e : a.ToType ↪o b.ToType) (φ : language.Formula (Fin m)) (v : Fin m → ↥(B.hull a)) :
    @Formula.Realize language ↥(B.hull b) (structureOn (U.predImage b) (B.hull b)) _
      φ (B.hullMap hs e ∘ v) ↔
    @Formula.Realize language ↥(B.hull a) (structureOn (U.predImage a) (B.hull a)) _ φ v := by
  choose t ht using fun i => B.atHull_surjective a (v i)
  let r := fun i => (t i).relabel (Sum.map e id)
  let S := Finset.univ.biUnion fun i => (t i).varFinsetLeft
  have sub (i) : (t i).varFinsetLeft ⊆ S :=
    Finset.subset_biUnion_of_mem (fun i => (t i).varFinsetLeft) (Finset.mem_univ i)
  have sub' (i) : (r i).varFinsetLeft ⊆ S.image e := by
    unfold r
    rw [support_relabel]
    exact Finset.image_mono e (sub i)
  let f : b.ToType → Index.{u} := place _ (S.image e).countable_toSet
  have hf : StrictMonoOn f ↑(S.image e) := place_strict _ _
  have he : StrictMonoOn (f ∘ e) ↑S :=
    fun _ hi _ hj hij => hf (Finset.mem_image_of_mem e hi) (Finset.mem_image_of_mem e hj)
      (e.strictMono hij)
  have eq : B.hullMap hs e ∘ v = B.atHull ∘ r := by
    funext i
    rw [Function.comp_apply, ← ht i]
    exact B.hullMap_collapseIso hs e (Quotient.mk _ (t i))
  have val : B.eval f ∘ r = B.eval (f ∘ e) ∘ t := funext fun i => B.eval_relabel e (t i) f
  rw [eq, transfer_formula U hs hwit φ r sub' f hf, val,
    ← transfer_formula U hs hwit φ t sub (f ∘ e) he, show B.atHull ∘ t = v from funext ht]

end IndiscernibleTerms.Bank
end
end IU.CardinalFoundation


namespace IU.CardinalFoundation.Relative

open FirstOrder FirstOrder.Language
universe u

private def memAt {k n : ℕ} (x y : Fin k ⊕ Fin n) : language.BoundedFormula (Fin k) n :=
  Relations.boundedFormula₂ (L := language) Rel.mem (.var x) (.var y)

/-- No member of the domain belongs to x. -/
def zeroFormula : language.Formula (Fin 1) :=
  .all (memAt (.inr 0) (.inl 0)).not

theorem realize_zeroFormula (A X : ZFSet.{u}) (ht : X.IsTransitive) (x : X) :
    @Formula.Realize language ↥X (structureOn A X) _ zeroFormula ![x] ↔ x.val = ∅ := by
  let := structureOn A X
  simp only [zeroFormula, memAt, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_not, BoundedFormula.realize_rel₂]
  change (∀ z : X, z.val ∉ x.val) ↔ _
  rw [ZFSet.eq_empty]
  exact ⟨fun h z hz => h ⟨z, ht.mem_trans hz x.property⟩ hz, fun h z => h z.val⟩

/-- The second free variable is the von Neumann successor of the first. -/
def succFormula : language.Formula (Fin 2) :=
  .all ((memAt (.inr 0) (.inl 1)).iff
    ((Term.var (.inr 0)).bdEqual (.var (.inl 0)) ⊔ memAt (.inr 0) (.inl 0)))

theorem realize_succFormula (A X : ZFSet.{u}) (ht : X.IsTransitive) (x y : X) :
    @Formula.Realize language ↥X (structureOn A X) _ succFormula ![x,y] ↔
      y.val = insert x.val x.val := by
  let := structureOn A X
  simp only [succFormula, memAt, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    BoundedFormula.realize_rel₂]
  change (∀ z : X, z.val ∈ y.val ↔ z = x ∨ z.val ∈ x.val) ↔ _
  simp only [Subtype.ext_iff, ← ZFSet.mem_insert_iff]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      exact (h ⟨z, ht.mem_trans hz y.property⟩).mp hz
    · intro hz
      have hzX : z ∈ X := by
        rcases ZFSet.mem_insert_iff.mp hz with rfl | hx
        · exact x.property
        · exact ht.mem_trans hx x.property
      exact (h ⟨z, hzX⟩).mpr hz
  · intro h z
    rw [h]

/-- Nonempty, with a strictly later member above each member. -/
def limitFormula : language.Formula (Fin 1) :=
  zeroFormula.not ⊓ .all ((memAt (.inr 0) (.inl 0)).imp
    ((memAt (.inr 1) (.inl 0) ⊓ memAt (.inr 0) (.inr 1)).ex))

theorem realize_limitFormula (A X : ZFSet.{u}) (ht : X.IsTransitive) (x : X)
    (hx : x.val.IsOrdinal) :
    @Formula.Realize language ↥X (structureOn A X) _ limitFormula ![x] ↔
      Order.IsSuccLimit x.val.rank := by
  let := structureOn A X
  rw [limitFormula, Formula.realize_inf, Formula.realize_not, realize_zeroFormula A X ht x,
    Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
  simp only [memAt, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_rel₂]
  change (x.val ≠ ∅ ∧ ∀ z : X, z.val ∈ x.val → ∃ w : X, w.val ∈ x.val ∧ z.val ∈ w.val) ↔ _
  have hzero := hx.rank_inj ZFSet.isOrdinal_empty
  rw [ZFSet.rank_empty] at hzero
  refine and_congr (not_congr hzero.symm) ?_
  have hmem {b : Ordinal.{u}} : b.toZFSet ∈ x.val ↔ b < x.val.rank := by
    rw [← Ordinal.toZFSet_mem_toZFSet_iff, hx.toZFSet_rank_eq]
  constructor
  · intro h b hb
    have hm := hmem.mpr hb
    obtain ⟨w, hw, hw'⟩ := h ⟨b.toZFSet, ht.mem_trans hm x.property⟩ hm
    exact ⟨w.val.rank, by simpa only [Ordinal.rank_toZFSet] using ZFSet.rank_lt_of_mem hw',
      ZFSet.rank_lt_of_mem hw⟩
  · intro h z hz
    obtain ⟨b, hzb, hb⟩ := h z.val.rank (ZFSet.rank_lt_of_mem hz)
    have hm := hmem.mpr hb
    refine ⟨⟨b.toZFSet, ht.mem_trans hm x.property⟩, hm, ?_⟩
    exact (hx.mem hz).toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hzb

end IU.CardinalFoundation.Relative


namespace IU.CardinalFoundation.IndiscernibleTerms.Bank

open FirstOrder FirstOrder.Language Relative
universe u

variable {L : Language.{u,u}} {X A : ZFSet.{u}} [L.Structure ↥X] {P : Type u}
  {B : Bank L X P} {s : L.Functions 2} {a : Ordinal.{u}}
  (U : B.Unary A) (hs : Separates X s) (hwit : HasWitnesses L X A) (ht : X.IsTransitive)
  {S : Finset a.ToType} {f : a.ToType → Index.{u}} (hf : StrictMonoOn f ↑S)
  {t : Terms L P a} (ht' : t.varFinsetLeft ⊆ S)
include U hs hwit ht hf ht'

theorem transfer_ordinal : (B.atHull t).val.IsOrdinal ↔ (B.eval f t).val.IsOrdinal :=
  ordinal_eval U hs hwit ht t f (fun _ hi _ hj hij => hf (ht' hi) (ht' hj) hij)

theorem transfer_zero : (B.atHull t).val = ∅ ↔ (B.eval f t).val = ∅ := by
  rw [← realize_zeroFormula (U.predImage a) _ (B.hull_transitive a),
    ← realize_zeroFormula A _ ht]
  have e := transfer_formula U hs hwit zeroFormula (fun _ => t) (fun _ => ht') f hf
  convert e using 2 <;> funext i <;> rw [Fin.eq_zero i] <;> rfl

theorem transfer_succ {r : Terms L P a} (hr : r.varFinsetLeft ⊆ S) :
    (B.atHull r).val = insert (B.atHull t).val (B.atHull t).val ↔
      (B.eval f r).val = insert (B.eval f t).val (B.eval f t).val := by
  rw [← realize_succFormula (U.predImage a) _ (B.hull_transitive a),
    ← realize_succFormula A _ ht]
  have hv : ∀ i : Fin 2, (![t,r] i).varFinsetLeft ⊆ S := by
    intro i
    cases i using Fin.cases with
    | zero => exact ht'
    | succ j => rw [Fin.eq_zero j]; exact hr
  have e := transfer_formula U hs hwit succFormula ![t,r] hv f hf
  convert e using 2 <;> funext i <;> cases i using Fin.cases with
  | zero => rfl
  | succ j => rw [Fin.eq_zero j]; rfl

theorem transfer_limit (ot : (B.atHull t).val.IsOrdinal) :
    Order.IsSuccLimit (B.atHull t).val.rank ↔ Order.IsSuccLimit (B.eval f t).val.rank := by
  have oe := (transfer_ordinal U hs hwit ht hf ht').mp ot
  rw [← realize_limitFormula (U.predImage a) _ (B.hull_transitive a) _ ot,
    ← realize_limitFormula A _ ht _ oe]
  have e := transfer_formula U hs hwit limitFormula (fun _ => t) (fun _ => ht') f hf
  convert e using 2 <;> funext i <;> rw [Fin.eq_zero i] <;> rfl

end IU.CardinalFoundation.IndiscernibleTerms.Bank

namespace IU.CardinalFoundation.Relative

open FirstOrder FirstOrder.Language
universe u
noncomputable section

variable {α β : Type} {n k : ℕ}

/-- Rename the free variables and guard every quantifier by membership in d.
The original bound variables keep their de Bruijn levels. -/
def within (f : α → β) (d : β) :
    ∀ {k : ℕ}, language.BoundedFormula α k → language.BoundedFormula β k
  | _, .falsum => .falsum
  | _, .equal t s => .equal (t.relabel (Sum.map f id)) (s.relabel (Sum.map f id))
  | _, .rel R ts => .rel R fun i => (ts i).relabel (Sum.map f id)
  | _, .imp φ ψ => .imp (within f d φ) (within f d ψ)
  | k, .all φ => .all ((Relations.boundedFormula₂ (L := language) Rel.mem
      (.var (.inr (Fin.last k))) (.var (.inl d))).imp (within f d φ))

private theorem within_term {X D : ZFSet.{u}} [language.Structure ↥X] [language.Structure ↥D]
    {f : α → β} {v : β → ↥X} {w : α → ↥D} (hv : ∀ i, (v (f i)).val = (w i).val)
    {xs : Fin k → ↥X} {ys : Fin k → ↥D} (hs : ∀ i, (xs i).val = (ys i).val)
    (t : language.Term (α ⊕ Fin k)) :
    ((t.relabel (Sum.map f id)).realize (Sum.elim v xs)).val =
      (t.realize (Sum.elim w ys)).val := by
  cases t with
  | var i => exact Sum.rec hv hs i
  | func F _ => exact Empty.elim F

theorem realize_within (A X : ZFSet.{u}) (ht : X.IsTransitive) (d : X)
    (f : α → β) (j : β) (v : β → ↥X) (w : α → ↥d.val) (hd : v j = d)
    (hv : ∀ i, (v (f i)).val = (w i).val) (φ : language.BoundedFormula α k)
    (xs : Fin k → ↥X) (ys : Fin k → ↥d.val) (hs : ∀ i, (xs i).val = (ys i).val) :
    @BoundedFormula.Realize language ↥X (structureOn A X) _ _ (within f j φ) v xs ↔
    @BoundedFormula.Realize language ↥d.val (structureOn A d.val) _ _ φ w ys := by
  let := structureOn A X
  let := structureOn A d.val
  induction φ with
  | falsum => exact Iff.rfl
  | equal t s =>
    simp only [within, BoundedFormula.Realize, Subtype.ext_iff, within_term hv hs]
  | rel R ts =>
    cases R with
    | mem =>
      change (((ts 0).relabel (Sum.map f id)).realize (Sum.elim v xs)).val ∈
        (((ts 1).relabel (Sum.map f id)).realize (Sum.elim v xs)).val ↔
        ((ts 0).realize (Sum.elim w ys)).val ∈ ((ts 1).realize (Sum.elim w ys)).val
      rw [within_term hv hs, within_term hv hs]
    | pred =>
      change (((ts 0).relabel (Sum.map f id)).realize (Sum.elim v xs)).val ∈ A ↔
        ((ts 0).realize (Sum.elim w ys)).val ∈ A
      rw [within_term hv hs]
  | imp _ _ ih₁ ih₂ =>
    exact imp_congr (ih₁ xs ys hs) (ih₂ xs ys hs)
  | @all k φ ih =>
    simp only [within, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Fin.snoc_last, hd]
    have step (x : X) (y : d.val) (hxy : x.val = y.val) :
        (within f j φ).Realize v (Fin.snoc xs x) ↔ φ.Realize w (Fin.snoc ys y) := by
      apply ih
      intro i
      cases i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hxy
      | cast i => simpa only [Fin.snoc_castSucc] using hs i
    constructor
    · intro h y
      exact (step ⟨y.val, ht.mem_trans y.property d.property⟩ y rfl).mp (h _ y.property)
    · intro h x hx
      exact (step x ⟨x.val, hx⟩ rfl).mpr (h _)

/-- The first argument of φ is newly quantified. Its other arguments are the
parameters following d and y. -/
private def defVars : Fin (n + 1) → Fin (n + 2) ⊕ Fin 1 :=
  Fin.cons (.inr 0) fun i => .inl i.succ.succ

/-- All parameters belong to d, and y consists exactly of the elements of d
satisfying the relativized formula with those parameters. -/
def isDefBy (φ : language.Formula (Fin (n + 1))) : language.Formula (Fin (n + 2)) :=
  let m {ι : Type} (i j : ι) : language.Formula ι :=
    Relations.formula₂ (L := language) Rel.mem (.var i) (.var j)
  Formula.iInf (fun i : Fin n => m i.succ.succ 0) ⊓
    ((m (.inr 0) (.inl (0 : Fin (n + 1)).succ)).iff
      (m (.inr 0) (.inl 0) ⊓ within defVars (.inl 0) φ)).iAlls (Fin 1)

theorem realize_isDefBy (A X : ZFSet.{u}) (ht : X.IsTransitive)
    (φ : language.Formula (Fin (n + 1))) (d y : X) (p : Fin n → ↥X) :
    @Formula.Realize language ↥X (structureOn A X) _ (isDefBy φ) (Fin.cons d (Fin.cons y p)) ↔
      y.val ⊆ d.val ∧ ∃ q : Fin n → ↥d.val, (∀ i, (q i).val = (p i).val) ∧
        ∀ x : d.val, x.val ∈ y.val ↔
          @Formula.Realize language ↥d.val (structureOn A d.val) _ φ (Fin.cons x q) := by
  let := structureOn A X
  let := structureOn A d.val
  let v (z : Fin 1 → ↥X) : Fin (n + 2) ⊕ Fin 1 → ↥X :=
    Sum.elim (Fin.cons d (Fin.cons y p)) z
  have eval (z : Fin 1 → ↥X) (x : d.val) (hx : (z 0).val = x.val)
      (q : Fin n → ↥d.val) (hq : ∀ i, (q i).val = (p i).val) :
      Formula.Realize (within defVars (.inl 0) φ) (v z) ↔ φ.Realize (Fin.cons x q) := by
    refine realize_within A X ht d defVars (.inl 0) (v z) (Fin.cons x q)
      rfl ?_ φ default default (fun i => Fin.elim0 i)
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => simpa only [v, defVars, Fin.cons_succ, Sum.elim_inl] using (hq i).symm
  simp only [isDefBy, Formula.realize_inf, Formula.realize_iInf, Formula.realize_rel₂,
    Formula.realize_iAlls, Formula.realize_iff, Term.realize_var, Fin.cons_succ,
    Fin.cons_zero, Sum.elim_inl, Sum.elim_inr]
  change ((∀ i, (p i).val ∈ d.val) ∧ ∀ z : Fin 1 → ↥X, (z 0).val ∈ y.val ↔
    (z 0).val ∈ d.val ∧ Formula.Realize (within defVars (.inl 0) φ) (v z)) ↔ _
  constructor
  · rintro ⟨hp, h⟩
    let q : Fin n → ↥d.val := fun i => ⟨(p i).val, hp i⟩
    refine ⟨?_, q, fun _ => rfl, ?_⟩
    · intro t ht'
      exact ((h (fun _ => ⟨t, ht.mem_trans ht' y.property⟩)).mp ht').1
    · intro x
      let z : Fin 1 → ↥X := fun _ => ⟨x.val, ht.mem_trans x.property d.property⟩
      exact (h z).trans ((and_iff_right x.property).trans (eval z x rfl q fun _ => rfl))
  · rintro ⟨hy, q, hq, h⟩
    refine ⟨fun i => hq i ▸ (q i).property, fun z => ⟨?_, ?_⟩⟩
    · intro hz
      let x : d.val := ⟨(z 0).val, hy hz⟩
      exact ⟨hy hz, (eval z x rfl q hq).mpr ((h x).mp hz)⟩
    · rintro ⟨hz, hr⟩
      let x : d.val := ⟨(z 0).val, hz⟩
      exact (h x).mpr ((eval z x rfl q hq).mp hr)

end
end IU.CardinalFoundation.Relative

namespace IU.CardinalFoundation.Relative

open FirstOrder FirstOrder.Language

variable {k m n : ℕ} {M : Type*} [language.Structure M]

/-- Send selected free variables to the bound block, then quantify the block. -/
private def bindBlock (g : Fin k → Fin m ⊕ Fin n) (φ : language.Formula (Fin k)) :
    language.Formula (Fin m) :=
  (BoundedFormula.relabel g φ).exs

private theorem realize_bindBlock (g : Fin k → Fin m ⊕ Fin n) (φ : language.Formula (Fin k))
    (x : Fin m → M) :
    (bindBlock g φ).Realize x ↔ ∃ y : Fin n → M, φ.Realize (Sum.elim x y ∘ g) := by
  rw [bindBlock, BoundedFormula.realize_exs]
  refine exists_congr fun y => ?_
  rw [BoundedFormula.realize_relabel, Formula.Realize, iff_eq_eq, Fin.castAdd_zero]
  exact congr rfl (funext finZeroElim)

/-- Retain the first m positions and quantify the remaining n. -/
def existsRest (φ : language.Formula (Fin (m + n))) : language.Formula (Fin m) :=
  bindBlock (finSumFinEquiv (m := m) (n := n)).symm φ

theorem realize_existsRest (φ : language.Formula (Fin (m + n))) (x : Fin m → M) :
    (existsRest (m := m) (n := n) φ).Realize x ↔ ∃ y : Fin n → M, φ.Realize (Fin.append x y) := by
  rw [existsRest, realize_bindBlock]
  refine exists_congr fun y => ?_
  have e : Sum.elim x y ∘ finSumFinEquiv.symm = Fin.append x y :=
    (finSumFinEquiv.comp_symm_eq _ _).mpr Fin.append_comp_sumElim.symm
  rw [e]

/-- Quantify the second position and leave the parameter tuple free. -/
def existsSecond (φ : language.Formula (Fin (n + 2))) : language.Formula (Fin (n + 1)) :=
  bindBlock (n := 1) (Fin.cons (.inl 0) (Fin.cons (.inr 0) (fun j : Fin n => .inl j.succ))) φ

theorem realize_existsSecond (φ : language.Formula (Fin (n + 2))) (d : M) (p : Fin n → M) :
    (existsSecond φ).Realize (Fin.cons d p) ↔
      ∃ y : M, φ.Realize (Fin.cons d (Fin.cons y p)) := by
  rw [existsSecond, realize_bindBlock]
  simp only [Fin.comp_cons, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero]
  have e (v : Fin 1 → M) :
      Sum.elim (Fin.cons d p) v ∘ (fun j : Fin n => .inl j.succ) = p := by
    funext j
    simp only [Function.comp_apply, Sum.elim_inl, Fin.cons_succ]
  simp only [e]
  exact ⟨fun ⟨v, hv⟩ => ⟨v 0, hv⟩, fun ⟨y, hy⟩ => ⟨fun _ => y, hy⟩⟩

/-- Quantify the parameter tuple after the first two positions. -/
def existsParams (φ : language.Formula (Fin (n + 2))) : language.Formula (Fin 2) :=
  bindBlock (n := n) (Fin.cons (.inl 0) (Fin.cons (.inl 1) Sum.inr)) φ

theorem realize_existsParams (φ : language.Formula (Fin (n + 2))) (d y : M) :
    (existsParams φ).Realize ![d, y] ↔
      ∃ p : Fin n → M, φ.Realize (Fin.cons d (Fin.cons y p)) := by
  rw [existsParams, realize_bindBlock]
  simp only [Fin.comp_cons, Sum.elim_inl, Sum.elim_comp_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one]

end IU.CardinalFoundation.Relative

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language
open IndiscernibleTerms Relative
universe u
noncomputable section

variable {n : ℕ}

namespace Relative

/-- Quantifying the parameters of a fixed definition gives a test on the domain
and subset. The choice of formula remains external. -/
theorem definable_iff_existsParams (A X : ZFSet.{u}) (ht : X.IsTransitive) (d y : X) :
    DefinableOver A d.val y.val ↔
      ∃ (n : ℕ) (φ : language.Formula (Fin (n + 1))),
        @Formula.Realize language ↥X (structureOn A X) _
          (existsParams (isDefBy φ)) ![d, y] := by
  let := structureOn A X
  constructor
  · rintro ⟨hy, n, φ, q, hq⟩
    let p (i : Fin n) : X := ⟨(q i).val, ht.mem_trans (q i).property d.property⟩
    exact ⟨n, φ, (realize_existsParams _ _ _).mpr
      ⟨p, (realize_isDefBy A X ht φ d y p).mpr ⟨hy, q, fun _ => rfl, hq⟩⟩⟩
  · rintro ⟨n, φ, h⟩
    obtain ⟨p, hp⟩ := (realize_existsParams _ _ _).mp h
    obtain ⟨hy, q, -, hq⟩ := (realize_isDefBy A X ht φ d y p).mp hp
    exact ⟨hy, n, φ, q, hq⟩

/-- The externally defined subset exists by separation on its actual domain. -/
theorem subset_by_formula (A D : ZFSet.{u}) (φ : language.Formula (Fin (n + 1)))
    (q : Fin n → ↥D) :
    ∃ y : ZFSet.{u}, y ⊆ D ∧ ∀ x : D, x.val ∈ y ↔
      @Formula.Realize language ↥D (structureOn A D) _ φ (Fin.cons x q) := by
  let := structureOn A D
  refine ⟨ZFSet.sep (fun x => ∃ hx : x ∈ D, φ.Realize (Fin.cons ⟨x, hx⟩ q)) D,
    ZFSet.sep_subset, ?_⟩
  intro x
  rw [ZFSet.mem_sep]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨x.property, x.property, h⟩⟩

end Relative

namespace IndiscernibleTerms.Bank

variable {L : Language.{u, u}} {X A : ZFSet.{u}} [L.Structure ↥X] {P : Type u}
  {B : Bank L X P} {s : L.Functions 2} {a : Ordinal.{u}}
  (U : B.Unary A) (hs : Separates X s) (hwit : HasWitnesses L X A)
  (ht : X.IsTransitive) (ha : U.predImage a = A)

include hs hwit ht ha

/-- Definability transfers one formula at a time, quantifying its finite
parameter tuple inside each of the two ambient structures. -/
theorem transfer_definable (t r : Terms L P a) {S : Finset a.ToType}
    (htS : t.varFinsetLeft ⊆ S) (hrS : r.varFinsetLeft ⊆ S)
    (f : a.ToType → Index.{u}) (hf : StrictMonoOn f ↑S) :
    DefinableOver A (B.atHull t).val (B.atHull r).val ↔
      DefinableOver A (B.eval f t).val (B.eval f r).val := by
  rw [definable_iff_existsParams A _ (B.hull_transitive a), definable_iff_existsParams A _ ht]
  refine exists_congr fun n => exists_congr fun φ => ?_
  have sub : ∀ i, (![t, r] i).varFinsetLeft ⊆ S := by
    intro i
    cases i using Fin.cases with
    | zero => exact htS
    | succ j => rw [Fin.eq_zero j]; exact hrS
  have tr := transfer_formula U hs hwit (existsParams (isDefBy φ)) ![t, r] sub f hf
  have comp {M : Type (u + 1)} (g : Terms L P a → M) : g ∘ ![t, r] = ![g t, g r] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rw [Fin.eq_zero j]; rfl
  rw [ha, comp, comp] at tr
  exact tr

/-- Realize the domain and all parameters at one placement. Separation gives
the original subset, and the existential formula transfers its existence.
Extensionality identifies the witness with the requested subset of the hull. -/
theorem full_definable (t : Terms L P a)
    (h : ∀ (f : a.ToType → Index.{u}), StrictMonoOn f ↑t.varFinsetLeft →
      ∀ y, DefinableOver A (B.eval f t).val y → y ∈ X) :
    ∀ y, DefinableOver A (B.atHull t).val y → y ∈ B.hull a := by
  rintro y ⟨hy, n, φ, p, hp⟩
  let := structureOn A X
  let := structureOn A (B.hull a)
  let pH (i : Fin n) : B.hull a :=
    ⟨(p i).val, (B.hull_transitive a).mem_trans (p i).property (B.atHull t).property⟩
  choose r hr using fun i => B.atHull_surjective a (pH i)
  have hv (i : Fin n) : (B.atHull (r i)).val = (p i).val := congrArg Subtype.val (hr i)
  let S := t.varFinsetLeft ∪ Finset.univ.biUnion fun i => (r i).varFinsetLeft
  have htS : t.varFinsetLeft ⊆ S := Finset.subset_union_left
  have hrS (i) : (r i).varFinsetLeft ⊆ S :=
    (Finset.subset_biUnion_of_mem (fun j => (r j).varFinsetLeft)
      (Finset.mem_univ i)).trans Finset.subset_union_right
  let f : a.ToType → Index.{u} := place _ S.countable_toSet
  have hf : StrictMonoOn f ↑S := place_strict _ _
  have mem (i) : (B.eval f (r i)).val ∈ (B.eval f t).val := by
    apply (B.eval_pair hs hf (hrS i) htS).2.mp
    rw [hv]
    exact (p i).property
  let q (i) : (B.eval f t).val := ⟨(B.eval f (r i)).val, mem i⟩
  obtain ⟨z, hz, hφ⟩ := subset_by_formula A (B.eval f t).val φ q
  have hzX : z ∈ X := h f (fun _ hi _ hj hij => hf (htS hi) (htS hj) hij) z
    ⟨hz, n, φ, q, hφ⟩
  have existsX : (existsSecond (isDefBy φ)).Realize (Fin.cons (B.eval f t) (B.eval f ∘ r)) :=
    (realize_existsSecond _ _ _).mpr ⟨⟨z, hzX⟩,
      (realize_isDefBy A X ht φ _ _ _).mpr ⟨hz, q, fun _ => rfl, hφ⟩⟩
  have sub : ∀ i, ((Fin.cons t r : Fin (n + 1) → Terms L P a) i).varFinsetLeft ⊆ S := by
    intro i
    cases i using Fin.cases with
    | zero => exact htS
    | succ j => rw [Fin.cons_succ]; exact hrS j
  have tr := transfer_formula U hs hwit (existsSecond (isDefBy φ)) (Fin.cons t r) sub f hf
  rw [ha, Fin.comp_cons, Fin.comp_cons] at tr
  obtain ⟨w, hw⟩ := (realize_existsSecond _ _ _).mp (tr.mpr existsX)
  obtain ⟨hwsub, v, hval, hdef⟩ :=
    (realize_isDefBy A _ (B.hull_transitive a) φ (B.atHull t) w (B.atHull ∘ r)).mp hw
  have ep : v = p := funext fun i => Subtype.ext ((hval i).trans (hv i))
  subst v
  have eq : w.val = y := by
    apply ZFSet.ext
    intro x
    exact ⟨fun hx => (hp ⟨x, hwsub hx⟩).mpr ((hdef _).mp hx),
      fun hx => (hdef ⟨x, hy hx⟩).mpr ((hp _).mp hx)⟩
  exact eq ▸ w.property

end IndiscernibleTerms.Bank
end
end IU.CardinalFoundation

namespace IU.CardinalFoundation.Relative.LevelObservation

open FirstOrder FirstOrder.Language
universe u

/-- An elementary map fixing the internal stages fixes every element.
At a successor, transport the defining formula with the same fixed parameters. -/
theorem fix_elements {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} (h : LevelObservation level)
    {A X Y : ZFSet.{u}} {α : Ordinal.{u}} (htX : X.IsTransitive) (htY : Y.IsTransitive)
    (hx : X = level A α) (e : ↥X → ↥Y)
    (he : ∀ ⦃n : ℕ⦄ (φ : language.Formula (Fin n)) (v : Fin n → ↥X),
      @Formula.Realize language ↥Y (structureOn A Y) _ φ (e ∘ v) ↔
      @Formula.Realize language ↥X (structureOn A X) _ φ v)
    (hfix : ∀ b (hb : level A b ∈ X), (e ⟨level A b, hb⟩).val = level A b) :
    ∀ x : X, (e x).val = x.val := by
  have stage (b : Ordinal.{u}) : b ≤ α → ∀ x : X, x.val ∈ level A b → (e x).val = x.val := by
    induction b using Ordinal.limitRecOn with
    | zero =>
      intro _ x hm
      rw [h.zero] at hm
      exact (ZFSet.notMem_empty _ hm).elim
    | add_one b ih =>
      intro hb x hm
      rw [← Order.succ_eq_add_one, Order.succ_le_iff] at hb
      have hd : level A b ∈ X := hx.symm ▸ h.mem_of_lt A hb
      let d : X := ⟨level A b, hd⟩
      let d' : Y := ⟨level A b, (hfix b hd) ▸ (e d).property⟩
      have ed : e d = d' := Subtype.ext (hfix b hd)
      obtain ⟨hs, n, φ, p, hp⟩ := (h.succ A b x.val).mp hm
      let v : Fin n → ↥X := fun i => ⟨(p i).val, htX.mem_trans (p i).property hd⟩
      have hφ := (realize_isDefBy A X htX φ d x v).mpr ⟨hs, p, fun _ => rfl, hp⟩
      have hφ' := (he _ _).mpr hφ
      rw [Fin.comp_cons, Fin.comp_cons, ed] at hφ'
      obtain ⟨hs', q, hq, hq'⟩ := (realize_isDefBy A Y htY φ d' (e x) (e ∘ v)).mp hφ'
      have eq : q = p :=
        funext fun i => Subtype.ext ((hq i).trans (ih hb.le (v i) (p i).property))
      subst q
      apply ZFSet.ext
      intro z
      by_cases hz : z ∈ level A b
      · exact (hq' ⟨z, hz⟩).trans (hp ⟨z, hz⟩).symm
      · exact iff_of_false (fun hz' => hz (hs' hz')) (fun hz' => hz (hs hz'))
    | limit b hb ih =>
      intro hba x hm
      obtain ⟨c, hc, hx'⟩ := (h.limit_iff A hb x.val).mp hm
      exact ih c hc (hc.le.trans hba) x hx'
  exact fun x => stage α le_rfl x (hx ▸ x.property)

end IU.CardinalFoundation.Relative.LevelObservation

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Relative

universe u
noncomputable section

namespace IndiscernibleTerms.Bank

variable {L : Language.{u, u}} {X A : ZFSet.{u}} [L.Structure ↥X] {P : Type u}
  {B : Bank L X P} {a b : Ordinal.{u}} {s : L.Functions 2}
  {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}

/-- Closure of the early levels under the actual interpreted functions. -/
structure ClosedCuts (B : Bank L X P) (level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u})
    (A : ZFSet.{u}) : Prop where
  param : ∀ c p, (B.param p).val ∈ level A (B.point c).val.rank
  app : ∀ c {n : ℕ} (k : L.Functions n) (x : Fin n → ↥X),
    (∀ j, (x j).val ∈ level A (B.point c).val.rank) →
    (funMap k x).val ∈ level A (B.point c).val.rank

variable (ho : ∀ i, (B.point i).val.IsOrdinal)
  (hi : ∀ i j, i < j → (B.point i).val ∈ (B.point j).val)
  (H : LevelObservation level) (hc : B.ClosedCuts level A)

include ho hi H hc in
theorem eval_before (t : Terms L P a) (f : a.ToType → Index.{u}) (c : Index.{u})
    (ht : ∀ j ∈ t.varFinsetLeft, f j < c) :
    (B.eval f t).val ∈ level A (B.point c).val.rank := by
  induction t with
  | var j =>
    cases j with
    | inr p => exact hc.param c p
    | inl j =>
      apply H.toZFSet_subset
      rw [(ho c).toZFSet_rank_eq]
      exact hi _ _ (ht _ (by simp))
  | func k x ih =>
    apply hc.app c k (B.eval f ∘ x)
    exact fun i => ih i fun j hj =>
      ht j (by rw [Term.varFinsetLeft]
               exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩)

include ho hi H hc in
/-- A term in the earlier generators, if ordinal in the collapse, is below
the next generator. No global placement of the generators is used. -/
theorem early_bound (U : B.Unary A) (hs : Separates X s) (hwit : HasWitnesses L X A)
    (ht : X.IsTransitive) (t : Terms L P a) (i : a.ToType)
    (he : ∀ j ∈ t.varFinsetLeft, j < i) (ho' : (B.atHull t).val.IsOrdinal) :
    B.Mem a (Quotient.mk _ t) (B.generator i) := by
  let r : Terms L P a := .var (.inl i)
  let f : a.ToType → Index.{u} := pairPlacement t r
  have hf : StrictMonoOn f ↑(t.varFinsetLeft ∪ r.varFinsetLeft) := place_strict _ _
  have sub : (t.varFinsetLeft : Set a.ToType) ⊆ ↑(t.varFinsetLeft ∪ r.varFinsetLeft) :=
    fun _ h => Finset.mem_union_left _ h
  have ot := (ordinal_eval U hs hwit ht t f (fun _ hj _ hk hjk => hf (sub hj) (sub hk) hjk)).mp ho'
  have hm := eval_before ho hi H hc t f (f i) fun j hj =>
    hf (sub hj) (by simp [r]) (he j hj)
  have lt := ZFSet.rank_lt_of_mem hm
  rw [H.rank_eq] at lt
  change (B.eval f t).val ∈ (B.point (f i)).val
  rw [← ot.toZFSet_rank_eq, ← (ho (f i)).toZFSet_rank_eq]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr lt

end IndiscernibleTerms.Bank
end
end IU.CardinalFoundation

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Relative

universe u
noncomputable section

namespace IndiscernibleTerms.Bank

variable {L : Language.{u, u}} {X A : ZFSet.{u}} [L.Structure ↥X] {P : Type u}
  {B : Bank L X P} {a b : Ordinal.{u}} {s : L.Functions 2}

abbrev Early (B : Bank L X P) (c : Index.{u}) :=
  {x : ↥X // x.val ∈ (B.point c).val}

/-- The equality instances of tail indiscernibility. The extra parameters
are actual predecessors of the original cut ordinal. -/
def TailEquality (B : Bank L X P) : Prop :=
  ∀ (c : Index.{u}) {n : ℕ} (f g : Fin n → Index.{u}),
    StrictMono f → StrictMono g → (∀ j, c ≤ f j) → (∀ j, c ≤ g j) →
    ∀ (t : L.Term (Fin n ⊕ (P ⊕ B.Early c))) (x : B.Early c),
      let p : P ⊕ B.Early c → ↥X := Sum.elim B.param Subtype.val
      (t.realize (Sum.elim (B.point ∘ f) p) = x.val ↔
        t.realize (Sum.elim (B.point ∘ g) p) = x.val)

variable (hi : ∀ i j, i < j → (B.point i).val ∈ (B.point j).val)
  (tail : B.TailEquality)

include hi tail

/-- Freeze all the early variables as parameters. Only the sorted tail of
the actual finite support is moved. -/
theorem remarkable (t : Terms L P a) (k : a.ToType) (c : Index.{u})
    (f g : a.ToType → Index.{u})
    (hf : StrictMonoOn f ↑t.varFinsetLeft) (hg : StrictMonoOn g ↑t.varFinsetLeft)
    (early : ∀ j ∈ t.varFinsetLeft, j < k → f j = g j ∧ f j < c)
    (late : ∀ j ∈ t.varFinsetLeft, k ≤ j → c ≤ f j ∧ c ≤ g j)
    (hv : (B.eval f t).val ∈ (B.point c).val) : B.eval f t = B.eval g t := by
  let S := t.varFinsetLeft.filter (k ≤ ·)
  let e := S.orderIsoOfFin rfl
  let δ : Fin S.card → a.ToType := fun i => (e i).val
  have hd (i) : δ i ∈ t.varFinsetLeft ∧ k ≤ δ i := Finset.mem_filter.mp (e i).property
  have mono (r : a.ToType → Index.{u}) (hr : StrictMonoOn r ↑t.varFinsetLeft) :
      StrictMono (r ∘ δ) :=
    fun i j h => hr (hd i).1 (hd j).1 (e.strictMono h)
  let p : P ⊕ B.Early c → ↥X := Sum.elim B.param Subtype.val
  let tag : t.varFinsetLeft → Fin S.card ⊕ (P ⊕ B.Early c) := fun i =>
    if h : i.val < k then .inr (.inr ⟨B.point (f i), hi _ _ (early i i.property h).2⟩)
    else .inl (e.symm ⟨i, Finset.mem_filter.mpr ⟨i.property, le_of_not_gt h⟩⟩)
  let u := (t.restrictVarLeft id).relabel (Sum.elim tag (Sum.inr ∘ Sum.inl))
  have eq (r : a.ToType → Index.{u})
      (h : ∀ j ∈ t.varFinsetLeft, j < k → f j = r j) :
      u.realize (Sum.elim (B.point ∘ (r ∘ δ)) p) = B.eval r t := by
    unfold u eval
    rw [Term.realize_relabel]
    apply Term.realize_restrictVarLeft (B.point ∘ r)
    intro i
    by_cases h' : i.val < k
    · simp [tag, h', p, h i i.property h']
    · simp [tag, h', δ]
  have he := tail c (f ∘ δ) (g ∘ δ) (mono _ hf) (mono _ hg)
    (fun i => (late _ (hd i).1 (hd i).2).1) (fun i => (late _ (hd i).1 (hd i).2).2)
    u ⟨B.eval f t, hv⟩
  exact ((eq g (fun j hj hk => (early j hj hk).1)).symm.trans
    (he.mp (eq f (fun _ _ _ => rfl)))).symm

omit hi tail in
private theorem support_map (d : b.ToType → b.ToType) (t : Terms L P b) :
    (t.relabel (Sum.map d id)).varFinsetLeft = t.varFinsetLeft.image d := by
  induction t with
  | var i => cases i <;> simp
  | func _ _ ih => simp [ih, Finset.biUnion_image]

/-- Every predecessor of an earlier generator is already in the image
of the limit-length model. -/
theorem below_in_image (ha : Order.IsSuccLimit a) (h : a ≤ b) (i : a.ToType)
    (q : B.Model b) (hq : B.Mem b q (B.generator (inc h i))) :
    ∃ p, B.modelMap (inc h) p = q := by
  revert hq
  refine Quotient.inductionOn q ?_
  intro t ht
  let k := inc h i
  let w : Terms L P b := .var (.inl k)
  obtain ⟨r, hr, he, hl⟩ := finite_compression ha h i t.varFinsetLeft
  let d : b.ToType → b.ToType := inc h ∘ r
  let u := t.relabel (Sum.map d id)
  obtain ⟨f, hf, H⟩ := B.simultaneous ![t, w, u]
  let S := ⋃ j : Fin 3, ((![t, w, u] j).varFinsetLeft : Set b.ToType)
  have st {j} (hj : j ∈ t.varFinsetLeft) : j ∈ S := Set.mem_iUnion.mpr ⟨0, hj⟩
  have sk : k ∈ S := Set.mem_iUnion.mpr ⟨1, show k ∈ w.varFinsetLeft by simp [w]⟩
  have sd {j} (hj : j ∈ t.varFinsetLeft) : d j ∈ S := by
    refine Set.mem_iUnion.mpr ⟨2, show d j ∈ u.varFinsetLeft from ?_⟩
    unfold u
    rw [support_map]
    exact Finset.mem_image_of_mem d hj
  have low : (B.eval f t).val ∈ (B.point (f k)).val := (H 0 1).2.mp ht
  have eq := remarkable hi tail t k (f k) f (f ∘ d)
    (fun _ hj _ hl hjl => hf (st hj) (st hl) hjl)
    (fun _ hj _ hu hju => hf (sd hj) (sd hu) ((inc h).strictMono (hr hj hu hju)))
    (fun j hj hjk => ⟨congrArg f (he _ hj hjk).symm, hf (st hj) sk hjk⟩)
    (fun j hj hkj => ⟨hf.monotoneOn sk (st hj) hkj,
      hf.monotoneOn sk (sd hj) ((inc h).monotone (hl _ hj hkj))⟩) low
  have eq' : B.eval f t = B.eval f u := by
    unfold u eval
    rw [Term.realize_relabel, Sum.elim_comp_map]
    exact eq
  refine ⟨Quotient.mk _ (t.relabel (Sum.map r id)), ?_⟩
  rw [B.modelMap_mk, Term.relabel_relabel, Sum.map_comp_map]
  exact ((B.eq_iff t u).mpr ((H 0 2).1.mpr eq')).symm

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}
  (ho : ∀ i, (B.point i).val.IsOrdinal)
  (H : LevelObservation level) (hc : B.ClosedCuts level A)
  (U : B.Unary A) (hs : Separates X s) (hwit : HasWitnesses L X A)
  (ht : X.IsTransitive)

include ho H hc U hs hwit ht

omit tail in
theorem ordinal_below_generator (ha : Order.IsSuccLimit a)
    (q : B.Model a) (hq : (B.collapse q).IsOrdinal) :
    ∃ i : a.ToType, B.Mem a q (B.generator i) := by
  revert hq
  refine Quotient.inductionOn q ?_
  intro t hq
  obtain ⟨i, he⟩ := finite_upper_bound ha t.varFinsetLeft
  exact ⟨i, early_bound ho hi H hc U hs hwit ht t i he hq⟩

theorem ordinal_initial (ha : Order.IsSuccLimit a) (h : a ≤ b)
    (q : B.Model a) (hq : (B.collapse q).IsOrdinal)
    (z : B.Model b) (hz : B.Mem b z (B.modelMap (inc h) q)) :
    ∃ p, B.modelMap (inc h) p = z := by
  obtain ⟨i, hiq⟩ := ordinal_below_generator hi ho H hc U hs hwit ht ha q hq
  apply below_in_image hi tail ha h i z
  rw [← B.collapse_mem_iff hs]
  exact (B.collapse_generator_isOrdinal ho _).mem_trans ((B.collapse_mem_iff hs _ _).mpr hz)
    ((B.collapse_mem_iff hs _ _).mpr ((B.modelMap_mem_iff (inc h) _ _).mpr hiq))

/-- Along inclusion from a limit length, every ordinal is literally fixed. -/
theorem ordinal_fixed (ha : Order.IsSuccLimit a) (h : a ≤ b)
    (q : B.Model a) (hq : (B.collapse q).IsOrdinal) :
    B.collapse (B.modelMap (inc h) q) = B.collapse q := by
  induction q using (IUActualIndiscernibleTermWellFounded B a).induction with
  | h q ih =>
    apply ZFSet.ext
    intro z
    rw [B.mem_collapse, B.mem_collapse]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, rfl⟩ := ordinal_initial hi tail ho H hc U hs hwit ht ha h q hq x hx
      have hp := (B.modelMap_mem_iff (inc h) _ _).mp hx
      exact ⟨p, hp, (ih p hp (hq.mem ((B.collapse_mem_iff hs _ _).mpr hp))).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, (B.modelMap_mem_iff (inc h) _ _).mpr hp,
        ih p hp (hq.mem ((B.collapse_mem_iff hs _ _).mpr hp))⟩

end IndiscernibleTerms.Bank
end
end IU.CardinalFoundation

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Relative

universe u
noncomputable section

namespace IndiscernibleTerms.Bank

variable {L : Language.{u, u}} {X A : ZFSet.{u}} [L.Structure ↥X] {P : Type u}
  {B : Bank L X P} {a b : Ordinal.{u}} {s : L.Functions 2}
  {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}
  {κ : Ordinal.{u}}

/-- Two original unary operations. On ordinal arguments the first returns
the actual relative level. The second selects the least stage of appearance.
These requirements are entirely on X, before taking any term quotient. -/
structure StageSymbols (L : Language.{u,u}) (X A : ZFSet.{u}) [L.Structure ↥X]
    (level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}) where
  lev : L.Functions 1
  first : L.Functions 1
  lev_eq : ∀ (x : X), x.val.IsOrdinal → (funMap lev (fun _ => x)).val = level A x.val.rank
  first_eq : ∀ (y : X), ∃ δ : Ordinal.{u}, (funMap first (fun _ => y)).val = δ.toZFSet ∧
    IsLeast {o | y.val ∈ level A o} δ

def applyOne (k : L.Functions 1) (t : Terms L P a) : Terms L P a :=
  .func k fun _ => t

private theorem one_sub (k : L.Functions 1) {S : Finset a.ToType} {t : Terms L P a}
    (ht : t.varFinsetLeft ⊆ S) : (applyOne k t).varFinsetLeft ⊆ S := by
  intro i hi
  rw [applyOne, Term.varFinsetLeft, Finset.mem_biUnion] at hi
  obtain ⟨_, _, hi⟩ := hi
  exact ht hi

private theorem eval_one (B : Bank L X P) (k : L.Functions 1) (t : Terms L P a)
    (f : a.ToType → Index.{u}) :
    B.eval f (applyOne k t) = funMap k (fun _ => B.eval f t) := rfl

def onHull (B : Bank L X P) (k : L.Functions 1) (x : B.hull a) : B.hull a :=
  B.atHull (applyOne k ((B.atHull_surjective a x).choose))

theorem onHull_apply (hs : Separates X s) (k : L.Functions 1) (t : Terms L P a) :
    B.onHull k (B.atHull t) = B.atHull (applyOne k t) := by
  let r := (B.atHull_surjective a (B.atHull t)).choose
  have h : B.atHull r = B.atHull t := (B.atHull_surjective a (B.atHull t)).choose_spec
  let S := r.varFinsetLeft ∪ t.varFinsetLeft
  have hf := place_strict.{u,u} _ S.countable_toSet
  have hr : r.varFinsetLeft ⊆ S := Finset.subset_union_left
  have ht : t.varFinsetLeft ⊆ S := Finset.subset_union_right
  apply (B.eval_pair hs hf (one_sub k hr) (one_sub k ht)).1.mpr
  rw [eval_one, eval_one, (B.eval_pair hs hf hr ht).1.mp h]

theorem hullMap_one (hs : Separates X s) (k : L.Functions 1) (e : a.ToType ↪o b.ToType)
    (x : B.hull a) :
    B.hullMap hs e (B.onHull k x) = B.onHull k (B.hullMap hs e x) := by
  obtain ⟨t, rfl⟩ := B.atHull_surjective a x
  have hm (r : Terms L P a) : B.hullMap hs e (B.atHull r) =
      B.atHull (r.relabel (Sum.map e id)) := B.hullMap_collapseIso hs e (Quotient.mk _ r)
  rw [onHull_apply hs, hm, hm, onHull_apply hs]
  rfl

variable (C : StageSymbols L X A level)

open Classical in
def stages (B : Bank L X P) (a : Ordinal.{u}) (o : Ordinal.{u}) : ZFSet.{u} :=
  if h : o.toZFSet ∈ B.hull a then (B.onHull C.lev (a := a) ⟨o.toZFSet, h⟩).val else ∅

theorem stages_apply (hs : Separates X s) {o : Ordinal.{u}} {t : Terms L P a}
    (he : (B.atHull t).val = o.toZFSet) :
    B.stages C a o = (B.atHull (applyOne C.lev t)).val := by
  have h : o.toZFSet ∈ B.hull a := he ▸ (B.atHull t).property
  rw [stages, dite_eq_left h, ← onHull_apply hs C.lev t]
  exact congrArg (fun x => (B.onHull C.lev (a := a) x).val) (Subtype.ext he.symm)

private theorem rep (B : Bank L X P) {z : ZFSet.{u}} (hz : z ∈ B.hull a) :
    ∃ t : Terms L P a, (B.atHull t).val = z := by
  obtain ⟨t, ht⟩ := B.atHull_surjective a ⟨z, hz⟩
  exact ⟨t, congrArg Subtype.val ht⟩

variable (H : LevelObservation level) (U : B.Unary A) (hs : Separates X s)
  (hwit : HasWitnesses L X A) (ht : X.IsTransitive)

private theorem lev_eval (f : a.ToType → Index.{u}) {t : Terms L P a}
    (ho : (B.eval f t).val.IsOrdinal) :
    (B.eval f (applyOne C.lev t)).val = level A (B.eval f t).val.rank :=
  C.lev_eq _ ho

include U hs hwit ht in
private theorem eval_ord {S : Finset a.ToType} {f : a.ToType → Index.{u}}
    (hf : StrictMonoOn f ↑S) {t : Terms L P a} (hs' : t.varFinsetLeft ⊆ S)
    {o : Ordinal.{u}} (he : (B.atHull t).val = o.toZFSet) : (B.eval f t).val.IsOrdinal :=
  (transfer_ordinal U hs hwit ht hf hs').mp (he.symm ▸ ZFSet.isOrdinal_toZFSet o)

include U hs hwit ht H

private theorem stages_cover {y : ZFSet.{u}} (hy : y ∈ B.hull a) :
    ∃ b : Ordinal.{u}, b.toZFSet ∈ B.hull a ∧ y ∈ B.stages C a b ∧
      ∀ c : Ordinal.{u}, c.toZFSet ∈ B.hull a → Order.IsSuccLimit c →
        y ∈ B.stages C a c → b < c := by
  obtain ⟨r, rfl⟩ := B.rep hy
  let t := applyOne C.first r
  have first {S : Finset a.ToType} {f : a.ToType → Index.{u}} (hf : StrictMonoOn f ↑S)
      (hr : r.varFinsetLeft ⊆ S) : (B.atHull t).val.IsOrdinal ∧
        (B.atHull r).val ∈ (B.atHull (applyOne C.lev t)).val := by
    obtain ⟨δ, hd, hmin⟩ := C.first_eq (B.eval f r)
    change (B.eval f t).val = δ.toZFSet at hd
    have ot : (B.eval f t).val.IsOrdinal := hd.symm ▸ ZFSet.isOrdinal_toZFSet δ
    have st := one_sub C.first hr
    refine ⟨(transfer_ordinal U hs hwit ht hf st).mpr ot,
      (B.eval_pair hs hf hr (one_sub C.lev st)).2.mpr ?_⟩
    rw [lev_eval C f ot, hd, Ordinal.rank_toZFSet]
    exact hmin.1
  obtain ⟨ot, hm⟩ := first (place_strict _ r.varFinsetLeft.countable_toSet) (Finset.Subset.refl _)
  let b := (B.atHull t).val.rank
  have eb : (B.atHull t).val = b.toZFSet := ot.toZFSet_rank_eq.symm
  refine ⟨b, eb ▸ (B.atHull t).property, ?_, ?_⟩
  · rwa [stages_apply C hs eb]
  intro c hc hl hyc
  obtain ⟨w, ew⟩ := B.rep hc
  rw [stages_apply C hs ew] at hyc
  let S := r.varFinsetLeft ∪ w.varFinsetLeft
  have hr : r.varFinsetLeft ⊆ S := Finset.subset_union_left
  have sw : w.varFinsetLeft ⊆ S := Finset.subset_union_right
  let f : a.ToType → Index.{u} := place _ S.countable_toSet
  have hf : StrictMonoOn f ↑S := place_strict _ _
  have ow := eval_ord U hs hwit ht hf sw ew
  have lim := (transfer_limit U hs hwit ht hf sw
    (show (B.atHull w).val.IsOrdinal by rw [ew]; exact ZFSet.isOrdinal_toZFSet _)).mp
    (by rwa [ew, Ordinal.rank_toZFSet])
  have hyw := (B.eval_pair hs hf hr (one_sub C.lev sw)).2.mp hyc
  rw [lev_eval C f ow] at hyw
  obtain ⟨δ, hd, hmin⟩ := C.first_eq (B.eval f r)
  change (B.eval f t).val = δ.toZFSet at hd
  obtain ⟨e, he, hye⟩ := (H.limit_iff A lim _).mp hyw
  rw [← Ordinal.toZFSet_mem_toZFSet_iff, ← eb, ← ew,
    (B.eval_pair hs hf (one_sub C.first hr) sw).2, hd, ← ow.toZFSet_rank_eq]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((hmin.2 hye).trans_lt he)

private theorem stages_mono {b c : Ordinal.{u}} (hb : b.toZFSet ∈ B.hull a)
    (hc : c.toZFSet ∈ B.hull a) (hbc : b < c) {y : ZFSet.{u}} (hy : y ∈ B.hull a)
    (hm : y ∈ B.stages C a b) : y ∈ B.stages C a c := by
  obtain ⟨r, rfl⟩ := B.rep hy
  obtain ⟨t, et⟩ := B.rep hb
  obtain ⟨w, ew⟩ := B.rep hc
  rw [stages_apply C hs et] at hm
  rw [stages_apply C hs ew]
  let S := r.varFinsetLeft ∪ (t.varFinsetLeft ∪ w.varFinsetLeft)
  have hr : r.varFinsetLeft ⊆ S := Finset.subset_union_left
  have st : t.varFinsetLeft ⊆ S := fun _ h => Finset.mem_union_right _ (Finset.mem_union_left _ h)
  have sw : w.varFinsetLeft ⊆ S := fun _ h => Finset.mem_union_right _ (Finset.mem_union_right _ h)
  let f : a.ToType → Index.{u} := place _ S.countable_toSet
  have hf : StrictMonoOn f ↑S := place_strict _ _
  have htw := (B.eval_pair hs hf st sw).2.mp (by
    rw [et, ew]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hbc)
  rw [(B.eval_pair hs hf hr (one_sub C.lev st)).2,
    lev_eval C f (eval_ord U hs hwit ht hf st et)] at hm
  rw [(B.eval_pair hs hf hr (one_sub C.lev sw)).2,
    lev_eval C f (eval_ord U hs hwit ht hf sw ew)]
  exact H.monotone A (ZFSet.rank_lt_of_mem htw).le hm

/-- The stages here are built by applying a term to each internal ordinal.
All local tests, including fullness and coverage, follow from the source
operations and ordinary formula transfer. -/
theorem internal_stages (hX : X = level A κ) (hl : Order.IsSuccLimit κ)
    (ha : U.predImage a = A) : InternalStages A (B.hull a) (B.stages C a) := by
  have inside (o : Ordinal.{u}) (ho : o.toZFSet ∈ B.hull a) : B.stages C a o ∈ B.hull a := by
    rw [stages, dite_eq_left ho]
    exact Subtype.property _
  have step (o : Ordinal.{u}) (ho : (o + 1).toZFSet ∈ B.hull a) : o.toZFSet ∈ B.hull a :=
    (B.hull_transitive a).mem_trans
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one o)) ho
  have cut (o : Ordinal.{u}) (ho : (o + 1).toZFSet ∈ B.hull a) (y : ZFSet.{u}) :
      DefinableOver (A ∩ B.hull a) (B.stages C a o) y ↔ DefinableOver A (B.stages C a o) y :=
    definableOver_restrict ((B.hull_transitive a).subset_of_mem (inside o (step o ho)))
  refine ⟨inside, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨t, et⟩ := B.rep h0
    rw [stages_apply C hs et]
    let f : a.ToType → Index.{u} := place _ t.varFinsetLeft.countable_toSet
    have hf : StrictMonoOn f ↑t.varFinsetLeft := place_strict _ _
    have st := Finset.Subset.refl t.varFinsetLeft
    have h0' := (transfer_zero U hs hwit ht hf st).mp (by rw [et, Ordinal.toZFSet_zero])
    rw [transfer_zero U hs hwit ht hf (one_sub C.lev st),
      lev_eval C f (eval_ord U hs hwit ht hf st et), h0', ZFSet.rank_empty, H.zero]
  · intro o ho y hy
    obtain ⟨t, et⟩ := B.rep (step o ho)
    obtain ⟨w, ew⟩ := B.rep ho
    obtain ⟨r, rfl⟩ := B.rep hy
    let S := r.varFinsetLeft ∪ (t.varFinsetLeft ∪ w.varFinsetLeft)
    have hr : r.varFinsetLeft ⊆ S := Finset.subset_union_left
    have st : t.varFinsetLeft ⊆ S := fun _ h => Finset.mem_union_right _ (Finset.mem_union_left _ h)
    have sw : w.varFinsetLeft ⊆ S := fun _ h => Finset.mem_union_right _ (Finset.mem_union_right _ h)
    let f : a.ToType → Index.{u} := place _ S.countable_toSet
    have hf : StrictMonoOn f ↑S := place_strict _ _
    have ot := eval_ord U hs hwit ht hf st et
    have ow := eval_ord U hs hwit ht hf sw ew
    have es := (transfer_succ U hs hwit ht hf st sw).mp (by
      rw [et, ew, Ordinal.toZFSet_add_one])
    have er : (B.eval f w).val.rank = (B.eval f t).val.rank + 1 := by
      have e : (B.eval f w).val = ((B.eval f t).val.rank + 1).toZFSet := by
        rw [Ordinal.toZFSet_add_one, ot.toZFSet_rank_eq, es]
      rw [e, Ordinal.rank_toZFSet]
    rw [cut o ho, stages_apply C hs et, stages_apply C hs ew,
      (B.eval_pair hs hf hr (one_sub C.lev sw)).2,
      transfer_definable U hs hwit ht ha _ _ (one_sub C.lev st) hr f hf,
      lev_eval C f ot, lev_eval C f ow, er, H.succ]
  · intro o ho y hy
    obtain ⟨t, et⟩ := B.rep (step o ho)
    rw [cut o ho, stages_apply C hs et] at hy
    apply full_definable U hs hwit ht ha _ _ y hy
    intro f hf z hz
    have st : t.varFinsetLeft ⊆ (applyOne C.lev t).varFinsetLeft := by
      intro i hi
      rw [applyOne, Term.varFinsetLeft]
      exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hi⟩
    have ot := eval_ord U hs hwit ht hf st et
    rw [lev_eval C f ot] at hz
    have hlt := ZFSet.rank_lt_of_mem (B.eval f t).property
    rw [(congrArg ZFSet.rank hX).trans (H.rank_eq A κ)] at hlt
    rw [hX]
    exact H.monotone A (hl.add_one_lt hlt).le ((H.succ A _ z).mpr hz)
  · intro c hc hc' y hy
    constructor
    · intro hm
      obtain ⟨b, _, hb, h⟩ := stages_cover C H U hs hwit ht hy
      exact ⟨b, h c hc hc' hm, hb⟩
    · rintro ⟨b, hb, h⟩
      exact stages_mono C H U hs hwit ht
        ((B.hull_transitive a).mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb) hc) hc hb hy h
  · intro y hy
    obtain ⟨b, hb, h, _⟩ := stages_cover C H U hs hwit ht hy
    exact ⟨b, hb, h⟩

end IndiscernibleTerms.Bank
end
end IU.CardinalFoundation

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Relative

universe u
noncomputable section

namespace IndiscernibleTerms.Bank

variable {L : Language.{u, u}} {X A : ZFSet.{u}} [L.Structure ↥X] {P : Type u}
  {B : Bank L X P} {a b : Ordinal.{u}} {s : L.Functions 2}
  {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}
  {κ : Ordinal.{u}} {γ : Ordinal.{u}}

theorem predicate_fixed (U : B.Unary A) (hs : Separates X s) (β : P)
    (name : γ.ToType → P) (hβ : (B.param β).val = γ.toZFSet)
    (hn : ∀ i, (B.param (name i)).val = (i : Ordinal).toZFSet)
    (hA : A ⊆ γ.toZFSet) (a : Ordinal.{u}) : U.predImage a = A := by
  obtain ⟨-, -, -, -, -, -, -, -, pred⟩ :=
    IUActualIndiscernibleTransitiveCollapse B hs a β name hβ hn U
  exact pred hA

variable (C : StageSymbols L X A level) (H : LevelObservation level)
  (U : B.Unary A) (hs : Separates X s) (hwit : HasWitnesses L X A)
  (hX : X = level A κ) (hl : Order.IsSuccLimit κ)
  (pred : ∀ a, U.predImage a = A)

include C H U hs hwit hX hl pred

theorem hull_recognition (a : Ordinal.{u}) :
    B.hull a = level A (height (B.hull a)) :=
  H.recognize (B.hull_transitive a)
    (internal_stages C H U hs hwit (hX.symm ▸ H.transitive A κ) hX hl (pred a))

theorem hull_level {o : Ordinal.{u}} (ho : o.toZFSet ∈ B.hull a) :
    (B.onHull C.lev (a := a) ⟨o.toZFSet, ho⟩).val = level A o := by
  have h := H.stage_eq (B.hull_transitive a)
    (internal_stages C H U hs hwit (hX.symm ▸ H.transitive A κ) hX hl (pred a)) ho
  rwa [stages, dite_eq_left ho] at h

variable (hi : ∀ i j, i < j → (B.point i).val ∈ (B.point j).val)
  (tail : B.TailEquality) (ho : ∀ i, (B.point i).val.IsOrdinal)
  (hc : B.ClosedCuts level A)

include hi tail ho hc

/-- The transition maps really are inclusions on limit-length hulls. -/
theorem hullMap_fixed (ha : Order.IsSuccLimit a) (h : a ≤ b)
    (x : B.hull a) : (B.hullMap hs (inc h) x).val = x.val := by
  have ht : X.IsTransitive := hX.symm ▸ H.transitive A κ
  have eq := hull_recognition C H U hs hwit hX hl pred a
  refine H.fix_elements (B.hull_transitive a) (B.hull_transitive b) eq
    (B.hullMap hs (inc h)) ?_ ?_ x
  · intro n φ v
    have he := hullMap_elementary U hs hwit (inc h) φ v
    rwa [pred b, pred a] at he
  intro o h₀
  have h₁ : o.toZFSet ∈ B.hull a := by
    rw [eq] at h₀ ⊢
    exact (H.toZFSet_mem_iff _).mpr ((H.mem_iff_lt _).mp h₀)
  let z : B.hull a := ⟨o.toZFSet, h₁⟩
  have hz : (B.hullMap hs (inc h) z).val = o.toZFSet := by
    change (B.hullMap hs (inc h) z).val = z.val
    have zo : z.val.IsOrdinal := ZFSet.isOrdinal_toZFSet _
    obtain ⟨q, hq⟩ := (B.collapseIso hs a).surjective z
    rw [← hq, B.hullMap_collapseIso]
    rw [← hq] at zo
    exact ordinal_fixed hi tail ho H hc U hs hwit ht ha h q zo
  have h₂ : o.toZFSet ∈ B.hull b := hz ▸ (B.hullMap hs (inc h) z).property
  have eqz : B.hullMap hs (inc h) z = ⟨o.toZFSet, h₂⟩ := Subtype.ext hz
  have eq₀ : (⟨level A o, h₀⟩ : B.hull a) = B.onHull C.lev z :=
    Subtype.ext (hull_level C H U hs hwit hX hl pred h₁).symm
  rw [eq₀, hullMap_one, eqz, hull_level C H U hs hwit hX hl pred h₂]

theorem limit_inclusion (ha : Order.IsSuccLimit a) (h : a ≤ b) : B.hull a ⊆ B.hull b := by
  intro x hx
  let y : B.hull a := ⟨x, hx⟩
  have e := hullMap_fixed C H U hs hwit hX hl pred hi tail ho hc ha h y
  change y.val ∈ B.hull b
  exact e ▸ (B.hullMap hs (inc h) y).property


theorem limit_elementary (ha : Order.IsSuccLimit a) (h : a ≤ b) {n : ℕ}
    (φ : language.Formula (Fin n)) (v : Fin n → ↥(B.hull a)) :
    @Formula.Realize language ↥(B.hull b) (structureOn A (B.hull b)) _ φ
      (Mark.inclusion (limit_inclusion C H U hs hwit hX hl pred hi tail ho hc ha h) ∘ v) ↔
    @Formula.Realize language ↥(B.hull a) (structureOn A (B.hull a)) _ φ v := by
  have he := hullMap_elementary U hs hwit (inc h) φ v
  have eq : ⇑(B.hullMap hs (inc h)) =
      Mark.inclusion (limit_inclusion C H U hs hwit hX hl pred hi tail ho hc ha h) :=
    funext fun z => Subtype.ext (hullMap_fixed C H U hs hwit hX hl pred hi tail ho hc ha h z)
  rwa [pred b, pred a, eq] at he

end IndiscernibleTerms.Bank
end
end IU.CardinalFoundation

namespace IU.CardinalFoundation.Relative

open FirstOrder FirstOrder.Language
universe u

/-- Viewing the bound variables as extra free positions converts the ordinary
finite-tuple elementarity law to one for bounded formulas. -/
theorem elementary_bd {M N : Type*} [language.Structure M] [language.Structure N] (e : M → N)
    (he : ∀ ⦃k : ℕ⦄ (φ : language.Formula (Fin k)) (v : Fin k → M),
      φ.Realize (e ∘ v) ↔ φ.Realize v)
    {m n : ℕ} (φ : language.BoundedFormula (Fin m) n) (v : Fin m → M) (w : Fin n → M) :
    φ.Realize (e ∘ v) (e ∘ w) ↔ φ.Realize v w := by
  have h := he (φ.toFormula.relabel finSumFinEquiv) (Sum.elim v w ∘ finSumFinEquiv.symm)
  simpa only [Formula.realize_relabel, BoundedFormula.realize_toFormula, Function.comp_def,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] using h

private theorem inclusion_term {X Y : ZFSet.{u}} [language.Structure ↥X] [language.Structure ↥Y]
    (h : X ⊆ Y) {m n : ℕ} (v : Fin m → ↥X) (w : Fin n → ↥X)
    (t : language.Term (Fin m ⊕ Fin n)) :
    (t.realize (Sum.elim (Mark.inclusion h ∘ v) (Mark.inclusion h ∘ w))).val =
      (t.realize (Sum.elim v w)).val := by
  cases t with
  | var i => cases i <;> rfl
  | func F _ => exact Empty.elim F

variable {ι : Type*} [LinearOrder ι] {A X : ZFSet.{u}} (D : ι → ZFSet.{u})
  (hsub : ∀ i, D i ⊆ X) (hc : ∀ x ∈ X, ∃ i, x ∈ D i)
  (hmono : ∀ i j, i ≤ j → D i ⊆ D j)
  (he : ∀ i j (h : i ≤ j) ⦃m : ℕ⦄ (φ : language.Formula (Fin m)) (v : Fin m → ↥(D i)),
    @Formula.Realize language _ (structureOn A (D j)) _ φ (Mark.inclusion (hmono i j h) ∘ v) ↔
    @Formula.Realize language _ (structureOn A (D i)) _ φ v)
include hc he

/-- At the universal quantifier, take a single stage containing the original
tuple and the proposed element of the union. -/
theorem chain_elementary_bd (i : ι) {m n : ℕ} (φ : language.BoundedFormula (Fin m) n)
    (v : Fin m → ↥(D i)) (w : Fin n → ↥(D i)) :
    @BoundedFormula.Realize language _ (structureOn A X) _ _ φ
      (Mark.inclusion (hsub i) ∘ v) (Mark.inclusion (hsub i) ∘ w) ↔
    @BoundedFormula.Realize language _ (structureOn A (D i)) _ _ φ v w := by
  let := structureOn A X
  let ds (j : ι) := structureOn A (D j)
  induction φ generalizing i with
  | falsum => exact Iff.rfl
  | equal t r =>
    simp only [BoundedFormula.Realize, Subtype.ext_iff, inclusion_term]
  | rel R ts =>
    cases R with
    | mem =>
      change ((ts 0).realize (Sum.elim (Mark.inclusion (hsub i) ∘ v)
        (Mark.inclusion (hsub i) ∘ w))).val ∈ ((ts 1).realize (Sum.elim
          (Mark.inclusion (hsub i) ∘ v) (Mark.inclusion (hsub i) ∘ w))).val ↔
        ((ts 0).realize (Sum.elim v w)).val ∈ ((ts 1).realize (Sum.elim v w)).val
      rw [inclusion_term, inclusion_term]
    | pred =>
      change ((ts 0).realize (Sum.elim (Mark.inclusion (hsub i) ∘ v)
        (Mark.inclusion (hsub i) ∘ w))).val ∈ A ↔ ((ts 0).realize (Sum.elim v w)).val ∈ A
      rw [inclusion_term]
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ i v w) (ih₂ i v w)
  | @all n φ ih =>
    constructor
    · intro h y
      have hy := ih i v (Fin.snoc w y)
      rw [Fin.comp_snoc] at hy
      exact hy.mp (h _)
    · intro h x
      obtain ⟨k, hk⟩ := hc x.val x.property
      let j := max i k
      let y : D j := ⟨x.val, hmono k j (le_max_right i k) hk⟩
      let f := Mark.inclusion (hmono i j (le_max_left i k))
      have hj := (elementary_bd f (he i j (le_max_left i k)) (.all φ) v w).mpr h
      have hy := ih j (f ∘ v) (Fin.snoc (f ∘ w) y)
      rw [Fin.comp_snoc] at hy
      exact hy.mpr (hj y)

theorem chain_elementary (i : ι) {m : ℕ} (φ : language.Formula (Fin m)) (v : Fin m → ↥(D i)) :
    @Formula.Realize language _ (structureOn A X) _ φ (Mark.inclusion (hsub i) ∘ v) ↔
    @Formula.Realize language _ (structureOn A (D i)) _ φ v := by
  have h := chain_elementary_bd D hsub hc hmono he i φ v default
  rw [Unique.eq_default (Mark.inclusion (hsub i) ∘ (default : Fin 0 → ↥(D i)))] at h
  exact h

end IU.CardinalFoundation.Relative

namespace IU.CardinalFoundation.Relative

open FirstOrder FirstOrder.Language
universe u

variable {n k : ℕ}

private def keepTerm (t : language.Term (Fin n ⊕ Fin k)) :
    language.Term (Fin (n + 1) ⊕ Fin k) :=
  t.relabel (Sum.map Fin.castSucc id)

private theorem realize_keepTerm (A D X : ZFSet.{u}) (v : Fin n → ↥X) (z : X)
    (w : Fin k → ↥X) (t : language.Term (Fin n ⊕ Fin k)) :
    @Term.realize language ↥X (structureOn A X) _ (Sum.elim (Fin.snoc v z) w) (keepTerm t) =
    @Term.realize language ↥X (structureOn D X) _ (Sum.elim v w) t := by
  cases t with
  | var i =>
    cases i with
    | inl i => exact Fin.snoc_castSucc (α := fun _ => ↥X) z v i
    | inr i => rfl
  | func F _ => exact Empty.elim F

/-- The new free variable is last. Bound variables keep their original levels. -/
private def switchBounded (add : Bool) :
    ∀ {k : ℕ}, language.BoundedFormula (Fin n) k → language.BoundedFormula (Fin (n + 1)) k
  | _, .falsum => .falsum
  | _, .equal s t => .equal (keepTerm s) (keepTerm t)
  | _, .rel Rel.mem ts => .rel Rel.mem fun i => keepTerm (ts i)
  | _, .rel Rel.pred ts =>
    let t := keepTerm (ts 0)
    let p := Relations.boundedFormula₁ (L := language) Rel.pred t
    let e := t.bdEqual (.var (.inl (Fin.last n)))
    if add then p ⊔ e else p ⊓ e.not
  | _, .imp φ ψ => .imp (switchBounded add φ) (switchBounded add ψ)
  | _, .all φ => .all (switchBounded add φ)

private theorem realize_switchBounded (add : Bool) (A X : ZFSet.{u})
    (φ : language.BoundedFormula (Fin n) k) (v : Fin n → ↥X) (z : X) (w : Fin k → ↥X) :
    @BoundedFormula.Realize language ↥X (structureOn A X) _ _
      (switchBounded add φ) (Fin.snoc v z) w ↔
    @BoundedFormula.Realize language ↥X
      (structureOn (if add then insert z.val A else A \ {z.val}) X) _ _ φ v w := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t s =>
    simp only [switchBounded, BoundedFormula.Realize,
      realize_keepTerm A (if add then insert z.val A else A \ {z.val})]
  | rel R ts =>
    cases R with
    | mem =>
      simp only [switchBounded, BoundedFormula.Realize,
        realize_keepTerm A (if add then insert z.val A else A \ {z.val})]
      rfl
    | pred =>
      cases add with
      | false =>
        simp only [switchBounded, Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_inf,
          BoundedFormula.realize_rel₁, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
          Term.realize_var, Sum.elim_inl, Fin.snoc_last, realize_keepTerm A (A \ {z.val}),
          Subtype.ext_iff]
        exact (ZFSet.mem_sdiff.trans (and_congr_right' ZFSet.mem_singleton.not)).symm
      | true =>
        simp only [switchBounded, ↓reduceIte, BoundedFormula.realize_sup,
          BoundedFormula.realize_rel₁, BoundedFormula.realize_bdEqual, Term.realize_var,
          Sum.elim_inl, Fin.snoc_last, realize_keepTerm A (insert z.val A), Subtype.ext_iff]
        exact or_comm.trans ZFSet.mem_insert_iff.symm
  | imp _ _ ih jh => exact imp_congr (ih w) (jh w)
  | all _ ih => exact forall_congr' fun x => ih (Fin.snoc w x)

/-- Insert or delete one point of the predicate by a formula translation. -/
def switch (add : Bool) {n : ℕ} (φ : language.Formula (Fin n)) : language.Formula (Fin (n + 1)) :=
  switchBounded add φ

theorem realize_switch (add : Bool) (A X : ZFSet.{u}) (φ : language.Formula (Fin n))
    (v : Fin n → ↥X) (z : X) :
    @Formula.Realize language ↥X (structureOn A X) _ (switch add φ) (Fin.snoc v z) ↔
    @Formula.Realize language ↥X (structureOn (if add then insert z.val A else A \ {z.val}) X)
      _ φ v :=
  realize_switchBounded add A X φ v z default

private theorem cons_snoc_eq {M : Type*} (x : M) (p : Fin n → M) (z : M) :
    Fin.cons x (Fin.snoc p z) = (Fin.snoc (Fin.cons x p) z : Fin (n + 2) → M) := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    change (Fin.cons x (Fin.snoc p z) : Fin (n + 2) → M) (Fin.last n).succ = z
    rw [Fin.cons_succ, Fin.snoc_last]
  | cast j =>
    rw [Fin.snoc_castSucc]
    cases j using Fin.cases with
    | zero => rfl
    | succ i =>
      change (Fin.cons x (Fin.snoc p z) : Fin (n + 2) → M) i.castSucc.succ = _
      rw [Fin.cons_succ, Fin.snoc_castSucc, Fin.cons_succ]

theorem definable_change (A X y : ZFSet.{u}) (z : X) (add : Bool) :
    DefinableOver (if add then insert z.val A else A \ {z.val}) X y → DefinableOver A X y := by
  rintro ⟨hy, n, φ, p, hp⟩
  refine ⟨hy, n + 1, switch add φ, Fin.snoc p z, fun x => ?_⟩
  rw [cons_snoc_eq, realize_switch]
  exact hp x

end IU.CardinalFoundation.Relative


namespace IU.CardinalFoundation.Relative

open FirstOrder FirstOrder.Language Mark
universe u

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A : ZFSet.{u}}
  {γ i κ : Ordinal.{u}}

/-- If the marker is present in X, use it as a parameter in both translations.
Otherwise the predicates already agree on the domain. -/
theorem definable_marked (hA : A ⊆ γ.toZFSet) (X y : ZFSet.{u}) :
    DefinableOver (marked γ A) X y ↔ DefinableOver A X y := by
  by_cases hx : γ.toZFSet ∈ X
  · let z : X := ⟨γ.toZFSet, hx⟩
    refine ⟨definable_change A X y z true, fun hy => ?_⟩
    apply definable_change (marked γ A) X y z false
    change DefinableOver (marked γ A \ {γ.toZFSet}) X y
    rwa [recover hA]
  · have e : structureOn (marked γ A) X = structureOn A X := by
      apply structureOn_congr
      intro z hz
      rw [marked, ZFSet.mem_insert_iff, or_iff_right (show z ≠ γ.toZFSet from fun h => hx (h ▸ hz))]
    unfold DefinableOver
    rw [e]

namespace LevelObservation

variable (h : LevelObservation level)
include h

/-- Adding the bound as a marker preserves every stage, even below the bound. -/
theorem marked_eq (hA : A ⊆ γ.toZFSet) (o : Ordinal.{u}) :
    level (marked γ A) o = level A o := by
  induction o using Ordinal.limitRecOn with
  | zero => rw [h.zero, h.zero]
  | add_one a ih =>
    apply ZFSet.ext
    intro y
    rw [h.succ, h.succ, ih, definable_marked hA]
  | limit a ha ih =>
    rw [h.limit _ a ha, h.limit _ a ha]
    exact congrArg ZFSet.iUnion (funext fun b : Set.Iio a => ih b.val b.property)

/-- Transfer from the marked good stage to the original predicate, using
the same marker as the last free variable on both sides of the inclusion. -/
theorem marked_elementary (hA : A ⊆ γ.toZFSet) (hγ : γ < κ) (hi : i < κ)
    (he : ∀ ⦃n : ℕ⦄ (φ : language.Formula (Fin n))
      (v : Fin n → ↥(level (marked γ A ∩ i.toZFSet) i)),
      @Formula.Realize language _ (structureOn (marked γ A) (level (marked γ A) κ))
        _ φ (inclusion (h.marked_inclusion hA hi) ∘ v) ↔
      @Formula.Realize language _ (structureOn (marked γ A ∩ i.toZFSet)
        (level (marked γ A ∩ i.toZFSet) i)) _ φ v) :
    ∀ ⦃n : ℕ⦄ (φ : language.Formula (Fin n)) (v : Fin n → ↥(level A i)),
      @Formula.Realize language _ (structureOn A (level A κ)) _ φ
        (inclusion (h.monotone A hi.le) ∘ v) ↔
      @Formula.Realize language _ (structureOn A (level A i)) _ φ v := by
  obtain ⟨hγi, hcut, -⟩ := h.marked_good hA hγ hi he
  let transfer (Y X D : ZFSet.{u}) := ∃ sub : Y ⊆ X,
    ∀ ⦃n : ℕ⦄ (φ : language.Formula (Fin n)) (v : Fin n → ↥Y),
      @Formula.Realize language _ (structureOn (marked γ A) X) _ φ (inclusion sub ∘ v) ↔
      @Formula.Realize language _ (structureOn D Y) _ φ v
  have e : transfer (level (marked γ A ∩ i.toZFSet) i) (level (marked γ A) κ)
      (marked γ A ∩ i.toZFSet) := ⟨h.marked_inclusion hA hi, he⟩
  rw [hcut, h.marked_eq hA i, h.marked_eq hA κ] at e
  obtain ⟨sub, e⟩ := e
  intro n φ v
  let z : level A i := ⟨γ.toZFSet, (h.toZFSet_mem_iff A).mpr hγi⟩
  have hφ := e (switch false φ) (Fin.snoc v z)
  rw [Fin.comp_snoc, realize_switch, realize_switch] at hφ
  change @Formula.Realize language _ (structureOn (marked γ A \ {γ.toZFSet}) (level A κ))
    _ φ (inclusion sub ∘ v) ↔ @Formula.Realize language _
    (structureOn (marked γ A \ {γ.toZFSet}) (level A i)) _ φ v at hφ
  rw [recover hA] at hφ
  exact hφ

end LevelObservation

end IU.CardinalFoundation.Relative

namespace IU.CardinalFoundation.Relative

open FirstOrder FirstOrder.Language Mark IndiscernibleTerms
open scoped Ordinal
universe u v
noncomputable section

variable {X A : ZFSet.{u}} {γ κ : Ordinal.{u}} {point : Index.{u} ↪ ↥X}
  {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}

/-- Every free slot is either a fixed ordinal parameter below the cut
or the same coordinate in each of two increasing tuples from the tail. -/
def TailType (A : ZFSet.{u}) (point : Index.{u} ↪ ↥X) : Prop :=
  let := structureOn A X
  ∀ (c : Index.{u}) {n : ℕ} (f g : Fin n → Index.{u}),
    StrictMono f → StrictMono g → (∀ i, c ≤ f i) → (∀ i, c ≤ g i) →
    ∀ {m : ℕ} (φ : language.Formula (Fin m)) (v w : Fin m → ↥X),
    (∀ j, (v j = w j ∧ (v j).val ∈ (point c).val) ∨
      ∃ i, v j = point (f i) ∧ w j = point (g i)) →
    (φ.Realize v ↔ φ.Realize w)

theorem TailType.apply (h : TailType A point) (c : Index.{u}) {n : ℕ}
    (f g : Fin n → Index.{u}) (hf : StrictMono f) (hg : StrictMono g)
    (cf : ∀ i, c ≤ f i) (cg : ∀ i, c ≤ g i) {I : Type v} (φ : language.Formula I)
    (v w : I → ↥X)
    (hv : ∀ j, (v j = w j ∧ (v j).val ∈ (point c).val) ∨
      ∃ i, v j = point (f i) ∧ w j = point (g i)) :
    @Formula.Realize language _ (structureOn A X) _ φ v ↔
      @Formula.Realize language _ (structureOn A X) _ φ w := by
  classical
  let := structureOn A X
  let e := Fintype.equivFin ↥φ.freeVarFinset
  let r : language.Formula (Fin (Fintype.card ↥φ.freeVarFinset)) := φ.restrictFreeVar e
  let p (x : I → ↥X) := fun j => x (e.symm j)
  have eq (x : I → ↥X) : r.Realize (p x) ↔ φ.Realize x := by
    unfold Formula.Realize r
    exact BoundedFormula.realize_restrictFreeVar x (by simp [p])
  rw [← eq, ← eq]
  exact h c f g hf hg cf cg r _ _ (fun j => hv (e.symm j))

theorem TailType.unmark (h : TailType (marked γ A) point) (hA : A ⊆ γ.toZFSet)
    (hz : γ.toZFSet ∈ X) (hp : ∀ c, γ.toZFSet ∈ (point c).val) : TailType A point := by
  let z : X := ⟨γ.toZFSet, hz⟩
  intro c n f g hf hg cf cg m φ v w hv
  have ha := h c f g hf hg cf cg (switch false φ) (Fin.snoc v z) (Fin.snoc w z) (by
    intro j
    cases j using Fin.lastCases with
    | last => rw [Fin.snoc_last, Fin.snoc_last]; exact .inl ⟨rfl, hp c⟩
    | cast i => rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hv i)
  rw [realize_switch, realize_switch] at ha
  change @Formula.Realize language _ (structureOn (marked γ A \ {γ.toZFSet}) X) _ φ v ↔
    @Formula.Realize language _ (structureOn (marked γ A \ {γ.toZFSet}) X) _ φ w at ha
  rwa [recover hA] at ha

def Elementary (A Y D X : ZFSet.{u}) : Prop :=
  ∃ h : Y ⊆ X, ∀ ⦃n : ℕ⦄ (φ : language.Formula (Fin n)) (v : Fin n → ↥Y),
    @Formula.Realize language _ (structureOn D X) _ φ (inclusion h ∘ v) ↔
    @Formula.Realize language _ (structureOn A Y) _ φ v

def Good (level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}) (A : ZFSet.{u}) (κ : Ordinal.{u}) : Prop :=
  ∃ p : Index.{u} ↪ ↥(level A κ),
    (∀ i j, i < j → (p i).val ∈ (p j).val) ∧ TailType A p ∧
      ∀ c, ∃ i < κ, (p c).val = i.toZFSet ∧
        Elementary (A ∩ i.toZFSet) (level (A ∩ i.toZFSet) i) A (level A κ)

structure EarlyPoints (level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}) (A : ZFSet.{u})
    (γ κ : Ordinal.{u}) (p : Index.{u} ↪ ↥(level A κ)) : Prop where
  increasing : ∀ i j, i < j → (p i).val ∈ (p j).val
  tail : TailType A p
  ord : ∀ c, (p c).val.IsOrdinal
  early : ∀ c, γ < (p c).val.rank
  elem : ∀ c, Elementary A (level A (p c).val.rank) A (level A κ)

/-- Move from the single marked good set to the original predicate. -/
theorem LevelObservation.early_points (H : LevelObservation level)
    (good : ∀ D ⊆ κ.toZFSet, Good level D κ) (hA : A ⊆ γ.toZFSet) (hγ : γ < κ) :
    ∃ p, EarlyPoints level A γ κ p := by
  have h := good (marked γ A) (by
    intro x hx
    have e := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ
    rcases ZFSet.mem_insert_iff.mp hx with rfl | ha
    · exact e
    · exact (ZFSet.isOrdinal_toZFSet κ).mem_trans (hA ha) e)
  unfold Good at h
  rw [H.marked_eq hA κ] at h
  obtain ⟨p, hi, ht, he⟩ := h
  have cut (c) : (p c).val.IsOrdinal ∧ γ < (p c).val.rank ∧
      Elementary A (level A (p c).val.rank) A (level A κ) := by
    obtain ⟨i, hi, eq, e⟩ := he c
    rw [← H.marked_eq hA κ] at e
    obtain ⟨sub, e⟩ := e
    rw [eq, Ordinal.rank_toZFSet]
    exact ⟨ZFSet.isOrdinal_toZFSet _, (H.marked_good hA hγ hi e).1,
      H.monotone A hi.le, H.marked_elementary hA hγ hi e⟩
  refine ⟨p, hi, ht.unmark hA ((H.toZFSet_mem_iff A).mpr hγ) ?_,
    fun c => (cut c).1, fun c => (cut c).2.1, fun c => (cut c).2.2⟩
  intro c
  rw [← (cut c).1.toZFSet_rank_eq]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (cut c).2.1

end
end IU.CardinalFoundation.Relative

namespace IU.CardinalFoundation.Relative

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v

/-- Each basic function has a graph in the original two-relation language,
with the value in the first position. -/
def FunctionGraphs (L : Language.{u, u}) (X A : ZFSet.{u}) [L.Structure ↥X] : Prop :=
  ∀ {n} (k : L.Functions n), ∃ φ : language.Formula (Fin (n + 1)),
    ∀ (x : Fin n → ↥X) (y : X),
      @Formula.Realize language ↥X (structureOn A X) _ φ (Fin.cons y x) ↔ y = funMap k x

namespace FunctionGraphs

variable {L : Language.{u, u}} {X A : ZFSet.{u}} [L.Structure ↥X]
  (G : FunctionGraphs L X A) {I : Type v}
include G

/-- A graph for a term with arbitrary names for the inputs and the output.
At a function application the new variables hold its immediate argument values. -/
theorem graph (t : L.Term I) :
    ∀ {J : Type v} (f : I → J) (y : J), ∃ ψ : language.Formula J, ∀ v : J → ↥X,
      @Formula.Realize language ↥X (structureOn A X) _ ψ v ↔ v y = t.realize (v ∘ f) := by
  let := structureOn A X
  induction t with
  | var i =>
    intro J f y
    exact ⟨(Term.var y).equal (.var (f i)), fun _ => Formula.realize_equal⟩
  | @func n k ts ih =>
    intro J f y
    obtain ⟨φ, hφ⟩ := G k
    choose ψ hψ using fun i => ih i (J := J ⊕ Fin n) (Sum.inl ∘ f) (.inr i)
    let g : Fin (n + 1) → J ⊕ Fin n := Fin.cons (.inl y) Sum.inr
    refine ⟨(φ.relabel g ⊓ Formula.iInf ψ).iExs (Fin n), fun v => ?_⟩
    simp only [Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
      Formula.realize_relabel, g, Fin.comp_cons, Sum.elim_inl, Sum.elim_comp_inr, hφ,
      hψ, ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_inr, Term.realize_func]
    exact ⟨fun ⟨x, hx, hv⟩ => hx.trans (congrArg (funMap k) (funext hv)),
      fun h => ⟨_, h, fun _ => rfl⟩⟩

theorem equal (t r : L.Term I) :
    ∃ φ : language.Formula I, ∀ v : I → ↥X,
      @Formula.Realize language ↥X (structureOn A X) _ φ v ↔ t.realize v = r.realize v := by
  let := structureOn A X
  obtain ⟨φ, hφ⟩ := G.graph t (J := I ⊕ Fin 1) Sum.inl (.inr 0)
  obtain ⟨ψ, hψ⟩ := G.graph r (J := I ⊕ Fin 1) Sum.inl (.inr 0)
  refine ⟨(φ ⊓ ψ).iExs (Fin 1), fun v => ?_⟩
  simp only [Formula.realize_iExs, Formula.realize_inf, hφ, hψ, Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun ⟨_, hx, hy⟩ => hx.symm.trans hy, fun h => ⟨fun _ => t.realize v, rfl, h⟩⟩

theorem mem (t r : L.Term I) :
    ∃ φ : language.Formula I, ∀ v : I → ↥X,
      @Formula.Realize language ↥X (structureOn A X) _ φ v ↔
        (t.realize v).val ∈ (r.realize v).val := by
  let := structureOn A X
  obtain ⟨φ, hφ⟩ := G.graph t (J := I ⊕ Fin 2) Sum.inl (.inr 0)
  obtain ⟨ψ, hψ⟩ := G.graph r (J := I ⊕ Fin 2) Sum.inl (.inr 1)
  let m : language.Formula (I ⊕ Fin 2) :=
    Relations.formula₂ (L := language) Rel.mem (.var (.inr 0)) (.var (.inr 1))
  refine ⟨(φ ⊓ (ψ ⊓ m)).iExs (Fin 2), fun v => ?_⟩
  simp only [Formula.realize_iExs, Formula.realize_inf, hφ, hψ, Sum.elim_comp_inl,
    m, Formula.realize_rel₂, Term.realize_var, Sum.elim_inr]
  change (∃ x : Fin 2 → ↥X, x 0 = t.realize v ∧ x 1 = r.realize v ∧
    (x 0).val ∈ (x 1).val) ↔ _
  constructor
  · rintro ⟨x, ht, hr, hm⟩
    rwa [ht, hr] at hm
  · exact fun h => ⟨![t.realize v, r.realize v], rfl, rfl, h⟩

theorem pred (t : L.Term I) :
    ∃ φ : language.Formula I, ∀ v : I → ↥X,
      @Formula.Realize language ↥X (structureOn A X) _ φ v ↔ (t.realize v).val ∈ A := by
  let := structureOn A X
  obtain ⟨φ, hφ⟩ := G.graph t (J := I ⊕ Fin 1) Sum.inl (.inr 0)
  let p : language.Formula (I ⊕ Fin 1) :=
    Relations.formula₁ (L := language) Rel.pred (.var (.inr 0))
  refine ⟨(φ ⊓ p).iExs (Fin 1), fun v => ?_⟩
  simp only [Formula.realize_iExs, Formula.realize_inf, hφ, Sum.elim_comp_inl,
    p, Formula.realize_rel₁, Term.realize_var, Sum.elim_inr]
  change (∃ x : Fin 1 → ↥X, x 0 = t.realize v ∧ (x 0).val ∈ A) ↔ _
  exact ⟨fun ⟨_, ht, hp⟩ => ht ▸ hp, fun h => ⟨fun _ => t.realize v, rfl, h⟩⟩

end FunctionGraphs
end IU.CardinalFoundation.Relative


namespace IU.CardinalFoundation.Relative.FunctionGraphs

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Mark
universe u

/-- Bind just the output variable of a graph formula, leaving all input variables free. -/
private theorem exists_output {M : Type*} [language.Structure M] {n : ℕ}
    (φ : language.Formula (Fin (n + 1))) (v : Fin n → M) :
    ((φ.relabel (Fin.cons (α := fun _ => Fin n ⊕ Fin 1) (.inr 0) Sum.inl)).iExs
      (Fin 1)).Realize v ↔ ∃ z : M, φ.Realize (Fin.cons z v) := by
  simp only [Formula.realize_iExs, Formula.realize_relabel, Fin.comp_cons, Sum.elim_inr,
    Sum.elim_comp_inl]
  exact ⟨fun ⟨w, hw⟩ => ⟨w 0, hw⟩, fun ⟨z, hz⟩ => ⟨fun _ => z, hz⟩⟩

/-- An elementary subdomain for membership and the predicate is closed under
the expansion functions whose graphs are definable in the larger domain. -/
theorem closed {L : Language.{u,u}} {X A Y : ZFSet.{u}} [L.Structure ↥X]
    (G : FunctionGraphs L X A) (hsub : Y ⊆ X)
    (he : ∀ ⦃n : ℕ⦄ (φ : language.Formula (Fin n)) (v : Fin n → ↥Y),
      @Formula.Realize language _ (structureOn A X) _ φ (inclusion hsub ∘ v) ↔
      @Formula.Realize language _ (structureOn A Y) _ φ v)
    {n : ℕ} (k : L.Functions n) (x : Fin n → ↥X) (hx : ∀ i, (x i).val ∈ Y) :
    (funMap k x).val ∈ Y := by
  let := structureOn A X
  let := structureOn A Y
  let v : Fin n → ↥Y := fun i => ⟨(x i).val, hx i⟩
  have ev : inclusion hsub ∘ v = x := rfl
  obtain ⟨φ, hφ⟩ := G k
  have h := he ((φ.relabel (Fin.cons (α := fun _ => Fin n ⊕ Fin 1) (.inr 0) Sum.inl)).iExs
    (Fin 1)) v
  rw [exists_output, exists_output, ev] at h
  obtain ⟨y, hy⟩ := h.mp ⟨funMap k x, (hφ x _).mpr rfl⟩
  have hxy := (he φ (Fin.cons y v)).mpr hy
  rw [Fin.comp_cons, ev, hφ] at hxy
  rw [← hxy]
  exact y.property

end IU.CardinalFoundation.Relative.FunctionGraphs

namespace IU.CardinalFoundation.IndiscernibleTerms.Bank

open FirstOrder FirstOrder.Language
open scoped Cardinal

universe u
noncomputable section

/-- A relative formula with a term at each argument. The terms share n generator
positions and the given parameter names. -/
abbrev Test (L : Language.{u, u}) (P : Type u) :=
  Σ n m : ℕ, Relative.language.Formula (Fin m) × (Fin m → L.Term (Fin n ⊕ P))

variable {L : Language.{u, u}} {P : Type u} {κ : Cardinal.{u}}

private theorem countable_symbols : Countable Relative.language.Symbols := by
  let c : Bool → Relative.language.Symbols := fun b =>
    if b then .inr ⟨2, Relative.Rel.mem⟩ else .inr ⟨1, Relative.Rel.pred⟩
  apply Function.Surjective.countable (f := c)
  rintro (⟨n, F⟩ | ⟨n, R⟩)
  · exact Empty.elim F
  · change Relative.Rel n at R
    cases R with
    | mem => exact ⟨true, rfl⟩
    | pred => exact ⟨false, rfl⟩

private theorem nat_sigma_lt (hκ : κ.IsInaccessible) {T : ℕ → Type u}
    (h : ∀ n, #(T n) < κ) : #(Σ n, T n) < κ := by
  rw [Cardinal.mk_sigma]
  exact Cardinal.sum_lt_lift_of_isRegular.{0, u} hκ.isRegular
    (by rw [Cardinal.mk_nat, Cardinal.lift_aleph0]; exact hκ.aleph0_lt) h

theorem test_card_lt (hκ : κ.IsInaccessible) (hP : #P < κ)
    (hL : #(Σ n, L.Functions n) < κ) : #(Test L P) < κ := by
  let := countable_symbols
  apply nat_sigma_lt hκ
  intro n
  have ht : #(L.Term (Fin n ⊕ P)) < κ := by
    refine Term.card_le.trans_lt (max_lt hκ.aleph0_lt ?_)
    simp only [Cardinal.mk_sum, Cardinal.mk_fin, Cardinal.lift_uzero, Cardinal.lift_id,
      Cardinal.lift_natCast]
    exact Cardinal.add_lt_of_lt hκ.aleph0_lt.le
      (Cardinal.add_lt_of_lt hκ.aleph0_lt.le (hκ.nat_lt n) hP) hL
  apply nat_sigma_lt hκ
  intro m
  rw [Cardinal.mk_prod, Cardinal.lift_uzero]
  refine Cardinal.mul_lt_of_lt hκ.aleph0_lt.le
    ((Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0).trans_lt hκ.aleph0_lt) ?_
  rw [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_fin, Cardinal.lift_natCast,
    Cardinal.power_natCast]
  induction m with
  | zero => rw [pow_zero]; exact Cardinal.one_lt_aleph0.trans hκ.aleph0_lt
  | succ m ih => rw [pow_succ]; exact Cardinal.mul_lt_of_lt hκ.aleph0_lt.le ih ht

variable {X : ZFSet.{u}} [L.Structure ↥X] (B : Bank L X P)

/-- Truth on all increasing tuples of the original bank, with parameters fixed. -/
def truth (A : ZFSet.{u}) (t : Test L P) : Prop :=
  ∀ f : Fin t.1 → Index.{u}, StrictMono f →
    @Formula.Realize Relative.language ↥X (Relative.structureOn A X) _ t.2.2.1
      (fun i => (t.2.2.2 i).realize (Sum.elim (B.point ∘ f) B.param))

/-- Code the true tests as a bounded set of ordinals using one numbering of
the whole test space. -/
theorem truth_code (A : ZFSet.{u}) (hκ : κ.IsInaccessible) (hP : #P < κ)
    (hL : #(Σ n, L.Functions n) < κ) :
    ∃ δ < κ.ord, ∃ (code : Test L P ↪ δ.ToType) (S : ZFSet.{u}),
      S ∈ ZFSet.vonNeumann κ.ord ∧ S ⊆ δ.toZFSet ∧
      ∀ t, (code t : Ordinal).toZFSet ∈ S ↔ B.truth A t := by
  let δ := (#(Test L P)).ord
  have hδ : δ < κ.ord := Cardinal.ord_lt_ord.mpr (test_card_lt hκ hP hL)
  obtain ⟨code⟩ := (Cardinal.le_def (Test L P) δ.ToType).mp (Cardinal.mk_ord_toType _).ge
  let S := ZFSet.sep (fun z => ∃ t, (code t : Ordinal).toZFSet = z ∧ B.truth A t) δ.toZFSet
  have hs : S ⊆ δ.toZFSet := ZFSet.sep_subset
  refine ⟨δ, hδ, code, S, ZFSet.mem_vonNeumann_of_subset hs ?_, hs, ?_⟩
  · rwa [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
  · intro t
    unfold S
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨-, r, hr, h⟩
      have he : code r = code t :=
        (@Ordinal.ToType.mk δ).symm.injective (Subtype.ext (Ordinal.toZFSet_injective hr))
      exact code.injective he ▸ h
    · exact fun ht => ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (code t).toOrd.property, t, rfl, ht⟩

end
end IU.CardinalFoundation.IndiscernibleTerms.Bank

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Relative IndiscernibleTerms
open scoped Ordinal Cardinal
universe u
noncomputable section

/-- Data on the original structure alone. Graph definability is in the
two-relation language and does not use the indiscernibles. -/
structure SourceExpansion (L : Language.{u,u}) (X A : ZFSet.{u}) [L.Structure ↥X]
    (level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}) where
  mem : L.Relations 2
  pred : L.Relations 1
  sep : L.Functions 2
  mem_ok : ∀ x y : X, RelMap mem ![x,y] ↔ x.val ∈ y.val
  pred_ok : ∀ x : X, RelMap pred ![x] ↔ x.val ∈ A
  sep_ok : Separates X sep
  graphs : FunctionGraphs L X A
  witness : HasWitnesses L X A
  symbols : Bank.StageSymbols L X A level

namespace SourceExpansion

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {L : Language.{u,u}}
  {X A : ZFSet.{u}} {P : Type u} [L.Structure ↥X] (E : SourceExpansion L X A level)
  {p : Index.{u} ↪ ↥X} (h : TailType A p) (v : P → ↥X)
  (hv : ∀ c i, (v i).val ∈ (p c).val)

include h hv in
private theorem same {n : ℕ} (f g : Fin n → Index.{u}) (hf : StrictMono f) (hg : StrictMono g)
    (φ : language.Formula (Fin n ⊕ P)) :
    @Formula.Realize language _ (structureOn A X) _ φ (Sum.elim (p ∘ f) v) ↔
    @Formula.Realize language _ (structureOn A X) _ φ (Sum.elim (p ∘ g) v) := by
  let c : Index.{u} := Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩
  have bot (i : Index.{u}) : c ≤ i :=
    (Ordinal.ToType.mk.le_iff_le).mpr (show (0 : Ordinal) ≤ (i : Ordinal) from bot_le)
      |>.trans_eq (Ordinal.ToType.mk.apply_symm_apply i)
  apply h.apply c f g hf hg (fun _ => bot _) (fun _ => bot _)
  rintro (j | j)
  · exact .inr ⟨j, rfl, rfl⟩
  · exact .inl ⟨rfl, hv _ _⟩

/-- Derive the actual bank atoms from the original, unexpanded tail type. -/
def bank : Bank L X P where
  mem := E.mem
  actual := E.mem_ok
  param := v
  point := p
  indisc := by
    intro n f g hf hg t r
    obtain ⟨φ, he⟩ := FunctionGraphs.equal E.graphs t r
    obtain ⟨ψ, hm⟩ := FunctionGraphs.mem E.graphs t r
    simp only [Formula.realize_equal, Formula.realize_rel₂, E.mem_ok]
    rw [← he, ← he, ← hm, ← hm]
    exact ⟨same h v hv f g hf hg φ, same h v hv f g hf hg ψ⟩

def unary : (E.bank h v hv).Unary A where
  symbol := E.pred
  actual := E.pred_ok
  indisc := by
    intro n f g hf hg t
    obtain ⟨φ, hp⟩ := FunctionGraphs.pred E.graphs t
    simp only [Formula.realize_rel₁, E.pred_ok]
    rw [← hp, ← hp]
    exact same h v hv f g hf hg φ

theorem tail : (E.bank h v hv).TailEquality := by
  intro c n f g hf hg cf cg t x
  obtain ⟨φ, he⟩ := FunctionGraphs.equal E.graphs t (.var (.inr (.inr x)))
  let w : P ⊕ (E.bank h v hv).Early c → ↥X := Sum.elim v Subtype.val
  have eq := h.apply c f g hf hg cf cg φ (Sum.elim (p ∘ f) w) (Sum.elim (p ∘ g) w) (by
    rintro (j | j | j)
    · exact .inr ⟨j, rfl, rfl⟩
    · exact .inl ⟨rfl, hv _ _⟩
    · exact .inl ⟨rfl, j.property⟩)
  rw [he, he] at eq
  exact eq

end SourceExpansion
end
end IU.CardinalFoundation

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms
open scoped Cardinal Ordinal
universe u
noncomputable section

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A : ZFSet.{u}}
  {γ : Ordinal.{u}} {κ : Cardinal.{u}} {L : Language.{u,u}} [L.Structure ↥(level A κ.ord)]

/-- The original bank, with every ordinal through γ named. -/
structure Generated (level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u})
    {κ : Cardinal.{u}} {γ : Ordinal.{u}} {A : ZFSet.{u}} {L : Language.{u,u}}
    [L.Structure ↥(level A κ.ord)] (B : Bank L (level A κ.ord) (γ+1).ToType) : Prop where
  names : ∀ i, (B.param i).val = (i : Ordinal).toZFSet
  ord : ∀ i, (B.point i).val.IsOrdinal
  increasing : ∀ i j, i < j → (B.point i).val ∈ (B.point j).val
  tail : B.TailEquality
  cuts : B.ClosedCuts level A

theorem generate_bank (H : LevelObservation level) (hκ : κ.IsInaccessible)
    (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord) (hA : A ⊆ γ.toZFSet) (hγ : γ < κ.ord)
    (E : SourceExpansion L (level A κ.ord) A level) :
    ∃ B : Bank L (level A κ.ord) (γ+1).ToType, Generated level B ∧ Nonempty (B.Unary A) := by
  obtain ⟨p, hp⟩ := H.early_points good hA hγ
  have hγκ := (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt hγ
  let v : (γ+1).ToType → ↥(level A κ.ord) := fun i =>
    ⟨(i : Ordinal).toZFSet, (H.toZFSet_mem_iff A).mpr
      (lt_trans (show (i : Ordinal) < γ+1 from i.toOrd.property) hγκ)⟩
  have low (c) (i : (γ+1).ToType) : (i : Ordinal) < (p c).val.rank := by
    have h : (i : Ordinal) < γ+1 := i.toOrd.property
    have h := Order.lt_succ_iff.mp (lt_of_lt_of_eq h (Order.succ_eq_add_one γ).symm)
    exact h.trans_lt (hp.early c)
  have hv (c i) : (v i).val ∈ (p c).val := by
    rw [← (hp.ord c).toZFSet_rank_eq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (low c i)
  refine ⟨E.bank hp.tail v hv, ⟨fun _ => rfl, hp.ord, hp.increasing,
    E.tail hp.tail v hv, ?_⟩, ⟨E.unary hp.tail v hv⟩⟩
  constructor
  · exact fun c i => (H.toZFSet_mem_iff A).mpr (low c i)
  · intro c n k x hx
    obtain ⟨sub, he⟩ := hp.elem c
    exact FunctionGraphs.closed E.graphs sub he k x hx

namespace Generated

variable {B : Bank L (level A κ.ord) (γ+1).ToType}
  (G : Generated level B) (E : SourceExpansion L (level A κ.ord) A level) (U : B.Unary A)
  (hA : A ⊆ γ.toZFSet)

include G E hA in
theorem fixed (a : Ordinal.{u}) : U.predImage a = A := by
  let β : (γ+1).ToType := Ordinal.ToType.mk ⟨γ, lt_add_one γ⟩
  let name := Bank.inc (lt_add_one γ).le
  refine Bank.predicate_fixed U E.sep_ok β name ?_ ?_ hA a
  · simp only [G.names, β, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
  · intro i
    rw [G.names, Bank.inc_toOrd]

end Generated
end
end IU.CardinalFoundation

namespace IU.CardinalFoundation.IndiscernibleTerms.Bank
open FirstOrder FirstOrder.Language Relative
open scoped Ordinal
universe u
noncomputable section

variable {L : Language.{u,u}} {X A : ZFSet.{u}} [L.Structure ↥X] {P : Type u}
  {B : Bank L X P} {s : L.Functions 2} {a : Ordinal.{u}} {n m : ℕ}

def instanceAt (B : Bank L X P) (p : Fin n → a.ToType) (t : L.Term (Fin n ⊕ P)) :
    B.hull a := B.atHull (t.relabel (Sum.map p id))

private theorem support_test (p : Fin n → a.ToType) (t : L.Term (Fin n ⊕ P)) :
    (t.relabel (Sum.map p id)).varFinsetLeft ⊆ Finset.univ.image p := by
  induction t with
  | var i =>
    cases i with
    | inl i => simp
    | inr i => simp
  | func k x ih =>
    intro j hj
    rw [Term.relabel, Term.varFinsetLeft, Finset.mem_biUnion] at hj
    obtain ⟨i, _, hi⟩ := hj
    exact ih i hi

/-- The same complete test at any increasing tuple in the original bank
and any increasing tuple in a collapsed term model. -/
theorem realization_test (U : B.Unary A) (hs : Separates X s) (hwit : HasWitnesses L X A)
    (φ : language.Formula (Fin m)) (t : Fin m → L.Term (Fin n ⊕ P))
    (p : Fin n → a.ToType) (hp : StrictMono p)
    (f : Fin n → Index.{u}) (hf : StrictMono f) :
    @Formula.Realize language _ (structureOn (U.predImage a) (B.hull a)) _ φ
      (B.instanceAt p ∘ t) ↔
    @Formula.Realize language _ (structureOn A X) _ φ
      (fun i => (t i).realize (Sum.elim (B.point ∘ f) B.param)) := by
  let z : Index.{u} := Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩
  let g := Function.extend p f (fun _ => z)
  have hg (i) : g (p i) = f i := hp.injective.extend_apply _ _ _
  let S := Finset.univ.image p
  have inc : StrictMonoOn g ↑S := by
    intro i hi j hj hij
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj
    rw [hg, hg]
    exact hf (hp.lt_iff_lt.mp hij)
  let v := fun i => (t i).relabel (Sum.map p id)
  have eq : B.eval g ∘ v = fun i => (t i).realize (Sum.elim (B.point ∘ f) B.param) := by
    funext i
    rw [Function.comp_apply, eval]
    unfold v
    rw [Term.realize_relabel, Sum.elim_comp_map]
    have e : (B.point ∘ g) ∘ p = B.point ∘ f := funext fun j => congrArg B.point (hg j)
    rw [e]
    rfl
  rw [← eq]
  exact transfer_formula U hs hwit φ v (fun i => support_test p (t i)) g inc

theorem truth_iff (U : B.Unary A) (hs : Separates X s) (hwit : HasWitnesses L X A)
    (φ : language.Formula (Fin m)) (t : Fin m → L.Term (Fin n ⊕ P))
    (p : Fin n → a.ToType) (hp : StrictMono p) :
    B.truth A ⟨n, m, φ, t⟩ ↔
      @Formula.Realize language _ (structureOn (U.predImage a) (B.hull a)) _ φ
        (B.instanceAt p ∘ t) := by
  constructor
  · intro h
    let S := Finset.univ.image p
    have hf := place_strict.{u,u} _ S.countable_toSet
    have inc : StrictMono ((place _ S.countable_toSet : a.ToType → Index.{u}) ∘ p) :=
      fun i j h => hf (Finset.mem_image_of_mem p (Finset.mem_univ i))
        (Finset.mem_image_of_mem p (Finset.mem_univ j)) (hp h)
    exact (realization_test U hs hwit φ t p hp _ inc).mpr (h _ inc)
  · exact fun h f hf => (realization_test U hs hwit φ t p hp f hf).mp h

end
end IU.CardinalFoundation.IndiscernibleTerms.Bank


namespace IU.CardinalFoundation.Presentation

open Mark
universe u
noncomputable section

variable {κ : Cardinal.{u}} {γ δ : Ordinal.{u}}

/-- External ordinal address of the ordered pair of indices. -/
def pairIndex (i j : γ.ToType) : Ordinal.{u} := γ * (i : Ordinal) + (j : Ordinal)

theorem pairIndex_lt (i j : γ.ToType) : pairIndex i j < γ * γ :=
  Ordinal.lt_mul_iff.mpr ⟨i, i.toOrd.property, j, j.toOrd.property, rfl⟩

private theorem index_inj {i j : γ.ToType} (h : (i : Ordinal) = (j : Ordinal)) : i = j :=
  (@Ordinal.ToType.mk γ).symm.injective (Subtype.ext h)

theorem pairIndex_inj {i j k l : γ.ToType} (h : pairIndex i j = pairIndex k l) :
    i = k ∧ j = l := by
  have hγ : γ ≠ 0 := ne_of_gt (bot_le.trans_lt i.toOrd.property)
  have row (s t : γ.ToType) : pairIndex s t / γ = (s : Ordinal) := by
    rw [pairIndex, Ordinal.mul_add_div _ hγ, Ordinal.div_eq_zero_of_lt t.toOrd.property, add_zero]
  have e : i = k := index_inj (by rw [← row i j, ← row k l, h])
  subst k
  exact ⟨rfl, index_inj (add_left_cancel h)⟩

variable (R : γ.ToType → γ.ToType → Prop) (root : γ.ToType)

/-- Reserve the square for relations, then append the delimiter and the root offset. -/
def edges : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ i j, R i j ∧ z = (pairIndex i j).toZFSet) (γ * γ).toZFSet

def ordinalTrack : ZFSet.{u} := rooted (γ * γ) root (edges R)

theorem read_edge (i j : γ.ToType) :
    (pairIndex i j).toZFSet ∈ ordinalTrack R root ↔ R i j := by
  have hp := pairIndex_lt i j
  have ne {b : Ordinal.{u}} (hb : γ * γ ≤ b) : (pairIndex i j).toZFSet ≠ b.toZFSet :=
    fun e => (hp.trans_le hb).ne (Ordinal.toZFSet_injective e)
  rw [ordinalTrack, rooted, marked, ZFSet.mem_insert_iff, or_iff_right (ne (lt_tag _ _).le),
    marked, ZFSet.mem_insert_iff, or_iff_right (ne le_rfl), edges, ZFSet.mem_sep]
  constructor
  · rintro ⟨-, k, l, hkl, he⟩
    obtain ⟨rfl, rfl⟩ := pairIndex_inj (Ordinal.toZFSet_injective he)
    exact hkl
  · exact fun h => ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hp, i, j, h, rfl⟩

theorem read_root (i : γ.ToType) :
    (tag (γ * γ) i).toZFSet ∈ ordinalTrack R root ↔ i = root := by
  rw [ordinalTrack, rooted, marked, ZFSet.mem_insert_iff]
  constructor
  · rintro (e | hm)
    · exact index_inj (add_left_cancel (Ordinal.toZFSet_injective e))
    · have hsub : edges R ⊆ (γ * γ).toZFSet := ZFSet.sep_subset
      exact (ZFSet.mem_irrefl _ (inner_subset hsub i hm)).elim
  · rintro rfl
    exact Or.inl rfl

/-- The delimiter determines γ since the ordinal square is strictly increasing. -/
theorem read_width {D : δ.ToType → δ.ToType → Prop} {r : δ.ToType}
    (h : ordinalTrack R root = ordinalTrack D r) : γ = δ := by
  have sq : StrictMono (fun a : Ordinal.{u} => a * a) :=
    fun a b hab => (mul_le_mul_left hab.le a).trans_lt
      (mul_lt_mul_of_pos_left hab (bot_le.trans_lt hab))
  exact sq.injective (rooted_inj (show edges R ⊆ (γ * γ).toZFSet from ZFSet.sep_subset)
    (show edges D ⊆ (δ * δ).toZFSet from ZFSet.sep_subset) h).1

theorem track_subset : ordinalTrack R root ⊆ (tag (γ * γ) γ).toZFSet := by
  intro z hz
  rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
  · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((add_lt_add_iff_left _).mpr root.toOrd.property)
  · exact inner_subset (show edges R ⊆ (γ * γ).toZFSet from ZFSet.sep_subset) γ hz

theorem track_bound (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) :
    tag (γ * γ) γ < κ.ord := by
  have hg := Cardinal.lt_ord.mp hγ
  have hsq : γ * γ < κ.ord := Cardinal.lt_ord.mpr (by
    rw [Ordinal.card_mul]
    exact Cardinal.mul_lt_of_lt hκ.aleph0_lt.le hg hg)
  have hs := (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt hsq
  rw [tag, Cardinal.lt_ord, Ordinal.card_add]
  exact Cardinal.add_lt_of_lt hκ.aleph0_lt.le (Cardinal.lt_ord.mp hs) hg

/-- External coding of the bounded presentation by a single predicate of ordinals.
The edge and root tests are ordinary membership at the displayed ordinal addresses. -/
theorem bounded_ordinalTrack {x : ZFSet.{u}} (hκ : κ.IsInaccessible)
    (hx : x ∈ ZFSet.vonNeumann κ.ord) :
    ∃ T ∈ ZFSet.vonNeumann κ.ord, T.IsTransitive ∧ x ∈ T ∧
      (∀ S : ZFSet.{u}, S.IsTransitive → x ∈ S → T ⊆ S) ∧
      ∃ γ : Ordinal.{u}, γ < κ.ord ∧ γ = T.card.ord ∧
        ∃ (e : γ.ToType ≃ ↥T) (r : γ.ToType) (D : γ.ToType → γ.ToType → Prop),
          (e r).val = x ∧ (∀ i j, D i j ↔ (e i).val ∈ (e j).val) ∧
          WellFounded D ∧ (∀ i j, (∀ k, D k i ↔ D k j) → i = j) ∧
          tag (γ * γ) γ < κ.ord ∧ ordinalTrack D r ⊆ (tag (γ * γ) γ).toZFSet ∧
          ordinalTrack D r ∈ ZFSet.vonNeumann κ.ord ∧
          (∀ i j, (pairIndex i j).toZFSet ∈ ordinalTrack D r ↔ D i j) ∧
          (∀ i : γ.ToType, (tag (γ * γ) i).toZFSet ∈ ordinalTrack D r ↔ i = r) := by
  obtain ⟨T, hT, ht, hm, hl, a, ha, hw, e, r, D, hr, hd, wf, ext⟩ := bounded hκ hx
  have hb := track_bound hκ ha
  have hs := track_subset D r
  refine ⟨T, hT, ht, hm, hl, a, ha, hw, e, r, D, hr, hd, wf, ext, hb, hs, ?_,
    read_edge D r, read_root D r⟩
  exact ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_mono hs).trans_lt
    (by rwa [Ordinal.rank_toZFSet]))

end
end IU.CardinalFoundation.Presentation

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms Mark
open scoped Ordinal Cardinal
universe u
noncomputable section

abbrev LimitIndex (κ : Cardinal.{u}) := {b : Set.Iio κ.ord // Order.IsSuccLimit b.val}

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A : ZFSet.{u}}
  {γ : Ordinal.{u}} {κ : Cardinal.{u}} {L : Language.{u,u}} [L.Structure ↥(level A κ.ord)]

namespace Generated

variable {B : Bank L (level A κ.ord) (γ+1).ToType}
  (G : Generated level B) (E : SourceExpansion L (level A κ.ord) A level) (U : B.Unary A)
  (hA : A ⊆ γ.toZFSet) (H : LevelObservation level) (hκ : κ.IsInaccessible)
  (hγ : γ < κ.ord) (hL : #(Σ n, L.Functions n) < κ)

private theorem small_names (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) :
    #(γ+1).ToType < κ := by
  rw [Cardinal.mk_toType, ← Cardinal.lt_ord]
  exact (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt hγ

include G E U hA H hκ

theorem stages_exist (a : Ordinal.{u}) :
    InternalStages A (B.hull a) (B.stages E.symbols a) :=
  Bank.internal_stages E.symbols H U E.sep_ok E.witness (H.transitive A κ.ord) rfl
    (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le) (G.fixed E U hA a)

theorem maps {a b : Ordinal.{u}} (ha : Order.IsSuccLimit a) (h : a ≤ b)
    (x : B.hull a) : (B.hullMap E.sep_ok (Bank.inc h) x).val = x.val :=
  Bank.hullMap_fixed E.symbols H U E.sep_ok E.witness rfl
    (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le) (G.fixed E U hA)
    G.increasing G.tail G.ord G.cuts ha h x

include hγ hL

theorem proper {a : Ordinal.{u}} (ha : a < κ.ord) :
    (∃! b, b < κ.ord ∧ B.hull a = level A b) ∧
    B.hull a ∈ level A κ.ord ∧ B.hull a ⊂ level A κ.ord :=
  H.hull_earlier_level B hκ (small_names hκ hγ) hL ha
    ⟨_, G.stages_exist E U hA H hκ a⟩

theorem union : ZFSet.iUnion (fun i : LimitIndex κ => B.hull i.val.val) = level A κ.ord :=
  H.limit_hull_union_inaccessible B hκ (small_names hκ hγ) hL G.ord G.increasing
    (fun a _ _ => ⟨_, G.stages_exist E U hA H hκ a⟩)

theorem elementary (i : LimitIndex κ) : Elementary A (B.hull i.val.val) A (level A κ.ord) := by
  let D := fun j : LimitIndex κ => B.hull j.val.val
  have sub (j : LimitIndex κ) : D j ⊆ level A κ.ord :=
    (G.proper E U hA H hκ hγ hL j.val.property).2.2.1
  have cover (x) (hx : x ∈ level A κ.ord) : ∃ j, x ∈ D j := by
    have eq := G.union E U hA H hκ hγ hL
    exact ZFSet.mem_iUnion.mp (show x ∈ ZFSet.iUnion D by rw [show ZFSet.iUnion D = _ from eq]; exact hx)
  have mono (j k : LimitIndex κ) (h : j ≤ k) : D j ⊆ D k :=
    Bank.limit_inclusion E.symbols H U E.sep_ok E.witness rfl
      (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le) (G.fixed E U hA)
      G.increasing G.tail G.ord G.cuts j.property h
  refine ⟨sub i, fun _ φ v => chain_elementary D sub cover mono ?_ i φ v⟩
  intro j k h n φ v
  exact Bank.limit_elementary E.symbols H U E.sep_ok E.witness rfl
    (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le) (G.fixed E U hA)
    G.increasing G.tail G.ord G.cuts j.property (show j.val.val ≤ k.val.val from h) φ v

end Generated

end
end IU.CardinalFoundation

namespace IU.CardinalFoundation.IndiscernibleTerms.Bank
open FirstOrder FirstOrder.Language Relative
open scoped Ordinal
universe u
noncomputable section
variable {L : Language.{u,u}} {X A : ZFSet.{u}} [L.Structure ↥X] {P : Type u}
  {B : Bank L X P} {s : L.Functions 2} {n m : ℕ}

private def firstNat (n : ℕ) : Fin n → (ω : Ordinal.{u}).ToType :=
  fun i => Ordinal.ToType.mk ⟨i.val, Ordinal.natCast_lt_omega0 i.val⟩

private theorem firstNat_strict (n : ℕ) : StrictMono (firstNat.{u} n) :=
  fun i j h => Ordinal.ToType.mk.strictMono
    (show (i.val : Ordinal.{u}) < (j.val : Ordinal.{u}) from Nat.cast_lt.mpr h)

theorem truth_at (U : B.Unary A) (hs : Separates X s) (hwit : HasWitnesses L X A)
    (φ : language.Formula (Fin m)) (t : Fin m → L.Term (Fin n ⊕ P))
    (f : Fin n → Index.{u}) (hf : StrictMono f) :
    B.truth A ⟨n, m, φ, t⟩ ↔
      @Formula.Realize language _ (structureOn A X) _ φ
        (fun i => (t i).realize (Sum.elim (B.point ∘ f) B.param)) :=
  (truth_iff U hs hwit φ t (firstNat.{u} n) (firstNat_strict n)).trans
    (realization_test U hs hwit φ t _ (firstNat_strict n) f hf)

theorem truth_negation (U : B.Unary A) (hs : Separates X s) (hwit : HasWitnesses L X A)
    (φ : language.Formula (Fin m)) (t : Fin m → L.Term (Fin n ⊕ P)) :
    B.truth A ⟨n, m, φ.not, t⟩ ↔ ¬B.truth A ⟨n, m, φ, t⟩ := by
  rw [truth_iff U hs hwit φ.not t _ (firstNat_strict.{u} n),
    truth_iff U hs hwit φ t _ (firstNat_strict.{u} n)]
  let := structureOn (U.predImage ω) (B.hull ω)
  exact Formula.realize_not

end
end IU.CardinalFoundation.IndiscernibleTerms.Bank

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms Mark Presentation
open scoped Ordinal Cardinal

universe u
noncomputable section

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A : ZFSet.{u}}
  {γ : Ordinal.{u}} {κ : Cardinal.{u}} {L : Language.{u,u}}

/-- External conclusions about the actual term structures. The numbering of
the test space is external. No internal sharp predicate is used here. -/
def HullConclusions [L.Structure ↥(level A κ.ord)] (E : SourceExpansion L (level A κ.ord) A level)
    (B : Bank L (level A κ.ord) (γ+1).ToType) (U : B.Unary A) : Prop :=
  Generated level B ∧
  (∀ a, U.predImage a = A) ∧
  (∀ a : Ordinal.{u}, WellFounded (B.Mem a)) ∧
  (∀ a, B.hull a = level A (height (B.hull a))) ∧
  (∀ a < κ.ord, B.hull a ∈ ZFSet.vonNeumann κ.ord ∧
    (∃! b, b < κ.ord ∧ B.hull a = level A b) ∧
    B.hull a ∈ level A κ.ord ∧ B.hull a ⊂ level A κ.ord) ∧
  (∀ (a : Ordinal.{u}) (t : Terms L (γ+1).ToType a) (i : a.ToType),
    (∀ j ∈ t.varFinsetLeft, j < i) → (B.atHull t).val.IsOrdinal →
      B.Mem a (Quotient.mk _ t) (B.generator i)) ∧
  (∀ (a : Ordinal.{u}) (t : Terms L (γ+1).ToType a) (k : a.ToType) (c : Index.{u})
    (f g : a.ToType → Index.{u}), StrictMonoOn f ↑t.varFinsetLeft →
    StrictMonoOn g ↑t.varFinsetLeft →
    (∀ j ∈ t.varFinsetLeft, j < k → f j = g j ∧ f j < c) →
    (∀ j ∈ t.varFinsetLeft, k ≤ j → c ≤ f j ∧ c ≤ g j) →
    (B.eval f t).val ∈ (B.point c).val → B.eval f t = B.eval g t) ∧
  (∀ a b, Order.IsSuccLimit a → ∀ (h : a ≤ b) (x : B.hull a),
    (B.hullMap E.sep_ok (Bank.inc h) x).val = x.val) ∧
  (∀ i : LimitIndex κ, Elementary A (B.hull i.val.val) A (level A κ.ord)) ∧
  ZFSet.iUnion (fun i : LimitIndex κ => B.hull i.val.val) = level A κ.ord ∧
  (∀ (n m : ℕ) (φ : language.Formula (Fin m)) (t : Fin m → L.Term (Fin n ⊕ (γ+1).ToType)),
    (B.truth A ⟨n, m, φ.not, t⟩ ↔ ¬B.truth A ⟨n, m, φ, t⟩) ∧
    (∀ f : Fin n → Index.{u}, StrictMono f →
      (B.truth A ⟨n, m, φ, t⟩ ↔
        @Formula.Realize language _ (structureOn A (level A κ.ord)) _ φ
          (fun i => (t i).realize (Sum.elim (B.point ∘ f) B.param)))) ∧
    (∀ (a : Ordinal.{u}) (p : Fin n → a.ToType), StrictMono p →
      (B.truth A ⟨n, m, φ, t⟩ ↔
        @Formula.Realize language _ (structureOn A (B.hull a)) _ φ (B.instanceAt p ∘ t)))) ∧
  (∃ δ < κ.ord, ∃ (code : Bank.Test L (γ+1).ToType ↪ δ.ToType) (S : ZFSet.{u}),
    S ∈ ZFSet.vonNeumann κ.ord ∧ S ⊆ δ.toZFSet ∧
    ∀ t, (code t : Ordinal).toZFSet ∈ S ↔ B.truth A t)

/-- A conditional set-level theorem. The only expansion hypotheses concern
the original structure on the genuine level at κ. -/
theorem IUActualIndiscernibleRelativeHulls (H : LevelObservation level)
    (hκ : κ.IsInaccessible) (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord)
    (hA : A ⊆ γ.toZFSet) (hγ : γ < κ.ord) [L.Structure ↥(level A κ.ord)]
    (E : SourceExpansion L (level A κ.ord) A level) (hL : #(Σ n, L.Functions n) < κ) :
    ∃ B : Bank L (level A κ.ord) (γ+1).ToType, ∃ U : B.Unary A, HullConclusions E B U := by
  obtain ⟨B, G, ⟨U⟩⟩ := generate_bank H hκ good hA hγ E
  have hP := Generated.small_names hκ hγ
  have ht := H.transitive A κ.ord
  have hp := G.fixed E U hA
  refine ⟨B, U, G, hp, IUActualIndiscernibleTermWellFounded B, ?_, ?_, ?_, ?_, ?_,
    G.elementary E U hA H hκ hγ hL, G.union E U hA H hκ hγ hL, ?_, B.truth_code A hκ hP hL⟩
  · exact fun a => H.recognize (B.hull_transitive a) (G.stages_exist E U hA H hκ a)
  · exact fun a ha => ⟨B.hull_mem_vonNeumann hκ hP hL ha, G.proper E U hA H hκ hγ hL ha⟩
  · exact fun _ => Bank.early_bound G.ord G.increasing H G.cuts U E.sep_ok E.witness ht
  · exact fun _ => Bank.remarkable G.increasing G.tail
  · exact fun _ _ => G.maps E U hA H hκ
  · intro n m φ t
    refine ⟨Bank.truth_negation U E.sep_ok E.witness φ t,
      Bank.truth_at U E.sep_ok E.witness φ t, ?_⟩
    intro a p h
    have e := Bank.truth_iff U E.sep_ok E.witness φ t p h
    rwa [hp a] at e

end
end IU.CardinalFoundation


namespace IU.CardinalFoundation.Relative

open FirstOrder FirstOrder.Language
universe u

/-- Put the last bound variable first, followed by the free variables and
the remaining bound variables in their original order. -/
theorem counterexample (A X : ZFSet.{u}) {m n : ℕ}
    (φ : language.BoundedFormula (Fin m) (n + 1)) :
    ∃ ψ : language.Formula (Fin ((m + n) + 1)),
      ∀ (v : Fin m → ↥X) (w : Fin n → ↥X) (x : X),
        @Formula.Realize language _ (structureOn A X) _ ψ (Fin.cons x (Fin.append v w)) ↔
        ¬@BoundedFormula.Realize language _ (structureOn A X) _ _ φ v (Fin.snoc w x) := by
  let := structureOn A X
  let f : Fin m ⊕ Fin (n + 1) → Fin ((m + n) + 1) :=
    Sum.elim (fun i => (i.castAdd n).succ)
      (Fin.snoc (α := fun _ => Fin ((m + n) + 1)) (fun j => (Fin.natAdd m j).succ) 0)
  refine ⟨(φ.toFormula.relabel f).not, fun v w x => ?_⟩
  let u : Fin ((m + n) + 1) → ↥X := Fin.cons x (Fin.append v w)
  have hv : (u ∘ f) ∘ Sum.inl = v := by
    funext i
    simp only [Function.comp_apply, f, Sum.elim_inl, u, Fin.cons_succ, Fin.append_left]
  have hw : (u ∘ f) ∘ Sum.inr = Fin.snoc w x := by
    funext j
    cases j using Fin.lastCases <;>
      simp only [Function.comp_apply, f, Sum.elim_inr, u, Fin.snoc_last, Fin.snoc_castSucc,
        Fin.cons_zero, Fin.cons_succ, Fin.append_right]
  rw [Formula.realize_not, Formula.realize_relabel, BoundedFormula.realize_toFormula, hv, hw]

/-- The output variable belongs to exactly one of the two inputs. -/
theorem symdiff (A X : ZFSet.{u}) :
    ∃ ψ : language.Formula (Fin 3), ∀ x y z : X,
      @Formula.Realize language _ (structureOn A X) _ ψ (Fin.cons z ![x,y]) ↔
        Xor (z.val ∈ x.val) (z.val ∈ y.val) := by
  let := structureOn A X
  let p (i : Fin 3) : language.Formula (Fin 3) :=
    Relations.formula₂ (L := language) Rel.mem (.var 0) (.var i)
  refine ⟨((p 1).iff (p 2)).not, fun x y z => ?_⟩
  simp only [p, Formula.realize_not, Formula.realize_iff, Formula.realize_rel₂, xor_iff_not_iff]
  rfl

end IU.CardinalFoundation.Relative

namespace IU.CardinalFoundation.Relative

open FirstOrder FirstOrder.Language

universe u
noncomputable section

/-- A parameter-free formula for the strict comparison of a well-order of X. -/
def DefinableOrder (A X : ZFSet.{u}) : Prop :=
  ∃ (r : ↥X → ↥X → Prop) (_ : IsWellOrder ↥X r) (θ : language.Formula (Fin 2)),
    ∀ x y : X, @Formula.Realize language ↥X (structureOn A X) _ θ ![x, y] ↔ r x y

namespace DefinableOrder

variable {n : ℕ} {M : Type*}

/-- Replace the first argument by a fresh variable, keeping the parameters. -/
private def fresh : Fin (n + 1) → Fin (n + 1) ⊕ Fin 1 :=
  Fin.cons (.inr 0) fun i => .inl i.succ

private theorem fresh_val (x : M) (v : Fin n → M) (w : Fin 1 → M) :
    Sum.elim (Fin.cons x v) w ∘ fresh = Fin.cons (w 0) v := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp only [fresh, Function.comp_apply, Fin.cons_succ, Sum.elim_inl]

private theorem pair_val (x : M) (v : Fin n → M) (w : Fin 1 → M) :
    Sum.elim (Fin.cons x v) w ∘ ![.inr 0, .inl 0] = ![w 0, x] := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rw [Fin.eq_zero j]; rfl

/-- If there are no witnesses, every element is eligible. -/
private def eligible (φ : language.Formula (Fin (n + 1))) : language.Formula (Fin (n + 1)) :=
  ((φ.relabel fresh).iExs (Fin 1)).imp φ

variable [language.Structure M]

private theorem realize_eligible (φ : language.Formula (Fin (n + 1))) (x : M) (v : Fin n → M) :
    (eligible φ).Realize (Fin.cons x v) ↔
      ((∃ z : M, φ.Realize (Fin.cons z v)) → φ.Realize (Fin.cons x v)) := by
  simp only [eligible, Formula.realize_imp, Formula.realize_iExs, Formula.realize_relabel,
    fresh_val]
  exact imp_congr ⟨fun ⟨w, h⟩ => ⟨w 0, h⟩, fun ⟨z, h⟩ => ⟨fun _ => z, h⟩⟩ Iff.rfl

private def least (θ : language.Formula (Fin 2)) (p : language.Formula (Fin (n + 1))) :
    language.Formula (Fin (n + 1)) :=
  p ⊓ ((p.relabel fresh).imp (θ.relabel ![.inr 0, .inl 0]).not).iAlls (Fin 1)

private theorem realize_least (θ : language.Formula (Fin 2)) (r : M → M → Prop)
    (hr : ∀ x y, θ.Realize ![x, y] ↔ r x y) (p : language.Formula (Fin (n + 1)))
    (x : M) (v : Fin n → M) :
    (least θ p).Realize (Fin.cons x v) ↔
      p.Realize (Fin.cons x v) ∧ ∀ z : M, p.Realize (Fin.cons z v) → ¬r z x := by
  simp only [least, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_not, Formula.realize_relabel, fresh_val, pair_val, hr]
  exact and_congr_right' ⟨fun h z => h (fun _ => z), fun h w => h (w 0)⟩

/-- One formula uniformly selects the least witness, using the least element
of the domain as its value when the fiber is empty. -/
theorem select {A X : ZFSet.{u}} (h : DefinableOrder A X) (hne : X.Nonempty) {n : ℕ}
    (φ : language.Formula (Fin (n + 1))) :
    ∃ ψ : language.Formula (Fin (n + 1)), ∀ v : Fin n → ↥X, ∃ y : X,
      (∀ z : X, @Formula.Realize language _ (structureOn A X) _ ψ (Fin.cons z v) ↔ z = y) ∧
      ((∃ z : X, @Formula.Realize language _ (structureOn A X) _ φ (Fin.cons z v)) →
        @Formula.Realize language _ (structureOn A X) _ φ (Fin.cons y v)) := by
  let := structureOn A X
  obtain ⟨r, hw, θ, hr⟩ := h
  refine ⟨least θ (eligible φ), fun v => ?_⟩
  let C : Set ↥X := {z | (eligible φ).Realize (Fin.cons z v)}
  have hc : C.Nonempty := by
    by_cases hex : ∃ z : X, φ.Realize (Fin.cons z v)
    · obtain ⟨z, hz⟩ := hex
      exact ⟨z, (realize_eligible φ z v).mpr fun _ => hz⟩
    · obtain ⟨x, hx⟩ := hne
      exact ⟨⟨x, hx⟩, (realize_eligible φ _ v).mpr fun h' => (hex h').elim⟩
  obtain ⟨y, hy, hmin⟩ := hw.wf.has_min C hc
  refine ⟨y, fun z => ?_, (realize_eligible φ y v).mp hy⟩
  rw [realize_least θ r hr]
  constructor
  · rintro ⟨hz, hleast⟩
    exact hw.toTrichotomous.trichotomous z y (hmin z hz) (hleast y hy)
  · rintro rfl
    exact ⟨hy, hmin⟩

end DefinableOrder
end
end IU.CardinalFoundation.Relative

namespace IU.CardinalFoundation.Relative

open FirstOrder FirstOrder.Language

universe u
noncomputable section

/-- A formula for the graph of the given levels, evaluated only at ordinal indices. -/
def LevelGraph (level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}) (A X : ZFSet.{u}) : Prop :=
  ∃ φ : language.Formula (Fin 2), ∀ x : X, x.val.IsOrdinal → ∀ y : X,
    @Formula.Realize language _ (structureOn A X) _ φ ![y, x] ↔ y.val = level A x.val.rank

namespace LevelGraph

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A X : ZFSet.{u}} {κ : Ordinal.{u}}

private theorem comp_pair {M N : Type*} (f : M → N) (a b : M) :
    f ∘ ![a, b] = ![f a, f b] := by
  apply funext
  rw [Fin.forall_fin_two]
  exact ⟨rfl, rfl⟩

private def memVar (i j : Fin 2 ⊕ Fin 1) : language.Formula (Fin 2 ⊕ Fin 1) :=
  Relations.formula₂ (L := language) Rel.mem (.var i) (.var j)

/-- For the pair (x,y), some stage given by the graph at x contains y. -/
private def atStage (φ : language.Formula (Fin 2)) : language.Formula (Fin 2) :=
  (φ.relabel ![.inr 0, .inl 0] ⊓ memVar (.inl 1) (.inr 0)).iExs (Fin 1)

/-- The ordinal x works, but no member of x works. -/
private def firstStage (φ : language.Formula (Fin 2)) : language.Formula (Fin 2) :=
  ordinalFormula.relabel (fun _ => 0) ⊓ (atStage φ ⊓
    ((memVar (.inr 0) (.inl 0)).imp
      ((atStage φ).relabel ![.inr 0, .inl 1]).not).iAlls (Fin 1))

private theorem read_first (ht : X.IsTransitive) (hin : ∀ x : X, level A x.val.rank ∈ X)
    (φ : language.Formula (Fin 2)) (hφ : ∀ x : X, x.val.IsOrdinal → ∀ y : X,
      @Formula.Realize language _ (structureOn A X) _ φ ![y, x] ↔ y.val = level A x.val.rank)
    (x y : X) :
    @Formula.Realize language _ (structureOn A X) _ (firstStage φ) ![x, y] ↔
      x.val.IsOrdinal ∧ y.val ∈ level A x.val.rank ∧
      ∀ z : X, z.val ∈ x.val → y.val ∉ level A z.val.rank := by
  let := structureOn A X
  have read (z : X) (hz : z.val.IsOrdinal) :
      (atStage φ).Realize ![z, y] ↔ y.val ∈ level A z.val.rank := by
    simp only [atStage, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
      comp_pair, memVar, Formula.realize_rel₂]
    change (∃ v : Fin 1 → ↥X, φ.Realize ![v 0, z] ∧ y.val ∈ (v 0).val) ↔ _
    constructor
    · rintro ⟨v, hv, hy⟩
      exact (hφ z hz (v 0)).mp hv ▸ hy
    · exact fun hy => ⟨fun _ => ⟨_, hin z⟩, (hφ z hz _).mpr rfl, hy⟩
  have h0 : ![x, y] ∘ (fun _ : Fin 1 => (0 : Fin 2)) = Fin.cons x Fin.elim0 := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  simp only [firstStage, Formula.realize_inf, Formula.realize_relabel, h0,
    realize_ordinalFormula A X ht, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_not, comp_pair, memVar, Formula.realize_rel₂]
  change (x.val.IsOrdinal ∧ (atStage φ).Realize ![x, y] ∧
    ∀ v : Fin 1 → ↥X, (v 0).val ∈ x.val → ¬(atStage φ).Realize ![v 0, y]) ↔ _
  refine and_congr_right fun hx => and_congr (read x hx) ?_
  exact ⟨fun h z hz hy => h (fun _ => z) hz ((read z (hx.mem hz)).mpr hy),
    fun h v hv hy => h (v 0) hv ((read (v 0) (hx.mem hv)).mp hy)⟩

theorem first (hg : LevelGraph level A X) (H : LevelObservation level)
    (hl : Order.IsSuccLimit κ) (hX : X = level A κ) :
    ∃ ψ : language.Formula (Fin 2), ∀ y : X, ∃ δ : Ordinal.{u},
      IsLeast {o | y.val ∈ level A o} δ ∧ δ.toZFSet ∈ X ∧ ∀ x : X,
      @Formula.Realize language _ (structureOn A X) _ ψ ![x, y] ↔ x.val = δ.toZFSet := by
  obtain ⟨φ, hφ⟩ := hg
  have ht : X.IsTransitive := hX.symm ▸ H.transitive A κ
  have stage (z : ZFSet.{u}) : z ∈ X ↔ z ∈ level A κ := by rw [hX]
  have hin (x : X) : level A x.val.rank ∈ X := by
    have hr := ZFSet.rank_lt_of_mem ((stage x.val).mp x.property)
    rw [H.rank_eq] at hr
    exact (stage _).mpr (H.mem_of_lt A hr)
  refine ⟨firstStage φ, fun y => ?_⟩
  obtain ⟨b, hb, hy⟩ := (H.limit_iff A hl y.val).mp ((stage _).mp y.property)
  let T := {o | y.val ∈ level A o}
  obtain ⟨δ, hδ, hmin⟩ := (wellFounded_lt (α := Ordinal.{u})).has_min T ⟨b, hy⟩
  have hm : IsLeast T δ := ⟨hδ, fun j hj => le_of_not_gt (hmin j hj)⟩
  have hd : δ.toZFSet ∈ X := by
    rw [hX, H.toZFSet_mem_iff]
    exact lt_of_le_of_lt (hm.2 (show b ∈ T from hy)) hb
  refine ⟨δ, hm, hd, fun x => ?_⟩
  rw [read_first ht hin φ hφ]
  constructor
  · rintro ⟨hx, hyx, hprev⟩
    have hle : x.val.rank ≤ δ := by
      apply le_of_not_gt
      intro hlt
      have hx' : δ.toZFSet ∈ x.val := by
        rw [← hx.toZFSet_rank_eq, Ordinal.toZFSet_mem_toZFSet_iff]
        exact hlt
      have hp := hprev ⟨δ.toZFSet, hd⟩ hx'
      exact hp (by simpa only [Ordinal.rank_toZFSet] using (show y.val ∈ level A δ from hδ))
    exact hx.toZFSet_rank_eq.symm.trans (congrArg Ordinal.toZFSet (hle.antisymm (hm.2 hyx)))
  · intro hx
    rw [hx, Ordinal.rank_toZFSet]
    refine ⟨ZFSet.isOrdinal_toZFSet δ, hδ, ?_⟩
    intro z hz
    have lt := ZFSet.rank_lt_of_mem hz
    rw [Ordinal.rank_toZFSet] at lt
    exact fun hyz => hmin z.val.rank hyz lt

end LevelGraph
end
end IU.CardinalFoundation.Relative

namespace IU.CardinalFoundation.Relative

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure IndiscernibleTerms
open scoped Ordinal Cardinal
universe u
noncomputable section

/-- The index of a Skolem symbol is the formula whose first slot is filled. -/
abbrev skolemLanguage : Language.{u,u} where
  Functions n := ULift.{u} (language.Formula (Fin (n+1)))
  Relations n := ULift.{u} (Rel n)

theorem small_skolemLanguage {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    #(Σ n, skolemLanguage.{u}.Functions n) < κ := by
  let := Bank.countable_symbols
  exact Cardinal.mk_le_aleph0.trans_lt hκ.aleph0_lt

variable {A X : ZFSet.{u}} {n : ℕ}
  {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {κ : Ordinal.{u}}

/-- A family of choices made on the original domain. -/
structure Selectors (A X : ZFSet.{u}) where
  pick : ∀ {n : ℕ}, language.Formula (Fin (n+1)) → (Fin n → ↥X) → ↥X
  graph : ∀ {n} (φ : language.Formula (Fin (n+1))), ∃ ψ : language.Formula (Fin (n+1)),
    ∀ (v : Fin n → ↥X) (z : X),
      @Formula.Realize language _ (structureOn A X) _ ψ (Fin.cons z v) ↔ z = pick φ v
  spec : ∀ {n} (φ : language.Formula (Fin (n+1))) (v : Fin n → ↥X),
    (∃ z : X, @Formula.Realize language _ (structureOn A X) _ φ (Fin.cons z v)) →
      @Formula.Realize language _ (structureOn A X) _ φ (Fin.cons (pick φ v) v)

namespace Selectors

variable (F : Selectors A X)

@[instance_reducible] def interpret : skolemLanguage.{u}.Structure ↥X where
  funMap := fun {_} k v => F.pick k.down v
  RelMap := fun {_} r v => match r.down with
    | Rel.mem => (v 0).val ∈ (v 1).val
    | Rel.pred => (v 0).val ∈ A

theorem graphs :
    @FunctionGraphs skolemLanguage X A F.interpret :=
  fun k => F.graph k.down

private theorem difference (ht : X.IsTransitive) (x y : X) (h : x ≠ y) :
    ∃ z : X, Xor (z.val ∈ x.val) (z.val ∈ y.val) := by
  by_contra hn
  apply h
  apply Subtype.ext
  apply ZFSet.ext
  intro z
  exact ⟨fun hx => by
    by_contra hy
    exact hn ⟨⟨z, ht.mem_trans hx x.property⟩, .inl ⟨hx, hy⟩⟩,
    fun hy => by
      by_contra hx
      exact hn ⟨⟨z, ht.mem_trans hy y.property⟩, .inr ⟨hy, hx⟩⟩⟩

theorem separation (ht : X.IsTransitive) :
    ∃ s : skolemLanguage.{u}.Functions 2, @Separates _ X F.interpret s := by
  obtain ⟨φ, hp⟩ := symdiff A X
  refine ⟨⟨φ⟩, ?_⟩
  intro x y h
  obtain ⟨z, hz⟩ := difference ht x y h
  exact (hp x y _).mp (F.spec φ ![x,y] ⟨z, (hp x y z).mpr hz⟩)

theorem witnesses : @HasWitnesses skolemLanguage X A F.interpret := by
  intro m n φ
  obtain ⟨ψ, hψ⟩ := counterexample A X φ
  refine ⟨⟨ψ⟩, ?_⟩
  intro v w h x
  by_contra hx
  exact (hψ v w _).mp (F.spec ψ (Fin.append v w) ⟨x, (hψ v w x).mpr hx⟩) h

private theorem pair_cons (y x : X) :
    Fin.cons (α := fun _ => ↥X) y (fun _ : Fin 1 => x) = ![y,x] := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rw [Fin.eq_zero i]; rfl

theorem exists_of_order (o : DefinableOrder A X) (hne : X.Nonempty) :
    Nonempty (Selectors A X) := by
  let Y {n} (φ : language.Formula (Fin (n+1))) (v : Fin n → ↥X) :=
    ((o.select hne φ).choose_spec v).choose
  refine ⟨⟨Y, ?_, ?_⟩⟩
  · intro n φ
    exact ⟨(o.select hne φ).choose, fun v => ((o.select hne φ).choose_spec v).choose_spec.1⟩
  · intro n φ v
    exact ((o.select hne φ).choose_spec v).choose_spec.2

private theorem select_pair (φ : language.Formula (Fin 2)) (x y : X)
    (hy : @Formula.Realize language _ (structureOn A X) _ φ ![y,x]) :
    @Formula.Realize language _ (structureOn A X) _ φ ![F.pick φ (fun _ => x),x] := by
  rw [← pair_cons]
  exact F.spec φ _ ⟨y, by rwa [pair_cons]⟩

theorem stage_symbols (H : LevelObservation level) (hl : Order.IsSuccLimit κ)
    (hX : X = level A κ) (hg : LevelGraph level A X) :
    Nonempty (@Bank.StageSymbols skolemLanguage X A F.interpret level) := by
  let := F.interpret
  obtain ⟨ψ, hψ⟩ := hg.first H hl hX
  obtain ⟨φ, hφ⟩ := hg
  refine ⟨⟨⟨φ⟩, ⟨ψ⟩, ?_, ?_⟩⟩
  · intro x ho
    have lt := ZFSet.rank_lt_of_mem x.property
    rw [(congrArg ZFSet.rank hX).trans (H.rank_eq A κ)] at lt
    have hm : level A x.val.rank ∈ X :=
      Eq.mpr (congrArg (fun z => level A x.val.rank ∈ z) hX) (H.mem_of_lt A lt)
    exact (hφ x ho _).mp (F.select_pair φ x ⟨_, hm⟩ ((hφ x ho _).mpr rfl))
  · intro y
    obtain ⟨δ, hδ, hm, eq⟩ := hψ y
    exact ⟨δ, (eq _).mp (F.select_pair ψ y ⟨_, hm⟩ ((eq _).mpr rfl)), hδ⟩

theorem expand (H : LevelObservation level) (hl : Order.IsSuccLimit κ)
    (hX : X = level A κ) (hg : LevelGraph level A X) :
    Nonempty (@SourceExpansion skolemLanguage X A F.interpret level) := by
  let := F.interpret
  obtain ⟨s, hs⟩ := F.separation (hX.symm ▸ H.transitive A κ)
  obtain ⟨C⟩ := F.stage_symbols H hl hX hg
  exact ⟨⟨⟨Rel.mem⟩, ⟨Rel.pred⟩, s, fun _ _ => Iff.rfl, fun _ => Iff.rfl,
    hs, F.graphs, F.witnesses, C⟩⟩

end Selectors
end
end IU.CardinalFoundation.Relative

namespace IU.CardinalFoundation

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms Mark Presentation
open scoped Ordinal Cardinal

universe u
noncomputable section

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A : ZFSet.{u}}
  {γ : Ordinal.{u}} {κ : Cardinal.{u}} {L : Language.{u,u}}

/-- One external ordinal presentation for every set. The early points
are obtained directly from goodness. Two ordinary formula definitions
in the original structure suffice for the rest of the hull construction. -/
theorem IUActualIndiscernibleCodedHulls (H : LevelObservation level)
    (hκ : κ.IsInaccessible) (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord)
    {x : ZFSet.{u}} (hx : x ∈ ZFSet.vonNeumann κ.ord) :
    ∃ T ∈ ZFSet.vonNeumann κ.ord, T.IsTransitive ∧ x ∈ T ∧
      (∀ S : ZFSet.{u}, S.IsTransitive → x ∈ S → T ⊆ S) ∧
      ∃ γ : Ordinal.{u}, γ < κ.ord ∧ γ = T.card.ord ∧
        ∃ (e : γ.ToType ≃ ↥T) (r : γ.ToType) (D : γ.ToType → γ.ToType → Prop),
          (e r).val = x ∧ (∀ i j, D i j ↔ (e i).val ∈ (e j).val) ∧
          WellFounded D ∧ (∀ i j, (∀ k, D k i ↔ D k j) → i = j) ∧
          ∃ (A : ZFSet.{u}) (δ : Ordinal.{u}), A = ordinalTrack D r ∧
            δ = tag (γ * γ) γ ∧ δ < κ.ord ∧ A ⊆ δ.toZFSet ∧ A ∈ ZFSet.vonNeumann κ.ord ∧
            (∀ i j, (pairIndex i j).toZFSet ∈ A ↔ D i j) ∧
            (∀ i : γ.ToType, (tag (γ * γ) i).toZFSet ∈ A ↔ i = r) ∧
            (∃ p, EarlyPoints level A δ κ.ord p) ∧
            (LevelGraph level A (level A κ.ord) → DefinableOrder A (level A κ.ord) →
              ∃ F : Selectors A (level A κ.ord), let := F.interpret
              ∃ (E : SourceExpansion skolemLanguage (level A κ.ord) A level)
                (B : Bank skolemLanguage (level A κ.ord) (δ+1).ToType) (U : B.Unary A),
                HullConclusions E B U ∧
                (∀ a i j, (pairIndex i j).toZFSet ∈ U.predImage a ↔ (e i).val ∈ (e j).val) ∧
                (∀ a (i : γ.ToType), (tag (γ * γ) i).toZFSet ∈ U.predImage a ↔ i = r)) := by
  obtain ⟨T, hT, ht, hm, hl, γ, hg, hw, e, r, D, hr, hd, wf, ext, hb, hs, hv, he, hp⟩ :=
    bounded_ordinalTrack hκ hx
  refine ⟨T, hT, ht, hm, hl, γ, hg, hw, e, r, D, hr, hd, wf, ext, _, _, rfl, rfl,
    hb, hs, hv, he, hp, H.early_points good hs hb, ?_⟩
  intro hgraph horder
  have hlim := Cardinal.isSuccLimit_ord hκ.aleph0_lt.le
  have hne := ZFSet.nonempty_of_mem ((H.toZFSet_mem_iff (ordinalTrack D r)).mpr hb)
  obtain ⟨F⟩ := Selectors.exists_of_order horder hne
  let := F.interpret
  obtain ⟨E⟩ := F.expand H hlim rfl hgraph
  obtain ⟨B, U, laws⟩ :=
    IUActualIndiscernibleRelativeHulls H hκ good hs hb E (small_skolemLanguage hκ)
  refine ⟨F, E, B, U, laws, ?_, ?_⟩
  · intro a i j
    rw [laws.2.1 a, he, hd]
  · intro a i
    rw [laws.2.1 a, hp]

end
end IU.CardinalFoundation

