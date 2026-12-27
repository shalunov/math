import IUActualRelativePredicateClass

/-!
# Interpreting the decoded relative language at one elementary cut

The two unary tests bind their own witnesses. Translating a formula does
not add free parameters. The outer language is interpreted on each of
the original carriers, including the cut with its restricted predicate.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal
open FirstOrder FirstOrder.Language Mark
universe u v
attribute [local instance] structureOnX

/-- Bind the entire decoded tuple and test membership in its fifth entry. -/
def decodedPredicateFor : language.Formula (Fin 1) :=
  let mem : language.Formula (Fin 1 ⊕ Fin 5) :=
    Relations.formula₂ Rel.mem (.var (.inl 0)) (.var (.inr 4))
  (twoTracksFormula.{u}.relabel Sum.inr ⊓ mem).iExs (Fin 5)

theorem realize_decodedPredicateFor (B X : ZFSet.{u}) (x : X) :
    letI := structureOn B X
    decodedPredicateFor.{u}.Realize ![x] ↔
      ∃ t : Fin 5 → ↥X, twoTracksFormula.{u}.Realize t ∧ x.val ∈ (t 4).val := by
  let := structureOn B X
  rw [decodedPredicateFor, Formula.realize_iExs]
  refine exists_congr fun t => ?_
  rw [Formula.realize_inf, Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_rel₂]
  rfl

theorem World.decodedPredicateFor_iff (W : World.{u}) {d γ : Ordinal.{u}} {A : ZFSet.{u}}
    (E : d.ToType → d.ToType → Prop) (r : d.ToType)
    (hA : A ⊆ γ.toZFSet) (hB : W.A = TwoTracks.pack E r γ A) (x : W.X) :
    decodedPredicateFor.{u}.Realize ![x] ↔ x.val ∈ A := by
  rw [realize_decodedPredicateFor W.A W.X]
  obtain ⟨t, ht, uniq⟩ := W.unique_twoTracks E r hA hB
  have h := ((W.twoTracksFormula_iff E r hA hB t).mp ht).2.2.2.2
  constructor
  · rintro ⟨w, hw, hx⟩
    rwa [uniq w hw, h] at hx
  · intro hx
    exact ⟨t, ht, by rwa [h]⟩

namespace Interpretation

variable {α : Type v} {k : ℕ}

/-- There are no function symbols. In particular every argument of the
predicate is a single variable, possibly a bound level. -/
def slot : language.Term α → α
  | .var j => j
  | .func f _ => Empty.elim f

theorem realize_slot {M : Type*} [language.Structure M] (t : language.Term α) (w : α → M) :
    t.realize w = w (slot t) := by
  cases t with
  | var j => rfl
  | func f _ => exact Empty.elim f

/-- Reopen the last level as one fresh variable. Earlier levels keep
their indices in the old context. -/
def openLast : α ⊕ Fin (k+1) → (α ⊕ Fin k) ⊕ Fin 1 :=
  Sum.elim (fun j => .inl (.inl j))
    (Fin.lastCases (.inr 0) fun i => .inl (.inr i))

theorem openLast_env {M : Type*} (w : α → M) (s : Fin k → M) (t : Fin 1 → M) :
    Sum.elim (Sum.elim w s) t ∘ openLast =
      Sum.elim w (Fin.snoc s (t 0)) := by
  funext j
  cases j with
  | inl j => rfl
  | inr j =>
    cases j using Fin.lastCases with
    | last => simp [openLast]
    | cast j => simp [openLast]

/-- Guard the new variable by the very same decoded domain formula. -/
def bindLast (ψ : language.Formula (α ⊕ Fin (k+1))) : language.Formula (α ⊕ Fin k) :=
  ((decodedClassFor.{u}.relabel (Sum.inr : Fin 1 → (α ⊕ Fin k) ⊕ Fin 1)).imp
    (ψ.relabel openLast)).iAlls (Fin 1)

/-- The witness correspondence uses a singleton tuple in both directions,
including when no element satisfies the guard. -/
theorem realize_bindLast {M : Type*} [language.Structure M]
    (ψ : language.Formula (α ⊕ Fin (k+1))) (w : α → M) (s : Fin k → M) :
    (bindLast.{u} ψ).Realize (Sum.elim w s) ↔
      ∀ x : M, decodedClassFor.{u}.Realize ![x] → ψ.Realize (Sum.elim w (Fin.snoc s x)) := by
  rw [bindLast, Formula.realize_iAlls]
  have step (t : Fin 1 → M) : t = ![t 0] := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  simp only [Formula.realize_imp, Formula.realize_relabel, Sum.elim_comp_inr, openLast_env]
  constructor
  · intro h x hx
    exact h ![x] hx
  · intro h t ht
    exact h (t 0) (by rwa [← step t])

/-- Expose the current bound levels in the free context during recursion. -/
def translateBounded :
    ∀ {k : ℕ}, language.BoundedFormula α k → language.Formula (α ⊕ Fin k)
  | _, .falsum => ⊥
  | _, .equal s t => s.equal t
  | _, .rel Rel.mem ts => Relations.formula₂ Rel.mem (ts 0) (ts 1)
  | _, .rel Rel.pred ts => decodedPredicateFor.{u}.relabel ![slot (ts 0)]
  | _, .imp φ ψ => (translateBounded φ).imp (translateBounded ψ)
  | _, .all φ => bindLast.{u} (translateBounded φ)

/-- At depth zero there is no bound level left, even for a sentence. -/
def translate (φ : language.Formula α) : language.Formula α :=
  (translateBounded.{u} φ).relabel (Sum.elim id Fin.elim0)

variable {B X A D : ZFSet.{u}}

theorem included_term (B A : ZFSet.{u}) (h : D ⊆ X)
    (w : α → ↥D) (s : Fin k → ↥D) (t : language.Term (α ⊕ Fin k)) :
    letI := structureOn B X
    letI := structureOn A D
    (t.realize (Sum.elim (inclusion h ∘ w) (inclusion h ∘ s))).val =
      (t.realize (Sum.elim w s)).val := by
  let := structureOn B X
  let := structureOn A D
  rw [realize_slot, realize_slot]
  cases slot t <;> rfl

/-- The two tests are fixed syntax. Their readbacks and the literal inclusion
are the only information used about the two carriers. -/
theorem realize_translateBounded (h : D ⊆ X)
    (dom : ∀ x : X, @Formula.Realize language _ (structureOn B X) _
      decodedClassFor.{u} ![x] ↔ x.val ∈ D)
    (pred : ∀ x : X, @Formula.Realize language _ (structureOn B X) _
      decodedPredicateFor.{u} ![x] ↔ x.val ∈ A)
    (φ : language.BoundedFormula α k) (w : α → ↥D) (s : Fin k → ↥D) :
    @Formula.Realize language _ (structureOn B X) _ (translateBounded.{u} φ)
      (Sum.elim (inclusion h ∘ w) (inclusion h ∘ s)) ↔
      @BoundedFormula.Realize language _ (structureOn A D) _ _ φ w s := by
  let := structureOn B X
  let := structureOn A D
  induction φ with
  | falsum => exact Iff.rfl
  | equal t r =>
    rw [translateBounded, Formula.realize_equal]
    simp only [BoundedFormula.Realize, Subtype.ext_iff, included_term B A h w s]
  | rel R ts =>
    cases R with
    | mem =>
      rw [translateBounded, Formula.realize_rel₂]
      change ((ts 0).realize (Sum.elim (inclusion h ∘ w) (inclusion h ∘ s))).val ∈
        ((ts 1).realize (Sum.elim (inclusion h ∘ w) (inclusion h ∘ s))).val ↔
        ((ts 0).realize (Sum.elim w s)).val ∈ ((ts 1).realize (Sum.elim w s)).val
      rw [included_term B A h w s, included_term B A h w s]
    | pred =>
      rw [translateBounded, Formula.realize_relabel, map_one, pred,
        ← realize_slot (ts 0) (Sum.elim (inclusion h ∘ w) (inclusion h ∘ s)),
        included_term B A h w s]
      exact Iff.rfl
  | imp _ _ left right => exact imp_congr (left s) (right s)
  | @all k φ ih =>
    rw [translateBounded, realize_bindLast, BoundedFormula.realize_all]
    have step (y : D) :
        (translateBounded.{u} φ).Realize
          (Sum.elim (inclusion h ∘ w) (Fin.snoc (inclusion h ∘ s) (inclusion h y))) ↔
        φ.Realize w (Fin.snoc s y) := by
      have env : Fin.snoc (inclusion h ∘ s) (inclusion h y) =
          inclusion h ∘ Fin.snoc s y := by
        funext j
        cases j using Fin.lastCases <;> simp
      rw [env]
      exact ih (Fin.snoc s y)
    constructor
    · intro f y
      exact (step y).mp (f (inclusion h y) ((dom _).mpr y.property))
    · intro f x hx
      let y : D := ⟨x.val, (dom x).mp hx⟩
      exact (step y).mpr (f y)

/-- The translation has the original free variables, in the original order. -/
theorem realize_translate (h : D ⊆ X)
    (dom : ∀ x : X, @Formula.Realize language _ (structureOn B X) _
      decodedClassFor.{u} ![x] ↔ x.val ∈ D)
    (pred : ∀ x : X, @Formula.Realize language _ (structureOn B X) _
      decodedPredicateFor.{u} ![x] ↔ x.val ∈ A)
    (φ : language.Formula α) (w : α → ↥D) :
    @Formula.Realize language _ (structureOn B X) _ (translate.{u} φ) (inclusion h ∘ w) ↔
      @Formula.Realize language _ (structureOn A D) _ φ w := by
  let := structureOn B X
  have env : (inclusion h ∘ w) ∘ (Sum.elim id Fin.elim0 : α ⊕ Fin 0 → α) =
      Sum.elim (inclusion h ∘ w) (inclusion h ∘ (default : Fin 0 → ↥D)) := by
    funext j
    cases j with
    | inl => rfl
    | inr i => exact Fin.elim0 i
  rw [translate, Formula.realize_relabel, env]
  exact realize_translateBounded h dom pred φ w default

end Interpretation

namespace World

variable (W : World.{u}) {i d γ : Ordinal.{u}} {A : ZFSet.{u}}
local notation "C" => W.A ∩ i.toZFSet
local notation "Y" => W.level (W.A ∩ i.toZFSet) i

/-- The reflected tuple provides the predicate at the cut even though the
lower interpretation of the original predicate is only its restriction. -/
theorem decodedPredicateFor_cut (hi : i < W.κ.ord) (e : Elementary C Y W.A W.X)
    (E : d.ToType → d.ToType → Prop) (r : d.ToType)
    (hA : A ⊆ γ.toZFSet) (hB : W.A = TwoTracks.pack E r γ A) (x : Y) :
    @Formula.Realize language _ (structureOn C Y) _ decodedPredicateFor.{u} ![x] ↔
      x.val ∈ A := by
  let := structureOn C Y
  obtain ⟨_, _, _, _, ⟨w, hw, _⟩, read, _⟩ := W.decodedClassFor_cut hi e E r hA hB
  rw [realize_decodedPredicateFor C Y]
  constructor
  · rintro ⟨t, ht, hx⟩
    rwa [read t ht] at hx
  · intro hx
    exact ⟨w, hw, by rwa [read w hw]⟩

/-- The same syntactic map realizes the two interpretations. The two
inclusions are obtained from the bounded class result. Neither relative
domain has to be an element of the corresponding outer domain. -/
theorem realize_at_cut (hi : i < W.κ.ord) (e : Elementary C Y W.A W.X)
    (E : d.ToType → d.ToType → Prop) (r : d.ToType)
    (hA : A ⊆ γ.toZFSet) (hB : W.A = TwoTracks.pack E r γ A) :
    ∃ (lo : W.level A i ⊆ Y) (up : W.level A W.κ.ord ⊆ W.X),
      (∀ {α : Type v} (φ : language.Formula α) (w : α → ↥(W.level A i)),
        @Formula.Realize language _ (structureOn C Y) _ (Interpretation.translate.{u} φ)
          (inclusion lo ∘ w) ↔
        @Formula.Realize language _ (structureOn A (W.level A i)) _ φ w) ∧
      (∀ {α : Type v} (φ : language.Formula α) (w : α → ↥(W.level A W.κ.ord)),
        (Interpretation.translate.{u} φ).Realize (inclusion up ∘ w) ↔
        @Formula.Realize language _ (structureOn A (W.level A W.κ.ord)) _ φ w) := by
  obtain ⟨_, _, _, _, _, _, _, lo, up, ud, ld, _⟩ := W.decodedClassFor_cut hi e E r hA hB
  exact ⟨lo, up,
    fun φ w => Interpretation.realize_translate lo ld
      (W.decodedPredicateFor_cut hi e E r hA hB) φ w,
    fun φ w => Interpretation.realize_translate up ud
      (W.decodedPredicateFor_iff E r hA hB) φ w⟩

/-- Elementarity of the single interpreted cut. Both paths from the
lower relative carrier into W.X preserve the underlying set literally. -/
theorem interpretedCut (hi : i < W.κ.ord)
    (e : Elementary (W.A ∩ i.toZFSet) (W.level (W.A ∩ i.toZFSet) i) W.A W.X)
    (E : d.ToType → d.ToType → Prop) (r : d.ToType)
    (hA : A ⊆ γ.toZFSet) (hB : W.A = TwoTracks.pack E r γ A) :
    Elementary A (W.level A i) A (W.level A W.κ.ord) := by
  obtain ⟨lo, up, lower, upper⟩ := World.realize_at_cut.{u,0} W hi e E r hA hB
  have sub : W.level A i ⊆ W.level A W.κ.ord := W.H.monotone A hi.le
  refine ⟨sub, ?_⟩
  intro n φ w
  have path : inclusion up ∘ (inclusion sub ∘ w) = inclusion e.choose ∘ (inclusion lo ∘ w) :=
    rfl
  have outer := e.choose_spec (Interpretation.translate.{u} φ) (inclusion lo ∘ w)
  rw [← path] at outer
  exact (upper φ (inclusion sub ∘ w)).symm.trans (outer.trans (lower φ w))

end World
end IU.CardinalFoundation.Relative.Internal
