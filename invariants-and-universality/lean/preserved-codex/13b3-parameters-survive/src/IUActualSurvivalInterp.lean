import IUActualSurvivalClass
import IUActualSurvivalTail

/-! Reading the true relative hierarchy of an evaluated arbitrary set.
The valuation of the predicate name is the same on both sides of a cut.
All bound variables are restricted by a finite unary test. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

namespace Inner
open Relative.Internal.Interpretation (slot realize_slot openLast openLast_env included_term)
open Relative.Internal (map_one)

def predicate : language.Formula (Fin 1) := Relations.formula₁ Rel.pred (.var 0)

def domain : language.Formula (Fin 1) :=
  let predEq : language.Formula (Fin 1 ⊕ Fin 1) :=
    ((Relations.formula₁ Rel.pred (.var (.inr 0))).iff
      (Relations.formula₂ Rel.mem (.var (.inr 0)) (.var (.inl (.inr 0))))).iAlls (Fin 1)
  (predEq ⊓ classFor.{u}.relabel ![Sum.inl 0,Sum.inr 0]).iExs (Fin 1)

variable {B X A D : ZFSet.{u}}

theorem domain_read {x : X} (tr : X.IsTransitive) (h : A ∈ X) :
    letI := structureOn A X
    domain.{u}.Realize ![x] ↔ classFor.{u}.Realize ![x,⟨_,h⟩] := by
  let := structureOn A X
  simp only [domain,Formula.realize_iExs, Formula.realize_iAlls,Formula.realize_inf,
    Formula.realize_iff, Formula.realize_rel₁,Formula.realize_rel₂, Formula.realize_relabel,
    Relative.Internal.map_two]
  change (∃ w : Fin 1 → ↥X, (∀ z : Fin 1 → ↥X, (z 0).val ∈ A ↔ (z 0).val ∈ (w 0).val) ∧
      classFor.{u}.Realize ![x,w 0]) ↔ _
  constructor
  · rintro ⟨w,t,q⟩
    have e : w 0 = ⟨_,h⟩ := by
      apply Subtype.ext
      exact ZFSet.ext fun z => ⟨fun hz => (t ![⟨_,tr.mem_trans hz (w 0).prop⟩]).mpr hz,
        fun hz => (t ![⟨_,tr.mem_trans hz h⟩]).mp hz⟩
    rwa [e] at q
  · exact fun t => ⟨![⟨_,h⟩],fun _ => Iff.rfl,t⟩

variable {α : Type} {k : ℕ}
/-- Guard the new variable by the very same decoded domain formula. -/
def bindLast (ψ : language.Formula (α ⊕ Fin (k+1))) : language.Formula (α ⊕ Fin k) :=
  ((domain.{u}.relabel (Sum.inr : Fin 1 → (α ⊕ Fin k) ⊕ Fin 1)).imp
    (ψ.relabel openLast)).iAlls (Fin 1)

/-- The witness correspondence uses a singleton tuple in both directions,
including when no element satisfies the guard. -/
theorem realize_bindLast {M : Type*} [language.Structure M]
    (ψ : language.Formula (α ⊕ Fin (k+1))) (w : α → M) (s : Fin k → M) :
    (bindLast.{u} ψ).Realize (Sum.elim w s) ↔
      ∀ x : M, domain.{u}.Realize ![x] → ψ.Realize (Sum.elim w (Fin.snoc s x)) := by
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
  | _, .rel Rel.pred ts => predicate.relabel ![slot (ts 0)]
  | _, .imp φ ψ => (translateBounded φ).imp (translateBounded ψ)
  | _, .all φ => bindLast.{u} (translateBounded φ)

/-- At depth zero there is no bound level left, even for a sentence. -/
def translate (φ : language.Formula α) : language.Formula α :=
  (translateBounded.{u} φ).relabel (Sum.elim id Fin.elim0)
/-- The two tests are fixed syntax. Their readbacks and the literal inclusion
are the only information used about the two carriers. -/
theorem realize_translateBounded (h : D ⊆ X)
    (dom : ∀ x : X, @Formula.Realize language _ (structureOn B X) _
      domain.{u} ![x] ↔ x.val ∈ D)
    (pred : ∀ x : X, @Formula.Realize language _ (structureOn B X) _
      predicate ![x] ↔ x.val ∈ A)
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
      domain.{u} ![x] ↔ x.val ∈ D)
    (pred : ∀ x : X, @Formula.Realize language _ (structureOn B X) _
      predicate ![x] ↔ x.val ∈ A)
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

variable (W : World.{u}) {i : Ordinal.{u}} {Y : ZFSet.{u}}

theorem interp {A D X : ZFSet.{u}} (tr : X.IsTransitive) (ha : A ∈ X) (h : D ⊆ X)
    (read : ∀ x : X, @Formula.Realize language _ (structureOn A X) _
      classFor.{u} ![x,⟨_,ha⟩] ↔ x.val ∈ D)
    (φ : language.Formula α) (w : α → ↥D) :
    @Formula.Realize language _ (structureOn A X) _ (translate.{u} φ) (inclusion h ∘ w) ↔
      @Formula.Realize language _ (structureOn A D) _ φ w := by
  apply realize_translate h (fun x => (domain_read tr ha).trans (read x))
  exact fun _ => Iff.rfl

theorem interpret_cut (ord : ∀ b : Ordinal.{u}, b.toZFSet ∈ Y ↔ b < i)
    (tr : Y.IsTransitive) (e : Elementary W.A Y W.A W.X) (ha : W.A ∈ Y) :
    Elementary W.A (W.level W.A i) W.A (W.level W.A W.θ) := by
  have lo := W.lower_classFor_subset ord tr e ⟨_,ha⟩
  have hi := W.classFor_subset ⟨_,e.choose ha⟩
  have h := W.H.monotone W.A (W.cut_le ord e)
  refine ⟨h,?_⟩
  intro n φ v
  exact (interp W.tr (e.choose ha) hi (fun x => W.classFor_iff x _) φ (inclusion h ∘ v)).symm.trans
    ((e.choose_spec (translate.{u} φ) (inclusion lo ∘ v)).trans
      (interp tr ha lo (fun x => W.lower_classFor ord tr e x _) φ v))

def Invariant (A M E : ZFSet.{u}) (C : ZFSet.{u} → Prop) : Prop :=
  ∀ ⦃k : ℕ⦄ (φ : language.Formula (Fin k)) (v w : Fin k → ↥M),
    Silver.Align C E (Subtype.val ∘ v) (Subtype.val ∘ w) →
    (@Formula.Realize language _ (structureOn A M) _ φ v ↔
      @Formula.Realize language _ (structureOn A M) _ φ w)

theorem interpret_tail (ord : ∀ b : Ordinal.{u}, b.toZFSet ∈ Y ↔ b < i)
    (tr : Y.IsTransitive) (e : Elementary W.A Y W.A W.X) (ha : W.A ∈ Y)
    {C : ZFSet.{u} → Prop} (tail : Invariant W.A W.X Y C) :
    Invariant W.A (W.level W.A W.θ) (W.level W.A i) C := by
  have h := W.classFor_subset ⟨_,e.choose ha⟩
  have read (y : W.level W.A W.θ) : y.val ∈ Y ↔ y.val ∈ W.level W.A i :=
    ⟨fun hy => (W.lower_classFor_trace ord tr e ⟨_,hy⟩ ⟨_,ha⟩).mp y.prop,
      fun hy => W.lower_classFor_subset ord tr e ⟨_,ha⟩ hy⟩
  intro n φ v w align
  have t (z : Fin n → ↥(W.level W.A W.θ)) :=
    interp W.tr (e.choose ha) h (fun x => W.classFor_iff x _) φ z
  refine (t v).symm.trans (Iff.trans (tail (translate.{u} φ) _ _ ?_) (t w))
  constructor
  · intro j
    rcases align.1 j with ⟨hv,r⟩|⟨hv,hw,l,r⟩
    · exact .inl ⟨(read (v j)).mpr hv,r⟩
    · exact .inr ⟨mt (read (v j)).mp hv,mt (read (w j)).mp hw,l,r⟩
  · exact fun j k hj hk => align.2 j k (mt (read (v j)).mpr hj) (mt (read (v k)).mpr hk)

end Inner

end IU.CardinalFoundation.Survival
