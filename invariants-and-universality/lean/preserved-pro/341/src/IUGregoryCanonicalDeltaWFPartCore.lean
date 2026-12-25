import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Basic
import IUGregoryActualCanonicalRawMembershipWFPart

open Set Function
open scoped Classical

universe u v
namespace InvariantsUniversality.GregoryFragment

/-- Bounded formulas of the membership language with actual finite free
variable lists. No unbounded quantifier is hidden in this grammar. -/
inductive DeltaFormula : ℕ → Type
  | equal {n : ℕ} : Fin n → Fin n → DeltaFormula n
  | mem {n : ℕ} : Fin n → Fin n → DeltaFormula n
  | neg {n : ℕ} : DeltaFormula n → DeltaFormula n
  | and {n : ℕ} : DeltaFormula n → DeltaFormula n → DeltaFormula n
  | boundedExists {n : ℕ} : Fin n → DeltaFormula (n+1) → DeltaFormula n

def DeltaFormula.realize {D : Type u} (R : D → D → Prop) :
    {n : ℕ} → DeltaFormula n → (Fin n → D) → Prop
  | _, .equal i j, t => t i = t j
  | _, .mem i j, t => R (t i) (t j)
  | _, .neg p, t => ¬ p.realize R t
  | _, .and p q, t => p.realize R t ∧ q.realize R t
  | _, .boundedExists j p, t => ∃ a, R a (t j) ∧ p.realize R (Fin.snoc t a)

theorem DeltaFormula.wfPart_absolute {D : Type u} (R : D → D → Prop)
    {n : ℕ} (p : DeltaFormula n) (t : Fin n → WFPart R) :
    p.realize (wfRel R) t ↔ p.realize R (Subtype.val ∘ t) := by
  induction p with
  | equal i j => exact ⟨congrArg Subtype.val,fun h=>Subtype.ext h⟩
  | mem i j => rfl
  | neg p ih => exact not_congr (ih t)
  | and p q ihP ihQ => exact and_congr (ihP t) (ihQ t)
  | boundedExists j p ih =>
    have cs (a : WFPart R) : Subtype.val ∘ Fin.snoc t a =
        Fin.snoc (Subtype.val ∘ t) a.val := by
      funext i
      refine Fin.lastCases ?_ (fun k=>?_) i
      · simp [Function.comp_apply]
      · simp [Function.comp_apply]
    constructor
    · rintro ⟨a,ha,ht⟩
      exact ⟨a.val,ha,cs a ▸ (ih _).mp ht⟩
    · rintro ⟨a,ha,ht⟩
      let b : WFPart R := ⟨a,(t j).property.inv ha⟩
      exact ⟨b,ha,(ih _).mpr ((cs b).symm ▸ ht)⟩

theorem wfPart_separation_closed {D : Type u} {R : D → D → Prop}
    (a : WFPart R) (P : D → Prop) {b : D}
    (hb : ∀ z, R z b ↔ R z a.val ∧ P z) :
    ∃ b' : WFPart R, b'.val = b ∧ ∀ z, wfRel R z b' ↔ wfRel R z a ∧ P z.val := by
  exact ⟨⟨b,.intro b (fun z hz=>a.property.inv ((hb z).mp hz).1)⟩,rfl,fun z=>hb z.val⟩

theorem wfPart_rank_accessible {D : Type u} {A : Type v} [PartialOrder A]
    (R : D → D → Prop) (rk : D → A) (up : ∀ a b, R a b → rk a < rk b)
    (cofinal : ∀ b a, a < rk b → ∃ y, R y b ∧ a ≤ rk y) (x : D) :
    Acc R x ↔ Acc ((· < ·) : A → A → Prop) (rk x) := by
  constructor
  · intro h
    induction h with
    | intro x hm ih =>
      refine .intro _ (fun a ha => ?_)
      obtain ⟨y,hy,hyr⟩ := cofinal x a ha
      rcases lt_or_eq_of_le hyr with hl | he
      · exact (ih y hy).inv hl
      · exact he.symm ▸ ih y hy
  · generalize hx : rk x = a
    intro h
    induction h generalizing x with
    | intro a hm ih =>
      exact .intro x (fun y hy => ih (rk y) (hx ▸ up y x hy) y rfl)

/-- The nontrivial collection step for the well-founded part. The input
is precisely a raw collection of least-rank witnesses, separated to
remove unused elements. If there are well-founded individual witnesses,
the entire collected set is in the well-founded part. -/
theorem wfPart_minimumRank_collection {D : Type u} {A : Type v} [PartialOrder A]
    (R : D → D → Prop) (rk : D → A) (up : ∀ a b, R a b → rk a < rk b)
    (cofinal : ∀ b a, a < rk b → ∃ y, R y b ∧ a ≤ rk y)
    (a : WFPart R) (Q : D → D → Prop)
    (hQ : ∀ x, R x a.val → ∃ y, Acc R y ∧ Q x y)
    (raw : ∃ b : D,
      (∀ x, R x a.val → ∃ y, R y b ∧ Q x y) ∧
      ∀ y, R y b → ∃ x, R x a.val ∧ Q x y ∧ (∀ z, Q x z → rk y ≤ rk z)) :
    ∃ b : WFPart R, ∀ x : WFPart R, wfRel R x a →
      ∃ y : WFPart R, wfRel R y b ∧ Q x.val y.val := by
  obtain ⟨b,hb,hm⟩ := raw
  have ha (y : D) (hy : R y b) : Acc R y := by
    obtain ⟨x,hx,_,hr⟩ := hm y hy
    obtain ⟨z,hz,hq⟩ := hQ x hx
    have hza := (wfPart_rank_accessible R rk up cofinal z).mp hz
    apply (wfPart_rank_accessible R rk up cofinal y).mpr
    rcases lt_or_eq_of_le (hr z hq) with hl | he
    · exact hza.inv hl
    · exact he.symm ▸ hza
  refine ⟨⟨b,.intro b ha⟩,fun x hx => ?_⟩
  obtain ⟨y,hy,h⟩ := hb x.val hx
  exact ⟨⟨y,ha y hy⟩,hy,h⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.wfPart_absolute
#print axioms InvariantsUniversality.GregoryFragment.wfPart_rank_accessible
#print axioms InvariantsUniversality.GregoryFragment.wfPart_minimumRank_collection
