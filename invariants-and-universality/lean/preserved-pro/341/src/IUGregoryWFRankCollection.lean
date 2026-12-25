import IUGregoryCanonicalDeltaWFPartCore

open Set Function
open scoped Classical
universe u v
namespace InvariantsUniversality.GregoryFragment

/-- A witness in the well-founded part has a least rank even among the
possibly ill-founded ranks of all raw witnesses. No global well-foundedness
of the coded ordinal order is used. -/
theorem exists_least_rank_of_accessible {D : Type u} {A : Type v} [LinearOrder A]
    (rk : D → A) (Q : D → Prop) (x : D) (hx : Q x)
    (h : Acc ((· < ·) : A → A → Prop) (rk x)) :
    ∃ y, Q y ∧ ∀ z, Q z → rk y ≤ rk z := by
  have step (a : A) (ha : Acc ((· < ·) : A → A → Prop) a) :
      (∃ y, Q y ∧ rk y = a) → ∃ y, Q y ∧ ∀ z, Q z → rk y ≤ rk z := by
    induction ha with
    | intro a _ ih =>
      rintro ⟨y,hy,hey⟩
      by_cases h' : ∃ z, Q z ∧ rk z < a
      · obtain ⟨z,hz,hlt⟩ := h'
        exact ih _ hlt ⟨z,hz,rfl⟩
      · refine ⟨y,hy,fun z hz => ?_⟩
        rw [hey]
        exact le_of_not_gt (fun hlt => h' ⟨z,hz,hlt⟩)
  exact step (rk x) h ⟨x,hx,rfl⟩

/-- Actual strong collection for one definable predicate: both every argument
has an in-pool witness and every element of the pool serves some argument. -/
def CollectsStrongly {D : Type u} (R : D → D → Prop) (P : D → D → Prop) : Prop :=
  ∀ a, (∀ x, R x a → ∃ y, P x y) →
    ∃ b, (∀ x, R x a → ∃ y, R y b ∧ P x y) ∧
      ∀ y, R y b → ∃ x, R x a ∧ P x y

def rankMinimum {D : Type u} {A : Type v} [LE A] (rk : D → A)
    (Q : D → D → Prop) (x y : D) : Prop :=
  Q x y ∧ ∀ z, Q x z → rk y ≤ rk z

/-- The original least-rank proof of bounded collection in the accessible
part uses raw strong collection for the rank-minimal predicate alone; the
necessary existence of minimizers is now derived, not a model assumption. -/
theorem wfPart_collection_from_raw_strongCollection {D : Type u} {A : Type v}
    [LinearOrder A] (R : D → D → Prop) (rk : D → A)
    (up : ∀ a b, R a b → rk a < rk b)
    (cofinal : ∀ b a, a < rk b → ∃ y, R y b ∧ a ≤ rk y)
    (Q : D → D → Prop) (hC : CollectsStrongly R (rankMinimum rk Q))
    (a : WFPart R) (hQ : ∀ x, R x a.val → ∃ y, Acc R y ∧ Q x y) :
    ∃ b : WFPart R, ∀ x : WFPart R, wfRel R x a →
      ∃ y : WFPart R, wfRel R y b ∧ Q x.val y.val := by
  have hm (x : D) (hx : R x a.val) : ∃ y, rankMinimum rk Q x y := by
    obtain ⟨y,hy,hqy⟩ := hQ x hx
    exact exists_least_rank_of_accessible rk (Q x) y hqy
      ((wfPart_rank_accessible R rk up cofinal y).mp hy)
  obtain ⟨b,h₁,h₂⟩ := hC a.val hm
  apply wfPart_minimumRank_collection R rk up cofinal a Q hQ
  refine ⟨b,fun x hx => ?_,fun y hy => h₂ y hy⟩
  obtain ⟨y,hy,h⟩ := h₁ x hx
  exact ⟨y,hy,h.1⟩

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.exists_least_rank_of_accessible
#print axioms InvariantsUniversality.GregoryFragment.wfPart_collection_from_raw_strongCollection
