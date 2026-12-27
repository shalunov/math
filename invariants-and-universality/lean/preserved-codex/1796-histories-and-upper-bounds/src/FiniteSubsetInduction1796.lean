import SubsetSums1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Z S T D : M.obj}

theorem finite_inside (s : M.sub S Z) (t : M.sub T Z) (p : FiniteSet M S)
    (q : FiniteSet M T) : ∃ A, M.sub A Z ∧ FiniteSet M A ∧ M.sub S A ∧ M.sub T A := by
  refine ⟨_,?_,finite_union p q,fun _ h => (M.laws.union_spec _ _).mpr
    ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩,
    fun _ h => (M.laws.union_spec _ _).mpr ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),h⟩⟩
  intro _ h
  obtain ⟨_,k,v⟩ := (M.laws.union_spec _ _).mp h
  rcases (M.laws.pair_spec _ _ _).mp k with rfl|rfl
  · exact s _ v
  · exact t _ v

theorem finite_subset_induction {P : M.obj → Prop} (s : M.sub S Z) (p : FiniteSet M S)
    (d : ∀ A, M.sub A Z → (M.mem A D ↔ P A)) (z : P M.empty)
    (u : ∀ A i, M.sub A Z → M.mem i Z → ¬M.mem i A → P A → P (M.adjoin A i)) : P S := by
  have all : ∀ n, M.mem n M.omega → ∀ A, M.sub A Z → M.AtMost A n → M.mem A D := by
    refine M.induct (push Z (M.env D)) (fun r => ∀ A, M.sub A (r 1) →
      M.AtMost A (r 0) → M.mem A (r 2)) (by sets16410) ?_ ?_
    · rintro A v ⟨_,m,_⟩
      apply (d _ v).mpr
      have e : A = M.empty := M.laws.ext _ _ (fun _ =>
        ⟨fun h => (M.laws.empty_spec _ (m.2 _ h).1).elim,fun h => (M.laws.empty_spec _ h).elim⟩)
      exact e.symm ▸ z
    intro n _ ih A sub cap
    change M.sub A Z at sub
    apply (d _ sub).mpr
    by_cases empty : A = M.empty
    · exact empty.symm ▸ z
    obtain ⟨i,hi,_⟩ := M.laws.foundation A empty
    obtain ⟨B,f⟩ := M.cut A (M.env i) (fun r => r 0 ≠ r 1) (by sets16410)
    change ∀ y, M.mem y B ↔ M.mem y A ∧ y ≠ i at f
    have bs : M.sub B A := fun _ h => ((f _).mp h).1
    have v : M.sub B Z := fun _ h => sub _ (bs _ h)
    have no : ¬M.mem i B := fun h => ((f _).mp h).2 rfl
    have hd := ih B v (delete_bound cap hi bs no)
    have e : M.adjoin B i = A := by
      apply M.laws.ext
      intro y
      rw [M.adjoin_iff,f]
      exact ⟨fun h => h.elim And.left (fun g => g.symm ▸ hi),
        fun h => (Classical.em (y = i)).elim Or.inr (fun g => .inl ⟨h,g⟩)⟩
    exact e ▸ u B i v (sub _ hi) no ((d _ v).mp hd)
  obtain ⟨n,hn,k⟩ := p
  exact (d _ s).mp (all _ hn _ s (small_of_equinum k))

end IU1796.History
