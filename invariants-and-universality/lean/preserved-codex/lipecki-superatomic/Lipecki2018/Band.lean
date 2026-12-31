import Lipecki2018.Charge

/-! Going from ε–δ continuity to the actual double disjoint complement in ba.
All cuts are finite Boolean cuts, with no σ-additivity requirement. -/
noncomputable section
open Set MeasureTheory
namespace Lipecki2018
variable {Ω : Type*} {R : Set (Set Ω)} {ν τ ψ : Set Ω → ℝ} {A B D : Set Ω}

def prices (R : Set (Set Ω)) (τ ψ : Set Ω → ℝ) (A : Set Ω) : Set ℝ :=
  (fun D => τ (A ∩ D) + ψ (A \ D)) '' R

def overlap (R : Set (Set Ω)) (τ ψ : Set Ω → ℝ) (A : Set Ω) : ℝ :=
  sInf (prices R τ ψ A)

theorem prices_nonempty (r : IsSetAlgebra R) (τ ψ : Set Ω → ℝ) (A : Set Ω) :
    (prices R τ ψ A).Nonempty := ⟨_,_,r.empty_mem,rfl⟩

theorem prices_pos (r : IsSetAlgebra R) (t : Charge R τ) (p : Charge R ψ)
    (a : A ∈ R) : ∀ x ∈ prices R τ ψ A, 0 ≤ x := by
  rintro _ ⟨D,d,rfl⟩
  exact add_nonneg (t.nonneg (r.inter_mem a d)) (p.nonneg (r.sdiff_mem a d))

theorem overlap_le (r : IsSetAlgebra R) (t : Charge R τ) (p : Charge R ψ)
    (a : A ∈ R) (d : D ∈ R) : overlap R τ ψ A ≤ τ (A ∩ D) + ψ (A \ D) :=
  csInf_le ⟨0,fun x h => prices_pos r t p a x h⟩ ⟨D,d,rfl⟩

theorem price_split (r : IsSetAlgebra R) (t : Charge R τ) (p : Charge R ψ)
    (a : A ∈ R) (b : B ∈ R) (ab : Disjoint A B) (d : D ∈ R) :
    τ ((A ∪ B) ∩ D) + ψ ((A ∪ B) \ D) =
      τ (A ∩ D) + ψ (A \ D) + (τ (B ∩ D) + ψ (B \ D)) := by
  rw [union_inter_distrib_right, union_sdiff_distrib,
    t.add (r.inter_mem a d) (r.inter_mem b d) (ab.mono inter_subset_left inter_subset_left),
    p.add (r.sdiff_mem a d) (r.sdiff_mem b d) (ab.mono sdiff_subset sdiff_subset)]
  exact add_add_add_comm _ _ _ _

theorem overlap_charge (r : IsSetAlgebra R) (t : Charge R τ) (p : Charge R ψ) :
    Charge R (overlap R τ ψ) := by
  refine ⟨fun _ a => Real.sInf_nonneg (prices_pos r t p a),?_⟩
  intro A B a b ab
  apply le_antisymm
  · apply sub_le_iff_le_add'.mp
    apply le_csInf (prices_nonempty r τ ψ B)
    rintro _ ⟨E,e,rfl⟩
    apply sub_le_iff_le_add'.mpr
    apply sub_le_iff_le_add.mp
    apply le_csInf (prices_nonempty r τ ψ A)
    rintro _ ⟨D,d,rfl⟩
    apply sub_le_iff_le_add.mpr
    let F := (A ∩ D) ∪ (B ∩ E)
    have f : F ∈ R := r.union_mem (r.inter_mem a d) (r.inter_mem b e)
    have ad : ∀ x ∈ A, x ∈ F ↔ x ∈ D := by
      intro x xA
      exact ⟨fun h => (h.resolve_right fun q => disjoint_left.mp ab xA q.1).2,
        fun h => .inl ⟨xA,h⟩⟩
    have be : ∀ x ∈ B, x ∈ F ↔ x ∈ E := by
      intro x xB
      exact ⟨fun h => (h.resolve_left fun q => disjoint_left.mp ab q.1 xB).2,
        fun h => .inr ⟨xB,h⟩⟩
    have cost := overlap_le r t p (r.union_mem a b) f
    rw [price_split r t p a b ab f,
      show A ∩ F = A ∩ D from Set.ext fun x => and_congr_right (ad x),
      show A \ F = A \ D from Set.ext fun x => and_congr_right fun xa => not_congr (ad x xa),
      show B ∩ F = B ∩ E from Set.ext fun x => and_congr_right (be x),
      show B \ F = B \ E from Set.ext fun x => and_congr_right fun xb => not_congr (be x xb)] at cost
    exact cost
  · apply le_csInf (prices_nonempty r τ ψ (A ∪ B))
    rintro _ ⟨D,d,rfl⟩
    exact (add_le_add (overlap_le r t p a d) (overlap_le r t p b d)).trans_eq
      (price_split r t p a b ab d).symm

theorem overlap_zero (r : IsSetAlgebra R) (t : Charge R τ) (p : Charge R ψ)
    (o : Orthogonal R τ ψ) (a : A ∈ R) : overlap R τ ψ A = 0 := by
  apply o _ (overlap_charge r t p) _ _ _ a
  · intro B b
    simpa [p.zero r] using overlap_le r t p b r.univ_mem
  · intro B b
    simpa [t.zero r] using overlap_le r t p b r.empty_mem

theorem ac_in_band (r : IsSetAlgebra R) (t : Charge R τ) (ac : AC R ν τ) :
    InBand R ν τ := by
  intro ψ p o ρ v h k A a
  apply le_antisymm _ (v.nonneg a)
  by_contra! q
  have ep := half_pos q
  obtain ⟨δ,dp,w⟩ := ac _ ep
  have l : sInf (prices R τ ψ A) < min δ (ρ A / 2) :=
    (overlap_zero r t p o a).trans_lt (lt_min dp ep)
  obtain ⟨_,⟨D,d,rfl⟩,hd⟩ := exists_lt_of_csInf_lt (prices_nonempty r τ ψ A) l
  obtain ⟨x,y⟩ := lt_min_iff.mp hd
  have one := r.inter_mem a d
  have two := r.sdiff_mem a d
  have s := w _ one ((le_add_of_nonneg_right (p.nonneg two)).trans_lt x)
  have z := (le_add_of_nonneg_left (t.nonneg one)).trans_lt y
  linarith [v.parts r a d,h _ one,k _ two]

end Lipecki2018
