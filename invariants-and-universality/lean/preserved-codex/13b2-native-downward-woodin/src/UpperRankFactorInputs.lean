import UpperRankCompactedStrength

set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

/-- The exact rank obligations of original finite-factor relational
witness closure. Each quantified n and k is a model natural, and each
map, complete tuple stock and relation is an object of the same model. -/
structure FactorRankInputs (M : ZFCModel.{0}) (X A G K : M.obj) : Prop where
  rankNames : ∀ k n, M.mem k M.omega → M.mem n M.omega →
    ∀ N, M.Map N n (M.app K (M.app G k)) → M.mem N X
  rankTuples : ∀ n, M.mem n M.omega → ∃ T, M.mem T X ∧
    (∀ t, M.mem t T ↔ M.Map t n A) ∧
    ∀ k, M.mem k M.omega → ∀ P, M.Map P (M.app G k) T → M.mem P X
  rankCodes : ∀ n C, M.mem n M.omega → codes M n A C →
    M.mem C X ∧ M.mem (M.power C) X
  rankRelations : ∀ n C, M.mem n M.omega → codes M n A C →
    ∀ R (P : M.obj → M.obj → Prop), M.Rel C A R P → M.mem R X
  rankFunctions : ∀ n, M.mem n M.omega →
    ∀ f, M.Map f (M.app G n) A → M.mem f X

variable {M : ZFCModel.{0}} {κ H A G K C : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
include h v

/-- Rank bounds on the actual code stock, name functions, tuple-valued
names and all finite relational witness graphs are derived, not postulated
as closure hypotheses on the factor construction. -/
theorem actual_factor_rank_inputs
    (ar : M.mem A (M.app H κ)) (cr : M.mem C (M.app H κ))
    (gm : M.Map G M.omega (M.app H κ))
    (range : ∀ k, M.mem k M.omega → M.mem (M.app G k) C)
    (stock : ∀ D, M.mem D C → ∀ f, M.mem f (M.app K D) ↔
      M.mem f (M.app H κ) ∧ M.Map f D A) :
    FactorRankInputs M (M.app H κ) A G K := by
  let X := M.app H κ
  have tx := v.trans h.1.1 (at_top _ _)
  have nr : M.sub M.omega X := tx _ (rank_omega_mem h v)
  obtain ⟨B,L,br,_,lm,sets⟩ :=
    actual_rank_distinct_function_stocks h v cr ar (tx _ cr)
  have kd (D : M.obj) (dc : M.mem D C) : M.app K D = M.app L D := by
    apply M.laws.ext
    intro f
    exact (stock _ dc _).trans ((and_iff_right_of_imp (fun m =>
      rank_map_mem h v (tx _ cr _ dc) ar m)).trans (sets _ dc _).symm)
  have kn (D : M.obj) (dc : M.mem D C) : M.mem (M.app K D) X := by
    rw [kd D dc]
    exact tx _ (rank_power_mem h v br) _ (lm.2 _ dc).1
  obtain ⟨F,R,fr,_,rm,tuples⟩ :=
    actual_rank_distinct_function_stocks h v (rank_omega_mem h v) ar nr
  have rt (n : M.obj) (nn : M.mem n M.omega) : M.mem (M.app R n) X :=
    tx _ (rank_power_mem h v fr) _ (rm.2 _ nn).1
  have named (n W : M.obj) (nn : M.mem n M.omega) (c : codes M n A W) : M.mem W X := by
    have eq : W = M.app R n := M.laws.ext _ _ (fun x => (c x).trans (tuples _ nn x).symm)
    exact eq.symm ▸ rt n nn
  constructor
  · intro k n kk nn N nm
    exact rank_map_mem h v (nr _ nn) (kn _ (range _ kk)) nm
  · intro n nn
    refine ⟨_,rt n nn,tuples _ nn,?_⟩
    intro k kk P pm
    exact rank_map_mem h v (gm.2 _ kk).1 (rt _ nn) pm
  · intro n W nn c
    have wy := named _ _ nn c
    exact ⟨wy,rank_power_mem h v wy⟩
  · intro n W nn c P f rel
    obtain ⟨Z,z⟩ := M.cartesian W A
    have zr := limit_rank_product_object h v (named _ _ nn c) ar z
    exact rank_subset_mem v zr (fun p hp => (z _).mpr (rel.1 _ hp))
  · intro n nn f fmap
    exact rank_map_mem h v (gm.2 _ nn).1 ar fmap

end IU13B2.Dyadic.InternalTree.Loom.RankSets
