import Ledger
import Plan

open Set

namespace LS

variable {J : Type} {Y : Type*} {f : X J → Y} {p : Prop}

/-- The current base patch and the protected memberships of all its translates
at the columns and cells assigned so far. -/
structure Placement (Q : Plan f p) (s : Finset (X J)) where
  W : Set (X J)
  A : Ledger J J
  D : Ledger (J × ℕ) (J × ℕ)
  patch : Patch W
  base : Covers s W Q.U
  cols : ∀ j ∈ A.keys, Covers s W (Q.col (A.val j))
  cells : ∀ c ∈ D.keys, Covers s W (Q.cell (D.val c))
  owner : ∀ c ∈ D.keys, c.1 ∈ A.keys ∧ ∀ d ∈ D.val c, d.1 ∈ A.val c.1

namespace Placement

variable {Q : Plan f p} {s : Finset (X J)}

/-- First visit to an input column. In the singleton case no columns have
yet been assigned if this input column is new. -/
theorem prepare_column (hJ : Finite J → Subsingleton J) (hs : s.Nonempty)
    (q : Placement Q s) (j : J) :
    ∃ r : Placement Q s, r.W ⊆ q.W ∧ q.A.Ext r.A ∧ q.D.Ext r.D ∧ j ∈ r.A.keys := by
  classical
  by_cases hj : j ∈ q.A.keys
  · exact ⟨q, Subset.rfl, .refl _, .refl _, hj⟩
  have hk (hfin : Finite J) : q.A.used = ∅ := by
    apply q.A.used_empty
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k h
    exact hj ((hJ hfin).allEq k j ▸ h)
  obtain ⟨B, hB, V, hp, hV, hc⟩ := Q.allocCol s q.W q.A.used hs q.patch q.base hk
  obtain ⟨A, hA, hval, hmem, hkeys⟩ := q.A.extend j hj B hB
  have hcols (k : J) (h : k ∈ A.keys) : Covers s V (Q.col (A.val k)) := by
    rcases hkeys k h with rfl | h'
    · rw [hval]
      exact hc
    rw [hA.2 k h']
    exact fun z hz a ha => q.cols k h' z hz a (hV ha)
  have hown (c : J × ℕ) (h : c ∈ q.D.keys) :
      c.1 ∈ A.keys ∧ ∀ d ∈ q.D.val c, d.1 ∈ A.val c.1 := by
    obtain ⟨hcol, hd⟩ := q.owner c h
    rw [hA.2 _ hcol]
    exact ⟨hA.1 hcol, hd⟩
  exact ⟨⟨V, A, q.D, hp, fun z hz a ha => q.base z hz a (hV ha), hcols,
    fun c h z hz a ha => q.cells c h z hz a (hV ha), hown⟩, hV, hA, .refl _, hmem⟩

/-- First visit to an input cell allocates a fresh finite block inside the
assigned columns. A revisit uses the original block unchanged. -/
theorem prepare (hJ : Finite J → Subsingleton J) (hs : s.Nonempty)
    (q : Placement Q s) (c : J × ℕ) :
    ∃ r : Placement Q s, r.W ⊆ q.W ∧ q.A.Ext r.A ∧ q.D.Ext r.D ∧ c ∈ r.D.keys := by
  classical
  obtain ⟨u, hu, hA, hD, hj⟩ := prepare_column hJ hs q c.1
  by_cases hc : c ∈ u.D.keys
  · exact ⟨u, hu, hA, hD, hc⟩
  obtain ⟨B, hB, hb, V, hp, hV, hcov⟩ :=
    Q.allocCell s u.W (u.A.val c.1) u.D.used hs u.patch (u.cols c.1 hj)
  obtain ⟨D, he, hval, hmem, hkeys⟩ := u.D.extend c hc B hB
  have hcells (k : J × ℕ) (h : k ∈ D.keys) : Covers s V (Q.cell (D.val k)) := by
    rcases hkeys k h with rfl | h'
    · rw [hval]
      exact hcov
    rw [he.2 k h']
    exact fun z hz a ha => u.cells k h' z hz a (hV ha)
  have hown (k : J × ℕ) (h : k ∈ D.keys) :
      k.1 ∈ u.A.keys ∧ ∀ d ∈ D.val k, d.1 ∈ u.A.val k.1 := by
    rcases hkeys k h with rfl | h'
    · rw [hval]
      exact ⟨hj, hb⟩
    rw [he.2 k h']
    exact u.owner k h'
  exact ⟨⟨V, u.A, D, hp, fun z hz a ha => u.base z hz a (hV ha),
    fun j h z hz a ha => u.cols j h z hz a (hV ha), hcells, hown⟩,
    hV.trans hu, hA, hD.trans he, hmem⟩

open scoped Function in
/-- The stabilized cell blocks are still inside their owners' stabilized
column assignments. These are the two supports used by the reduction. -/
theorem limit {s : ℕ → Finset (X J)} (q : ∀ n, Placement Q (s n))
    (hA : ∀ n, (q n).A.Ext (q (n+1)).A)
    (hD : ∀ n, (q n).D.Ext (q (n+1)).D)
    (hall : ∀ c, ∃ n, c ∈ (q n).D.keys) :
    ∃ A : J → Finset J, ∃ D : J × ℕ → Finset (J × ℕ),
      Pairwise (Disjoint on A) ∧ Pairwise (Disjoint on D) ∧
      (∀ c d, d ∈ D c → d.1 ∈ A c.1) ∧
      ∀ n c, c ∈ (q n).D.keys → D c = (q n).D.val c := by
  have hcol (j : J) : ∃ n, j ∈ (q n).A.keys := by
    obtain ⟨n,hn⟩ := hall (j,0)
    exact ⟨n, ((q n).owner _ hn).1⟩
  obtain ⟨A, ha, hva⟩ := Ledger.limit (fun n => (q n).A) hA hcol
  obtain ⟨D, hd, hvd⟩ := Ledger.limit (fun n => (q n).D) hD hall
  refine ⟨A, D, ha, hd, ?_, hvd⟩
  intro c d
  obtain ⟨n, hn⟩ := hall c
  obtain ⟨hj, ho⟩ := (q n).owner c hn
  rw [hvd n c hn, hva n c.1 hj]
  exact ho d

end Placement

end LS
