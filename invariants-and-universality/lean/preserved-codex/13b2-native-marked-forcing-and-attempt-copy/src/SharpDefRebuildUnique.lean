import SharpDefTableUnique
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U D Rank Rank' A L R Q H Entry S W : V.obj}
variable {A' L' R' Q' H' Entry' S' W' : V.obj}

/-- Two rebuilds of the marked valuation and collection agree if their
actual evaluation-node reads agree on-domain. The rank tables and entire
internal assignments are not presumed identical across rebuilds. -/
theorem sharp_def_rebuild_unique
    (rank : V.Map Rank D V.omega)
    (ch : sharpChildren V D Rank L R H)
    (ch' : sharpChildren V D Rank' L' R' H')
    (a : ∀ i, V.mem i D → (V.mem i A ↔ V.mem i A'))
    (q : ∀ i, V.mem i D → (V.mem i Q ↔ V.mem i Q'))
    (l : ∀ i j, V.mem i D → V.mem j D → (V.atPair L i j ↔ V.atPair L' i j))
    (r : ∀ i j, V.mem i D → V.mem j D → (V.atPair R i j ↔ V.atPair R' i j))
    (h : ∀ i j, V.mem i D → V.mem j D → (V.atPair H i j ↔ V.atPair H' i j))
    (entry : ∀ i x d, V.mem i D → V.mem x U → V.mem d D →
      (V.atPair Entry (V.ordered i x) d ↔ V.atPair Entry' (V.ordered i x) d))
    (s : ∀ p, V.mem p S ↔ V.mem p D ∧ sharpTruthStep V A L R Q H S p)
    (s' : ∀ p, V.mem p S' ↔ V.mem p D ∧ sharpTruthStep V A' L' R' Q' H' S' p)
    (w : ∀ B, V.mem B W ↔ ∃ i, V.mem i D ∧ ∀ x, V.mem x B ↔
      V.mem x U ∧ ∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d S)
    (w' : ∀ B, V.mem B W' ↔ ∃ i, V.mem i D ∧ ∀ x, V.mem x B ↔
      V.mem x U ∧ ∃ d, V.atPair Entry' (V.ordered i x) d ∧ V.mem d S') :
    W = W' := by
  have lift (i : V.obj) (hi : V.mem i D) :
      sharpTruthStep V A L R Q H S' i ↔ sharpTruthStep V A' L' R' Q' H' S' i := by
    unfold sharpTruthStep
    apply or_congr (a i hi)
    apply or_congr
    · constructor
      · rintro ⟨j,k,lj,rk,ok⟩
        exact ⟨j,k,(l i j hi (ch _ _ hi (.inl lj)).1).mp lj,
          (r i k hi (ch _ _ hi (.inr (.inl rk))).1).mp rk,ok⟩
      · rintro ⟨j,k,lj,rk,ok⟩
        exact ⟨j,k,(l i j hi (ch' _ _ hi (.inl lj)).1).mpr lj,
          (r i k hi (ch' _ _ hi (.inr (.inl rk))).1).mpr rk,ok⟩
    · refine and_congr (q i hi) ?_
      constructor
      · intro uh j hj
        exact uh j ((h i j hi (ch' _ _ hi (.inr (.inr hj))).1).mpr hj)
      · intro uh j hj
        exact uh j ((h i j hi (ch _ _ hi (.inr (.inr hj))).1).mp hj)
  have s'' (i : V.obj) : V.mem i S' ↔ V.mem i D ∧ sharpTruthStep V A L R Q H S' i := by
    rw [s' i]
    exact ⟨fun ⟨hi,yes⟩ => ⟨hi,(lift i hi).mpr yes⟩,fun ⟨hi,yes⟩ => ⟨hi,(lift i hi).mp yes⟩⟩
  obtain rfl := sharp_tarski_unique rank ch s s''
  have read (i x : V.obj) (hi : V.mem i D) :
      (V.mem x U ∧ ∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d S) ↔
      (V.mem x U ∧ ∃ d, V.atPair Entry' (V.ordered i x) d ∧ V.mem d S) := by
    constructor
    · rintro ⟨hx,d,ed,hd⟩
      exact ⟨hx,d,(entry i x d hi hx ((s d).mp hd).1).mp ed,hd⟩
    · rintro ⟨hx,d,ed,hd⟩
      exact ⟨hx,d,(entry i x d hi hx ((s d).mp hd).1).mpr ed,hd⟩
  apply V.laws.ext
  intro B
  rw [w,w']
  exact ⟨fun ⟨i,hi,p⟩ => ⟨i,hi,fun x => (p x).trans (read i x hi)⟩,
    fun ⟨i,hi,p⟩ => ⟨i,hi,fun x => (p x).trans (read i x hi).symm⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
