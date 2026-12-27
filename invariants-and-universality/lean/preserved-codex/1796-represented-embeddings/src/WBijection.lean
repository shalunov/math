import ActualSecondSignedDTwo

/-!
# A Boolean-valued graph on arbitrary well-founded names

The powerset of the checked ordinal b is expressed by the predicate
that a name is a subset of the checked ordinal b. All five clauses of
the graph formula quantify over arbitrary names.
-/

namespace FixedCardinal

open EastonBV EastonBV.Name

universe u

noncomputable section

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Boolean truth value that F is a bijection from the checked ordinal a
onto the powerset of the checked ordinal b. The clauses require every
member of F to be a correctly typed ordered pair, then totality,
single-valuedness, injectivity and surjectivity. -/
def powerBijectionValue (a b : Ordinal.{u}) (F : Name B) : B :=
  (⨅ z : Name B, mem z F ⇨ ⨆ x : Name B, ⨆ y : Name B,
    mem x (check (ordPreset a)) ⊓ sub y (check (ordPreset b)) ⊓ beq z (namedPair x y)) ⊓
  (⨅ x : Name B, mem x (check (ordPreset a)) ⇨ ⨆ y : Name B,
    sub y (check (ordPreset b)) ⊓ mem (namedPair x y) F) ⊓
  (⨅ x : Name B, ⨅ y : Name B, ⨅ z : Name B, (mem (namedPair x y) F ⊓ mem (namedPair x z) F) ⇨ beq y z) ⊓
  (⨅ x : Name B, ⨅ y : Name B, ⨅ z : Name B, (mem (namedPair x y) F ⊓ mem (namedPair z y) F) ⇨ beq x z) ⊓
  (⨅ y : Name B, sub y (check (ordPreset b)) ⇨ ⨆ x : Name B,
    mem x (check (ordPreset a)) ⊓ mem (namedPair x y) F)

private theorem common_name (x y z : Name B) : beq x y ⊓ beq x z ≤ beq y z := by
  rw [beq_symm x y]
  exact beq_trans _ _ _

/-- On any nonzero Boolean region, a shared first coordinate forces
matching indices, hence equal second coordinates. -/
private theorem coordinate_unique {I : Type u} (s t : I → Name B)
    (hd : ∀ i j, i ≠ j → beq (s i) (s j) = ⊥) (x y z : Name B) :
    (⨆ i, beq x (s i) ⊓ beq y (t i)) ⊓ (⨆ j, beq x (s j) ⊓ beq z (t j)) ≤ beq y z := by
  rw [iSup_inf_eq]
  apply iSup_le
  intro i
  rw [inf_iSup_eq]
  apply iSup_le
  intro j
  by_cases hij : i = j
  · subst j
    exact (inf_le_inf inf_le_right inf_le_right).trans (by
      rw [beq_symm y (t i), beq_symm z (t i)]
      exact common_name _ _ _)
  · exact (inf_le_inf inf_le_left inf_le_left).trans
      ((common_name _ _ _).trans ((hd i j hij).le.trans bot_le))

private theorem ordinal_membership (a : Ordinal.{u}) (x : Name B) :
    mem x (check (ordPreset a)) = ⨆ i, beq x (check (ordLabel a i)) := by
  rw [check_ordPreset]
  simp only [mem, idx, weight, item, top_inf_eq]

private theorem graph_membership {a : Ordinal.{u}} (f : a.ToType → Name B) (z : Name B) :
    mem z (indexedGraph (ordLabel a) f (fun _ => ⊤)) =
      ⨆ i, beq z (namedPair (check (ordLabel a i)) (f i)) := by
  simp only [mem, indexedGraph, idx, weight, item, top_inf_eq]

/-- Turn a separating family covering all subset names into a single
well-founded name for its graph. -/
theorem graph_bijection {a b : Ordinal.{u}} (f : a.ToType → Name B)
    (hf : ∀ i, sub (f i) (check (ordPreset b)) = ⊤)
    (hd : ∀ i j, i ≠ j → beq (f i) (f j) = ⊥)
    (hs : ∀ x : Name B, sub x (check (ordPreset b)) ≤ ⨆ i, beq (f i) x) :
    ∃ F : Name B, powerBijectionValue a b F = ⊤ := by
  classical
  let s : a.ToType → Name B := fun i => check (ordLabel a i)
  let F := indexedGraph (ordLabel a) f (fun _ => ⊤)
  have hsep (i j : a.ToType) (h : i ≠ j) : beq (s i) (s j) = ⊥ := by
    unfold s
    rw [check_beq, ite_eq_right (mt (ordLabel_inj a i j) h)]
  have hm (i : a.ToType) : mem (s i) (check (ordPreset a)) = ⊤ := by
    rw [ordinal_membership]
    exact top_unique (le_iSup_of_le i (beq_refl (s i)).ge)
  have hpair (x y : Name B) :
      mem (namedPair x y) F = ⨆ i, beq x (s i) ⊓ beq y (f i) := by
    unfold F
    rw [graph_membership]
    simp only [s, pair_eq]
  have hflip (x y : Name B) :
      mem (namedPair x y) F = ⨆ i, beq y (f i) ⊓ beq x (s i) := by
    rw [hpair]
    exact iSup_congr fun _ => inf_comm _ _
  refine ⟨F, top_unique ?_⟩
  simp only [powerBijectionValue, le_inf_iff, le_iInf_iff, le_himp_iff, top_inf_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro z
    unfold F
    rw [graph_membership]
    refine iSup_le fun i => le_iSup_of_le (s i) (le_iSup_of_le (f i) ?_)
    rw [hm, hf, top_inf_eq, top_inf_eq]
  · intro x
    rw [ordinal_membership]
    refine iSup_le fun i => le_iSup_of_le (f i) ?_
    rw [hf, top_inf_eq, hpair]
    exact le_iSup_of_le i (by rw [beq_refl, inf_top_eq])
  · intro x y z
    rw [hpair, hpair]
    exact coordinate_unique s f hsep x y z
  · intro x y z
    rw [hflip, hflip]
    exact coordinate_unique f s hd y x z
  · intro y
    refine (hs y).trans (iSup_le fun i => le_iSup_of_le (s i) ?_)
    rw [hm, top_inf_eq, hpair]
    exact le_iSup_of_le i (by rw [beq_refl, top_inf_eq, beq_symm])

end

end FixedCardinal
