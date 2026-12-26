import DetData
import IUBorelCategoryStock

/-! §8.10.1, lines 1532–1533 and 1623–1624. Apply the public Borel
category test on each of the two nonmeagre sides of an invariant set. -/

namespace IU8101
open Set TopologicalSpace InvariantsUniversality.BorelCategory

universe u

theorem open_piece {Y : Type u} [TopologicalSpace Y] [PolishSpace Y]
    {A : Set Y} (ha : BaireMeasurableSet A) (hn : ¬IsMeagre A) :
    ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ IsMeagre (Aᶜ ∩ U) := by
  obtain ⟨B, _, h0, hb⟩ := exists_countable_basis Y
  have hn' : ¬IsMeagre (Aᶜᶜ ∩ univ) := by simpa only [compl_compl, inter_univ] using hn
  obtain ⟨U, _, hu⟩ := (complement_test hb h0 ha.compl isOpen_univ).mp hn'
  exact ⟨U.val, hb.isOpen U.property, nonempty_iff_ne_empty.mpr
    (fun e => h0 (e ▸ U.property)), hu⟩

variable {X : ℕ → Type u} [∀ i, MeasurableSpace (X i)] [∀ i, TopologicalSpace (X i)]
  [∀ i, BorelSpace (X i)] [∀ i, PolishSpace (X i)] [∀ i, Nonempty (X i)]
  (E : ∀ i, CBER (X i))

theorem choose_tests : Nonempty (Tests E) := by
  have local_choice (i : ℕ) : ∃ A U V : Set (X i),
      MeasurableSet A ∧ Invariant (E i) A ∧ IsOpen U ∧ U.Nonempty ∧
      IsOpen V ∧ V.Nonempty ∧ IsMeagre (Aᶜ ∩ U) ∧
      (i ∈ exceptions E → IsMeagre (A ∩ V)) ∧
      (i ∉ exceptions E → A = univ ∧ U = univ) := by
    by_cases hi : i ∈ exceptions E
    · have hex : ∃ A : Set (X i), MeasurableSet A ∧ Invariant (E i) A ∧
          ¬IsMeagre A ∧ ¬IsMeagre Aᶜ := by
        by_contra h
        apply hi
        intro A hA hInv
        exact or_iff_not_imp_left.mpr fun hm => Classical.byContradiction fun hc =>
          h ⟨A,hA,hInv,hm,hc⟩
      obtain ⟨A,hA,hInv,hm,hc⟩ := hex
      obtain ⟨U,ho,hu,hgood⟩ := open_piece hA.baireMeasurableSet hm
      obtain ⟨V,hp,hv,hbad⟩ := open_piece hA.compl.baireMeasurableSet hc
      rw [compl_compl] at hbad
      exact ⟨A,U,V,hA,hInv,ho,hu,hp,hv,hgood,fun _ => hbad,fun h => (h hi).elim⟩
    · refine ⟨univ,univ,univ,MeasurableSet.univ,fun _ _ _ => Iff.rfl,
        isOpen_univ,univ_nonempty,isOpen_univ,univ_nonempty,?_,
        fun h => (hi h).elim,fun _ => ⟨rfl,rfl⟩⟩
      rw [compl_univ, inter_univ]
      exact IsMeagre.empty
  choose A U V hA hinv ho hu hp hv hgood hbad hall using local_choice
  exact ⟨⟨A,U,V,hA,hinv,ho,hu,hp,hv,hgood,hbad,hall⟩⟩

#print axioms open_piece
#print axioms choose_tests
end IU8101
