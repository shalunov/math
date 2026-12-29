import PFJ.Statements

noncomputable section
open MeasureTheory Set
open scoped Classical
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41

namespace PFJ

variable {a b : Degree} {k : ℕ} {A B : Set Degree} {P : Set Cantor}
  {S T U : Finset Cantor} {e f : Bool}

theorem Inside.sub {S T : Finset Cantor} (ht : Inside T P) (h : S ⊆ T) :
    Inside S P := fun _ hx => ht (h hx)

theorem flag_low (hab : a ≼ b) (e : Bool) : a ≼ flagBase a b e := by
  cases e
  · exact Below.refl _
  · exact hab

theorem flag_high (hab : a ≼ b) (e : Bool) : flagBase a b e ≼ b := by
  cases e
  · exact hab
  · exact Below.refl _

theorem flagged_union (hab : a ≼ b) (S T : Finset Cantor) (e f : Bool) :
    D a b (S ∪ T) (e || f) = dj (D a b S e) (D a b T f) := by
  apply below_ext
  intro z
  have h : flagBase a b (e || f) ≼ z ↔ flagBase a b e ≼ z ∧ flagBase a b f ≼ z := by
    cases e <;> cases f <;> simp only [Bool.false_or, Bool.true_or, flagBase, Bool.false_eq_true,
      ite_false, ite_true] <;> exact
      ⟨fun g => ⟨by first | exact g | exact hab.trans g, by first | exact g | exact hab.trans g⟩,
        fun g => by first | exact g.1 | exact g.2⟩
  simp only [D, dj_below, face_below, Finset.mem_union, h]
  exact ⟨fun g => ⟨⟨g.1.1,fun x hx => g.2 x (.inl hx)⟩,⟨g.1.2,fun x hx => g.2 x (.inr hx)⟩⟩,
    fun g => ⟨⟨g.1.1,g.2.1⟩,fun x hx => hx.elim (g.1.2 x) (g.2.2 x)⟩⟩

theorem raise_flag (hab : a ≼ b) (hc : b ≼ face a S) : face a S = face b S :=
  (mono_face hab (Finset.Subset.refl S)).antisymm
    (face_below.mpr ⟨hc, fun _ hx => point_le_face a hx⟩)

namespace Pattern

theorem subset_of_below (p : Pattern a b k A B P) (hab : a ≼ b)
    (hs : Inside S P) (ht : Inside T P) (h : D a b S e ≼ D a b T f) : S ⊆ T := by
  intro x hx
  by_contra hn
  exact p.separates T ht x (hs hx) hn
    (((point_le_face _ hx).trans h).trans (mono_face (flag_high hab f) (Finset.Subset.refl T)))

theorem equal_support (p : Pattern a b k A B P) (hab : a ≼ b)
    (hs : Inside S P) (ht : Inside T P) (h : D a b S e = D a b T f) : S = T :=
  Finset.Subset.antisymm
    (p.subset_of_below (e := e) (f := f) hab hs ht (h ▸ Below.refl _))
    (p.subset_of_below (e := f) (f := e) hab ht hs (h ▸ Below.refl _))

theorem flag_unique (p : Pattern a b k A B P) (hab : a ≼ b) (hne : a ≠ b)
    (hs : Inside S P) (he : Admissible k S e) (hf : Admissible k S f)
    (h : D a b S e = D a b S f) : e = f := by
  have hsmall : S.card < k → face a S = face b S → False := by
    intro hk heq
    have hm : Meet (face a S) (face b ∅) (face a (S ∩ ∅)) :=
      p.meets S ∅ false true hs (by simp [Inside]) (.inr hk) (.inl rfl)
    simp only [Finset.inter_empty, face_empty] at hm
    exact hne (hab.antisymm ((hm b).mpr ⟨heq.symm ▸ le_face b S, Below.refl b⟩))
  cases e <;> cases f
  · rfl
  · exact False.elim (hsmall (he.resolve_left Bool.false_ne_true) h)
  · exact False.elim (hsmall (hf.resolve_left Bool.false_ne_true) h.symm)
  · rfl

theorem cubes (p : Pattern a b k A B P) (hab : a ≼ b) : Cubes a k P := by
  intro U hu hk S T hs ht
  have hS := Inside.sub hu hs
  have hT := Inside.sub hu ht
  refine ⟨fun h => p.equal_support (e := false) (f := false) hab hS hT h, union_face a S T, ?_⟩
  by_cases s : S.card < k
  · by_cases t : T.card < k
    · exact p.meets S T false false hS hT (.inr s) (.inr t)
    · have ht' := raise_flag hab (p.carries T hT (Nat.le_of_not_lt t))
      rw [ht']
      exact p.meets S T false true hS hT (.inr s) (.inl rfl)
  · by_cases t : T.card < k
    · have hs' := raise_flag hab (p.carries S hS (Nat.le_of_not_lt s))
      rw [hs']
      exact p.meets S T true false hS hT (.inl rfl) (.inr t)
    · have eqS := Finset.eq_of_subset_of_card_le hs (by omega)
      have eqT := Finset.eq_of_subset_of_card_le ht (by omega)
      rw [eqS,eqT,Finset.inter_self]
      exact meet_self _

theorem witness {F : Degree → Degree} (p : Pattern a b k {d | F d = F a} {d | F d = F b} P)
    (hab : a ≼ b) (hk : 2 ≤ k) : Witness F a k (F b) P := by
  refine ⟨p.inhabited,p.perfect,p.cubes hab,?_,?_⟩
  · intro S hS hs
    by_cases hn : S.Nonempty
    · exact p.lower S hS hn hs
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, face_empty]
  · intro S hS hs
    rw [raise_flag hab (p.carries S hS hs)]
    exact p.upper S hS (Finset.card_pos.mp (by omega))

end Pattern

theorem cantor_uncountable : ¬ (Set.univ : Set Cantor).Countable := by
  intro h
  obtain ⟨g,hg⟩ := h.exists_eq_range Set.univ_nonempty
  obtain ⟨n,hn⟩ := (show (fun i => !(g i i)) ∈ range g by rw [← hg]; exact Set.mem_univ _)
  have hn' : g n n = !(g n n) := congrFun hn n
  cases hbit : g n n <;> simp [hbit] at hn'

theorem perfect_uncountable (hp : Perfect P) (hn : P.Nonempty) : ¬ P.Countable := by
  let :=  TopologicalSpace.upgradeIsCompletelyMetrizable Cantor
  obtain ⟨g, hg, _, hi⟩ := hp.exists_nat_bool_injection hn
  have hsub : (Set.univ : Set Cantor) ⊆ g ⁻¹' P := fun x _ => hg (Set.mem_range_self x)
  exact fun hc => cantor_uncountable ((hc.preimage hi).mono hsub)

theorem spectrum_subset (F : Degree → Degree) (a : Degree) (k : ℕ) :
    J F a k ⊆ F '' cone a := by
  rintro c ⟨P,h⟩
  have hinf : P.Infinite := fun hp => perfect_uncountable h.perfect h.inhabited hp.countable
  obtain ⟨U,hU,hk⟩ := hinf.exists_subset_card_eq k
  exact ⟨face a U, le_face _ _, h.large U hU hk.ge⟩

theorem Realizes.exactImage {F : Degree → Degree} (h : Realizes F a) : ExactImage F a := by
  intro k hk
  apply Set.Subset.antisymm (spectrum_subset F a k)
  rintro _ ⟨b,hb,rfl⟩
  obtain ⟨P,hP,_⟩ := h b hb k hk
  exact ⟨P,hP⟩

end PFJ
