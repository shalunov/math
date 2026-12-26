import SkolemHull16410

/-! Transfer both full axiom schemes and all the public fixed-cardinal
specifications. No assumption about external well-foundedness. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.Hull

theorem U.formula (p : Formula) {σ : ∀ N : Sets.{0}, Asn N → Asn N}
    (h : ∀ i, ∃ j, ∀ N s, σ N s i = s j) :
    U (fun N s => p.holds N.mem (σ N s)) := by
  induction p generalizing σ with
  | eq i j =>
    obtain ⟨a,ha⟩ := h i
    obtain ⟨b,hb⟩ := h j
    exact (U.eq (T.var a) (T.var b)).congr fun N s => by rw [Formula.holds,ha,hb]
  | mem i j =>
    obtain ⟨a,ha⟩ := h i
    obtain ⟨b,hb⟩ := h j
    exact (U.mem (T.var a) (T.var b)).congr fun N s => by rw [Formula.holds,ha,hb]
  | bot => exact ⟨.bot,fun _ _ => Iff.rfl⟩
  | imp a b u v => exact (u h).imp (v h)
  | all p ih =>
    simp only [Formula.holds]
    apply U.every
    apply ih
    rintro (_|i)
    · exact ⟨0,fun _ _ => rfl⟩
    · obtain ⟨a,ha⟩ := h i
      exact ⟨a+1,fun N s => ha N (fun j => s (j+1))⟩

macro "hull16410" : tactic => `(tactic|
  repeat first | apply U.mem | apply U.eq | apply U.iff | apply U.both | apply U.either
               | apply U.neg | apply U.imp | apply U.some | apply U.every
               | apply T.var | apply T.empty | apply T.omega | apply T.omegaOne
               | apply T.omegaTwo | apply T.K | apply T.app | apply T.pair
               | apply T.union | apply T.power)

theorem separate (p : Formula) : U (fun N s => ∀ a, ∃ b, ∀ x,
    N.mem x b ↔ N.mem x a ∧ p.holds N.mem (push x s)) := by
  hull16410
  apply U.formula
  rintro (_|i)
  · exact ⟨0,fun _ _ => rfl⟩
  · exact ⟨i+3,fun _ _ => rfl⟩

theorem replace (p : Formula) : U (fun N s => ∀ a,
    (∀ x, N.mem x a → ∃ y, p.holds N.mem (push y (push x s)) ∧
      ∀ z, p.holds N.mem (push z (push x s)) → z = y) →
    ∃ b, ∀ y, N.mem y b ↔ ∃ x, N.mem x a ∧ p.holds N.mem (push y (push x s))) := by
  apply U.every
  apply U.imp
  · apply U.every
    apply U.imp
    · hull16410
    apply U.some
    apply U.both
    · apply U.formula
      rintro (_|(_|i))
      · exact ⟨0,fun _ _ => rfl⟩
      · exact ⟨1,fun _ _ => rfl⟩
      · exact ⟨i+3,fun _ _ => rfl⟩
    apply U.every
    apply U.imp
    · apply U.formula
      rintro (_|(_|i))
      · exact ⟨0,fun _ _ => rfl⟩
      · exact ⟨2,fun _ _ => rfl⟩
      · exact ⟨i+4,fun _ _ => rfl⟩
    hull16410
  · hull16410
    apply U.formula
    rintro (_|(_|i))
    · exact ⟨1,fun _ _ => rfl⟩
    · exact ⟨0,fun _ _ => rfl⟩
    · exact ⟨i+4,fun _ _ => rfl⟩

theorem sentence (M : Sets.{0}) (P : Sets.{0} → Prop) (h : U (fun N _ => P N))
    (p : P M) : P (inner M) :=
  (transfer M h (fun _ => (inner M).empty)).mpr p

set_option maxHeartbeats 3000000 in
theorem laws (M : ZFCModel.{0}) : (inner M.toSets).ZFC where
  ext := sentence M.toSets (fun N => ∀ a b, (∀ x, N.mem x a ↔ N.mem x b) → a = b)
    (by hull16410) M.laws.ext
  empty_spec := sentence M.toSets (fun N => ∀ x, ¬N.mem x N.empty)
    (by hull16410) M.laws.empty_spec
  pair_spec := sentence M.toSets (fun N => ∀ a b x, N.mem x (N.pair a b) ↔ x = a ∨ x = b)
    (by hull16410) M.laws.pair_spec
  union_spec := sentence M.toSets (fun N => ∀ a x, N.mem x (N.sUnion a) ↔
    ∃ b, N.mem b a ∧ N.mem x b) (by hull16410) M.laws.union_spec
  power_spec := sentence M.toSets (fun N => ∀ a x, N.mem x (N.power a) ↔ N.sub x a)
    (by unfold Sets.sub; hull16410) M.laws.power_spec
  infinity := sentence M.toSets (fun N => N.inductiveSet N.omega ∧
    ∀ a, N.inductiveSet a → N.sub N.omega a)
    (by unfold Sets.inductiveSet Sets.succ Sets.singleton Sets.sub; hull16410) M.laws.infinity
  foundation := sentence M.toSets (fun N => ∀ a, a ≠ N.empty →
    ∃ b, N.mem b a ∧ ∀ x, N.mem x b → ¬ N.mem x a)
    (by unfold Ne; hull16410) M.laws.foundation
  separation := fun p s => (transfer M.toSets (separate p) s).mpr (M.laws.separation p _)
  replacement := fun p s => (transfer M.toSets (replace p) s).mpr (M.laws.replacement p _)
  application := sentence M.toSets (fun N => ∀ f x y, N.atPair f x y →
    (∀ z, N.atPair f x z → z = y) → N.app f x = y)
    (by unfold Sets.atPair Sets.ordered Sets.singleton; hull16410) M.laws.application
  choice := sentence M.toSets (fun N => ∀ a, ∃ b, N.Ordinal b ∧ N.Equinum a b)
    (by unfold Sets.Ordinal Sets.isTrans Sets.sub Sets.Equinum Sets.Map Sets.InjOn
          Sets.Onto Sets.atPair Sets.ordered Sets.singleton
        hull16410) M.laws.choice
  omegaOne_spec := sentence M.toSets (fun N => N.Next N.omega N.omegaOne)
    (by unfold Sets.Next Sets.Card Sets.Ordinal Sets.isTrans Sets.sub Sets.Equinum Sets.Map
          Sets.InjOn Sets.Onto Sets.atPair Sets.ordered Sets.singleton
        hull16410) M.laws.omegaOne_spec
  omegaTwo_spec := sentence M.toSets (fun N => N.Next N.omegaOne N.omegaTwo)
    (by unfold Sets.Next Sets.Card Sets.Ordinal Sets.isTrans Sets.sub Sets.Equinum Sets.Map
          Sets.InjOn Sets.Onto Sets.atPair Sets.ordered Sets.singleton
        hull16410) M.laws.omegaTwo_spec
  K_spec := sentence M.toSets (fun N => N.IsAleph N.omegaOne N.K)
    (by unfold Sets.IsAleph Sets.InfiniteCard Sets.Card Sets.Ordinal Sets.isTrans Sets.sub
          Sets.Equinum Sets.Map Sets.InjOn Sets.Onto Sets.atPair Sets.ordered Sets.singleton
        hull16410) M.laws.K_spec

def model (M : ZFCModel.{0}) : ZFCModel.{0} := ⟨inner M.toSets,laws M⟩

set_option maxHeartbeats 3000000 in
theorem gch {M : ZFCModel.{0}} (h : M.GCH) : (model M).GCH :=
  sentence M.toSets Sets.GCH
    (by unfold Sets.GCH Sets.Next Sets.InfiniteCard Sets.Card Sets.Ordinal Sets.isTrans Sets.sub
          Sets.Equinum Sets.Map Sets.InjOn Sets.Onto Sets.atPair Sets.ordered Sets.singleton
        hull16410) h

theorem small (M : ZFCModel.{0}) : CountableModel (model M) := by
  obtain ⟨e,he⟩ := (countable M.toSets).exists_eq_range ⟨_,empty M.toSets⟩
  have h (n) : e n ∈ carrier M.toSets := by rw [he]; exact ⟨n,rfl⟩
  refine ⟨fun n => ⟨_,h n⟩,?_⟩
  rintro ⟨x,hx⟩
  rw [he] at hx
  obtain ⟨n,rfl⟩ := hx
  exact ⟨n,rfl⟩

/-- Semantic relative consistency of GCH suffices. There is no
countability or transitivity requirement on the input witness. -/
theorem prepare (rel : ConZFC → Consistent (fun N => N.GCH)) : GCHPreparation := by
  intro M
  obtain ⟨N,h⟩ := rel ⟨M⟩
  exact ⟨model N,small N,gch h⟩

end IU16410.Hull
