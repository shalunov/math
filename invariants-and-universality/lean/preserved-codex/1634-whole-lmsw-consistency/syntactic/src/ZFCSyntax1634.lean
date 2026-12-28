import Codes1634

/-! A syntactic presentation of ZFC in the exact definitional language
of IU16410. An index and the finite substitution in the tableau specify a
particular instance. Both schemes use the pure membership syntax. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace IU1634.Syntax
open IU16410 IU16410.Hull

inductive Scheme where
  | ext | empty | pair | union | power | infinity | foundation
  | separation (p : Formula) | replacement (p : Formula)
  | application | choice | omegaOne | omegaTwo | K

def law : Scheme → Pred
  | .ext => fun M _ => ∀ a b, (∀ x, M.mem x a ↔ M.mem x b) → a = b
  | .empty => fun M _ => ∀ x, ¬M.mem x M.empty
  | .pair => fun M _ => ∀ a b x, M.mem x (M.pair a b) ↔ x = a ∨ x = b
  | .union => fun M _ => ∀ a x, M.mem x (M.sUnion a) ↔ ∃ b, M.mem b a ∧ M.mem x b
  | .power => fun M _ => ∀ a x, M.mem x (M.power a) ↔ M.sub x a
  | .infinity => fun M _ => M.inductiveSet M.omega ∧ ∀ a, M.inductiveSet a → M.sub M.omega a
  | .foundation => fun M _ => ∀ a, a ≠ M.empty → ∃ b, M.mem b a ∧ ∀ x, M.mem x b → ¬M.mem x a
  | .separation p => fun M s => ∀ a, ∃ b, ∀ x, M.mem x b ↔
      M.mem x a ∧ p.holds M.mem (push x s)
  | .replacement p => fun M s => ∀ a,
      (∀ x, M.mem x a → ∃ y, p.holds M.mem (push y (push x s)) ∧
        ∀ z, p.holds M.mem (push z (push x s)) → z = y) →
      ∃ b, ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ p.holds M.mem (push y (push x s))
  | .application => fun M _ => ∀ f x y, M.atPair f x y →
      (∀ z, M.atPair f x z → z = y) → M.app f x = y
  | .choice => fun M _ => ∀ a, ∃ b, M.Ordinal b ∧ M.Equinum a b
  | .omegaOne => fun M _ => M.Next M.omega M.omegaOne
  | .omegaTwo => fun M _ => M.Next M.omegaOne M.omegaTwo
  | .K => fun M _ => M.IsAleph M.omegaOne M.K

def sepCode (p : Formula) : Code (law (.separation p)) := by
  simp only [law]
  quote1634
  apply (Code.embed (push 0 (fun i => i+3)) p).changeTo
  intro M s
  apply Iff.of_eq
  congr 1
  funext i
  cases i <;> rfl

def repCode (p : Formula) : Code (law (.replacement p)) := by
  simp only [law]
  apply Code.every
  apply Code.imp
  · apply Code.every
    apply Code.imp
    · quote1634
    apply Code.some
    apply Code.both
    · apply (Code.embed (push 0 (push 1 (fun i => i+3))) p).changeTo
      intro M s
      apply Iff.of_eq
      congr 1
      funext i
      rcases i with _|(_|_) <;> rfl
    apply Code.every
    apply Code.imp
    · apply (Code.embed (push 0 (push 2 (fun i => i+4))) p).changeTo
      intro M s
      apply Iff.of_eq
      congr 1
      funext i
      rcases i with _|(_|_) <;> rfl
    quote1634
  · quote1634
    apply (Code.embed (push 1 (push 0 (fun i => i+4))) p).changeTo
    intro M s
    apply Iff.of_eq
    congr 1
    funext i
    rcases i with _|(_|_) <;> rfl

def lawCode : (i : Scheme) → Code (law i)
  | .separation p => sepCode p
  | .replacement p => repCode p
  | .ext => by simp only [law]; quote1634
  | .empty => by simp only [law]; quote1634
  | .pair => by simp only [law]; quote1634
  | .union => by simp only [law]; quote1634
  | .power => by simp only [law,Sets.sub]; quote1634
  | .infinity => by simp only [law,Sets.inductiveSet,Sets.succ,Sets.singleton,Sets.sub]; quote1634
  | .foundation => by simp only [law,Ne]; quote1634
  | .application => by simp only [law,Sets.atPair,Sets.ordered,Sets.singleton]; quote1634
  | .choice => by
      simp only [law,Sets.Ordinal,Sets.isTrans,Sets.sub,Sets.Equinum,Sets.Map,Sets.InjOn,Sets.Onto,
        Sets.atPair,Sets.ordered,Sets.singleton]
      quote1634
  | .omegaOne => by
      simp only [law,Sets.Next,Sets.Card,Sets.Ordinal,Sets.isTrans,Sets.sub,Sets.Equinum,
        Sets.Map,Sets.InjOn,Sets.Onto,Sets.atPair,Sets.ordered,Sets.singleton]
      quote1634
  | .omegaTwo => by
      simp only [law,Sets.Next,Sets.Card,Sets.Ordinal,Sets.isTrans,Sets.sub,Sets.Equinum,
        Sets.Map,Sets.InjOn,Sets.Onto,Sets.atPair,Sets.ordered,Sets.singleton]
      quote1634
  | .K => by
      simp only [law,Sets.IsAleph,Sets.InfiniteCard,Sets.Card,Sets.Ordinal,Sets.isTrans,Sets.sub,
        Sets.Equinum,Sets.Map,Sets.InjOn,Sets.Onto,Sets.atPair,Sets.ordered,Sets.singleton]
      quote1634

def zfc : Theory := fun p => ∃ i, (lawCode i).test = p

theorem models_zfc (M : Sets.{0}) : Models M zfc ↔ M.ZFC := by
  constructor
  · intro h
    have f (i : Scheme) (s : Asn M) : law i M s :=
      ((lawCode i).correct M s).mp (h _ ⟨i,rfl⟩ s)
    let v : Asn M := fun _ => M.empty
    exact ⟨f .ext v,f .empty v,f .pair v,f .union v,f .power v,f .infinity v,f .foundation v,
      fun p => f (.separation p),fun p => f (.replacement p),f .application v,f .choice v,
      f .omegaOne v,f .omegaTwo v,f .K v⟩
  · rintro h _ ⟨i,rfl⟩ s
    apply ((lawCode i).correct M s).mpr
    cases i with
    | ext => exact h.ext
    | empty => exact h.empty_spec
    | pair => exact h.pair_spec
    | union => exact h.union_spec
    | power => exact h.power_spec
    | infinity => exact h.infinity
    | foundation => exact h.foundation
    | separation p => exact h.separation p s
    | replacement p => exact h.replacement p s
    | application => exact h.application
    | choice => exact h.choice
    | omegaOne => exact h.omegaOne_spec
    | omegaTwo => exact h.omegaTwo_spec
    | K => exact h.K_spec

theorem con_zfc : Con zfc ↔ IU16410.ConZFC := by
  rw [con_iff]
  exact ⟨fun ⟨M,h⟩ => ⟨⟨M,(models_zfc M).mp h⟩⟩,
    fun ⟨M⟩ => ⟨M.toSets,(models_zfc _).mpr M.laws⟩⟩

def withSentence (φ : Test) : Theory := fun p => zfc p ∨ φ = p

theorem con_sentence {P : Sets.{0} → Prop} (d : Code (fun N _ => P N)) :
    Con (withSentence d.test) ↔ Consistent (fun N => P N.toSets) := by
  rw [con_iff]
  constructor
  · rintro ⟨M,h⟩
    have m : M.ZFC := (models_zfc _).mp fun p hp => h p (.inl hp)
    let v : Asn M := fun _ => M.empty
    exact ⟨⟨M,m⟩,(d.correct M v).mp (h _ (.inr rfl) v)⟩
  · rintro ⟨M,h⟩
    refine ⟨M.toSets,?_⟩
    rintro p (hp|rfl) s
    · exact (models_zfc _).mpr M.laws p hp s
    · exact (d.correct _ s).mpr h

end IU1634.Syntax
