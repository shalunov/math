import IU321Realize
import IU321Arity

open IU321 Function Set

/-! Type-level boundary checks for the actual statement. -/

#check IU321.common_mixed_from_ordinals
#check IU321.mixed_on_same_copy
#print IU321.OrdinalCopy
#print IU321.MixedBorel
#print IU321.equalArrays
#print IU321.MixedOn
#print IU321.PreservesShapes
#print IU321.BorelLift
#print IU321.OrdinalBorel
#print IU321.shape
#print IU321.block
#print IU321.joint
#print IU321.probe
#check IU321.ordinalCopy_of_positive
#check IU321.realize_borel_equivalence
#check IU321.finite_on_copies

#print axioms IU321.common_mixed_from_ordinals
#print axioms IU321.mixed_on_same_copy
#print axioms IU321.probe_borel
#print axioms IU321.compress
#print axioms IU321.shape_pullback_iff
#print axioms IU321.borelLift_iff_graph
#print axioms IU321.measurableSet_valid
#print axioms IU321.mixedBorel_iff_relative
#print axioms IU321.realize_borel_equivalence
#print axioms IU321.finite_on_copies

/-- The first-occurrence construction also works in an empty carrier. -/
example (x y : Fin 0 ⊕ Fin 0 → Empty) :
    ∃ (p : Pattern 0 0) (a b : Fin p.k ↪ Empty), x = a ∘ p.π ∧ y = b ∘ p.π :=
  compress x y (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun z => (x z).elim)

/-- Distinct tags and arities, with a repetition across sides. -/
example {Y : Type*} (f : ∀ b : Bool, (Fin (if b then 1 else 2) ↪ X) → Y)
    {e : Xh ↪ X} (h : MixedOn (fun b : Bool => if b then 1 else 2) f e)
    (s s' : Fin 1 ↪ Xh) (t t' : Fin 2 ↪ Xh)
    (hr : s 0 = t 1) (hs : shape (joint s t) = shape (joint s' t')) :
    s' 0 = t' 1 ∧
    (f true (s.trans e) = f false (t.trans e) ↔ f true (s'.trans e) = f false (t'.trans e)) :=
  ⟨(same_kernel hs (.inl 0) (.inr 1)).mp hr, h true false s s' t t' hs⟩

/-- The test family can have zero arguments, and no measurable structure on Y. -/
example {Y : Type*} (f : ∀ _ : ℕ, (Fin 0 ↪ X) → Y) (ord : OrdinalCopy.{0,0})
    (h : MixedBorel (fun _ => 0) f) :
    ∃ e, BorelLift e ∧ PreservesShapes e ∧ MixedOn (fun _ => 0) f e :=
  common_mixed_from_ordinals _ f ord h

#print IU321.ArityOrdinalCopy
#check IU321.arity_roster
#check IU321.ordinalCopy_of_arity
#print axioms IU321.arity_roster
#print axioms IU321.ordinalCopy_of_arity

/- The arity-indexed ordinal clause suffices even when the original
countable family and target live in larger universes. -/
universe u v w
example {I : Type u} {Y : Type v} [Countable I] (n : I → ℕ)
    (f : ∀ i, (Fin (n i) ↪ X) → Y) (ord : ArityOrdinalCopy.{w}) (hf : MixedBorel n f) :
    ∃ e : Xh ↪ X, BorelLift e ∧ PreservesShapes e ∧ MixedOn n f e :=
  common_mixed_from_ordinals n f (ordinalCopy_of_arity ord) hf
