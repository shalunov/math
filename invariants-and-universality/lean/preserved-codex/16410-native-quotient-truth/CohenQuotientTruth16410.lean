import CohenGeneric
import IU11121Truth

/-! The Cohen stage of §16.4.10 on the existing ground-name quotient.
The filter is the actual filter on the printed Add(ω,K) conditions, not a
second generic or an ambient reinterpretation. This proves satisfaction
on the quotient, not yet the quotient's set-theoretic axioms or the
ground-name embedding. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU16410.CohenRealization
open IU11121.Forcing

/-- The exact printed poset, with stronger = larger graph, on the
original ground's own finite-condition predicate. -/
def addOrder (V : ZFCModel.{0}) : Order V.toSets where
  valid := V.AddCondition
  below p q := V.sub q p
  refl := fun _ _ _ h => h
  trans := fun _ _ _ h k z hz => h z (k z hz)

/-- One filter, with both the printed generic API and all the first-order
decision and failure tests needed by the quotient truth theorem. -/
def GenericOnAdd {V : ZFCModel.{0}} (F : GenericFilter V) :=
  Generic (addOrder V) {q | F.holds q}

/-- Interpret the same subset of the ground as a printed Cohen filter. -/
def toCohenFilter {V : ZFCModel.{0}} {G : Set V.obj}
    (g : Generic (addOrder V) G) : GenericFilter V where
  holds := fun q => q ∈ G
  condition := g.valid
  nonempty := g.nonempty
  weaker p q hp hq le := g.weaker p hp q ⟨g.valid p hp, hq, le⟩
  directed p q hp hq := by
    obtain ⟨r, hr, rp, rq⟩ := g.directed p hp q hq
    exact ⟨r, hr, rp.2.2, rq.2.2⟩
  meets D hD := by
    obtain ⟨q, hq, hqD⟩ := g.meets (d := D) (by
      intro p hp
      obtain ⟨r, hr, sub⟩ := hD.2 p hp
      exact ⟨r, hr, hD.1 r hr, hp, sub⟩)
    exact ⟨q, hqD, hq⟩

/-- Over any internally presented countable ground and below any of its
Cohen conditions, the concrete name quotient satisfies the truth lemma
on the very same generic used by §16.4.10. No well-foundedness of the
external membership relation is required. -/
theorem cohen_quotient_truth_below (V : ZFCModel.{0})
    (count : CountableModel V) {p : V.obj} (hp : V.AddCondition p) :
    ∃ (F : GenericFilter V) (g : GenericOnAdd F),
      F.holds p ∧
      ∀ (s : ℕ → V.obj) (φ : Formula),
        φ.holds g.mem (g.name ∘ s) ↔
          ∃ q, F.holds q ∧ Forces (addOrder V) s φ q := by
  let : Nonempty V.obj := ⟨V.empty⟩
  let : Countable V.obj := countable_iff_exists_surjective.mpr count
  obtain ⟨G, g, hG⟩ := generate (addOrder V) hp
  exact ⟨toCohenFilter g, g, hG, g.truth⟩

/-- Membership in a concrete quotient name is exactly an entry of that
ground name whose condition belongs to the printed filter. -/
theorem cohen_name_members {V : ZFCModel.{0}} (F : GenericFilter V)
    (g : GenericOnAdd F) (x : V.obj) (y : g.Domain) :
    g.mem y (g.name x) ↔
      ∃ z p, F.holds p ∧ V.atPair x z p ∧ g.name z = y :=
  g.members y x

/-- A formula holds in every truth-ready quotient through p exactly when
conditions forcing it are dense below p. The converse uses a new actual
Cohen filter through a failing refinement; it does not assume separative
completeness of the raw forcing predicate. This is the criterion for
proving axioms on the intended quotient, rather than an axiom of it. -/
theorem cohen_forcing_dense_iff_all_quotients (V : ZFCModel.{0})
    (count : CountableModel V) {p : V.obj}
    (s : ℕ → V.obj) (φ : Formula) :
    (∀ q, Refines (addOrder V) q p →
      ∃ r, Refines (addOrder V) r q ∧ Forces (addOrder V) s φ r) ↔
    ∀ (F : GenericFilter V) (g : GenericOnAdd F), F.holds p →
      φ.holds g.mem (g.name ∘ s) := by
  constructor
  · intro H F g hp
    exact (g.truth s φ).mpr (g.meet_below hp (g.decide s φ) H)
  · intro H q l
    by_cases ex : ∃ r, Refines (addOrder V) r q ∧ Forces (addOrder V) s φ r
    · exact ex
    · exfalso
      obtain ⟨F, g, hq, truth⟩ := cohen_quotient_truth_below V count l.1
      have hp := F.weaker _ _ hq l.2.1 l.2.2
      obtain ⟨r, hr, hφ⟩ := (truth s φ).mp (H F g hp)
      obtain ⟨w, hw, hwr, hwq⟩ := F.directed _ _ hr hq
      have wr : Refines (addOrder V) w r := ⟨F.condition _ hw, F.condition _ hr, hwr⟩
      have wq : Refines (addOrder V) w q := ⟨F.condition _ hw, F.condition _ hq, hwq⟩
      exact ex ⟨w, wq, monotone (addOrder V) s φ hφ wr⟩

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.addOrder
#print axioms IU16410.CohenRealization.toCohenFilter
#print axioms IU16410.CohenRealization.cohen_quotient_truth_below
#print axioms IU16410.CohenRealization.cohen_name_members
#print axioms IU16410.CohenRealization.cohen_forcing_dense_iff_all_quotients
