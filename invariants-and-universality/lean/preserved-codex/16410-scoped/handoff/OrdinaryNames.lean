import CohenNames

/-!
§16.4.10. Interpret an ordinary ground relation of pairs (x,p) as a
subset name in the regular-open completion used by the spectrum argument.
The generic filter meets only dense sets belonging to the ground trace.
-/

set_option autoImplicit false
set_option warningAsError true

universe u
namespace InvariantsUniversality.CohenSpectrum
open EastonGround Set

section Operations
variable {X P : Type u} [Preorder P]

def downP (A : Set P) : Set P := {p | ∃ q, p ≤ q ∧ q ∈ A}
def upP (A : Set P) : Set P := {p | ∃ q, q ≤ p ∧ q ∈ A}

def downRows (a : Set (X × P)) : Set (X × P) :=
  {z | ∃ q, z.2 ≤ q ∧ (z.1, q) ∈ a}

def upRows (a : Set (X × P)) : Set (X × P) :=
  {z | ∃ q, q ≤ z.2 ∧ (z.1, q) ∈ a}

theorem downP_lower (A : Set P) : IsLowerSet (downP A) := by
  rintro p q h ⟨r, hr, hm⟩
  exact ⟨r, h.trans hr, hm⟩

/-- Membership in the regularization of the downward closure of a row. -/
noncomputable def rawValue (a : Set (X × P)) (x : X) : PosetRO P :=
  regularOpenOfLower (downP {p | (x, p) ∈ a}) (downP_lower _)

theorem rawValue_graph (a : Set (X × P)) :
    {z : X × P | z.2 ∈ roSet (rawValue a z.1)} = (upRows (upRows (downRows a))ᶜ)ᶜ := by
  ext z
  rw [mem_ofPred, rawValue, mem_regularOpenOfLower]
  constructor
  · rintro h ⟨q, hq, no⟩
    exact no (h q hq)
  · intro h q hq
    exact Classical.byContradiction fun no => h ⟨q, hq, no⟩

end Operations

/-- Closure under ordinary ground set operations on the forcing order and
its products. Both order closures on a product keep its first coordinate fixed. -/
structure TraceClosure (V : GroundTrace.{u}) (P : Type u) [Preorder P] : Prop where
  oldP : V.old P
  fiber : ∀ {X : Type u}, V.old X → ∀ a ∈ V.subsets (X × P), ∀ x : X,
    {p | (x, p) ∈ a} ∈ V.subsets P
  complement : ∀ {X : Type u}, V.old X → ∀ a ∈ V.subsets X, aᶜ ∈ V.subsets X
  union : ∀ a ∈ V.subsets P, ∀ b ∈ V.subsets P, a ∪ b ∈ V.subsets P
  down : ∀ a ∈ V.subsets P, downP a ∈ V.subsets P
  up : ∀ a ∈ V.subsets P, upP a ∈ V.subsets P
  rowsDown : ∀ {X : Type u}, V.old X → ∀ a ∈ V.subsets (X × P),
    downRows a ∈ V.subsets (X × P)
  rowsUp : ∀ {X : Type u}, V.old X → ∀ a ∈ V.subsets (X × P),
    upRows a ∈ V.subsets (X × P)

def RawReads (V : GroundTrace.{u}) {P : Type u} [Preorder P] (G : Set P) : Prop :=
  ∀ {X : Type u}, V.old X → ∀ s : Set X, ∃ a ∈ V.subsets (X × P),
    ∀ x, x ∈ s ↔ ∃ p ∈ G, (x, p) ∈ a

section Truth
variable {V : GroundTrace.{u}} {P X : Type u} [Preorder P] {G : Set P}

theorem rawValue_old (closed : TraceClosure V P) (oldX : V.old X)
    {a : Set (X × P)} (ha : a ∈ V.subsets (X × P)) :
    {z : X × P | z.2 ∈ roSet (rawValue a z.1)} ∈ V.subsets (X × P) := by
  rw [rawValue_graph]
  have oldXP := V.prod oldX closed.oldP
  exact closed.complement oldXP _ (closed.rowsUp oldX _ (closed.complement oldXP _
    (closed.rowsUp oldX _ (closed.rowsDown oldX _ ha))))

/-- Either the filter hits the downward closure, or it meets a condition
whose entire cone avoids that closure. Directedness excludes the second
alternative whenever the filter meets the regularization. -/
theorem rawValue_read (closed : TraceClosure V P) (hG : IsUpperSet G)
    (dir : DirectedOn (· ≥ ·) G)
    (generic : ∀ D ∈ V.subsets P, (∀ p, ∃ q ≤ p, q ∈ D) → (D ∩ G).Nonempty)
    (oldX : V.old X) {a : Set (X × P)} (ha : a ∈ V.subsets (X × P)) (x : X) :
    (∃ p ∈ G, (x, p) ∈ a) ↔ ∃ p ∈ G, condition p ≤ rawValue a x := by
  let A := downP {p | (x, p) ∈ a}
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨p, hp, (condition_le_iff _ _).mpr ((mem_regularOpenOfLower _ _ _).mpr ?_)⟩
    exact fun q hq => ⟨q, le_rfl, p, hq, h⟩
  · rintro ⟨p, hp, h⟩
    have hreg := (mem_regularOpenOfLower _ _ _).mp ((condition_le_iff _ _).mp h)
    have hold : A ∈ V.subsets P := closed.down _ (closed.fiber oldX _ ha x)
    have hD := closed.union _ hold _ (closed.complement closed.oldP _ (closed.up _ hold))
    obtain ⟨q, hq, hqG⟩ := generic _ hD (by
      intro b
      by_cases hb : b ∈ upP A
      · obtain ⟨c, hc, hcA⟩ := hb
        exact ⟨c, hc, Or.inl hcA⟩
      · exact ⟨b, le_rfl, Or.inr hb⟩)
    rcases hq with ⟨r, hqr, hr⟩ | no
    · exact ⟨r, hG hqr hqG, hr⟩
    · obtain ⟨r, _, hrp, hrq⟩ := dir p hp q hqG
      obtain ⟨t, htr, ht⟩ := hreg r hrp
      exact (no ⟨t, htr.trans hrq, ht⟩).elim

theorem truth_of_raw (closed : TraceClosure V P) (hG : IsUpperSet G)
    (dir : DirectedOn (· ≥ ·) G)
    (generic : ∀ D ∈ V.subsets P, (∀ p, ∃ q ≤ p, q ∈ D) → (D ∩ G).Nonempty)
    (raw : RawReads V G) :
    ∀ {X : Type u}, V.old X → ∀ s : Set X, ∃ τ : SubsetName V X P,
      ∀ x, x ∈ s ↔ ∃ p ∈ G, condition p ≤ τ.val x := by
  intro X oldX s
  obtain ⟨a, ha, hread⟩ := raw oldX s
  exact ⟨⟨rawValue a, rawValue_old closed oldX ha⟩,
    fun x => (hread x).trans (rawValue_read closed hG dir generic oldX ha x)⟩

end Truth

#print axioms rawValue_graph
#print axioms rawValue_old
#print axioms rawValue_read
#print axioms truth_of_raw
end InvariantsUniversality.CohenSpectrum
