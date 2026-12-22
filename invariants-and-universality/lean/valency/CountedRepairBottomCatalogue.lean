module

public import CountableComponentRepair

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

variable {N : Type u} {κ : Cardinal.{u}} (D : LabeledNameGraph N κ ℵ₀)

/-- At the bottom, a repaired set of visible names is interpreted as
first-sort tokens only. -/
def repairedBottomBag (b : Cardinal.{u}) (s : SmallSubset (visibleNames D b) ℵ₀) :
    SmallSubset (D.Token (bottomRank D)) (bottomRank D).value :=
  (bottomRank_value D).symm ▸
    smallImage (fun z : visibleNames D b => D.nameToken (bottomRank D) z.val) s

theorem repairedBottomBag_mem (b : Cardinal.{u}) (s : SmallSubset (visibleNames D b) ℵ₀) (z : N) :
    D.nameToken (bottomRank D) z ∈ (repairedBottomBag D b s).val ↔
      z ∈ Subtype.val '' s.val := by
  have H {r t : Cardinal.{u}} {X : Type u} (h : r = t) (u : SmallSubset X r) :
      (h ▸ u : SmallSubset X t).val = u.val := by subst t; rfl
  unfold repairedBottomBag
  rw [H]
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨y,hy,D.nameToken_injective _ he⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,rfl⟩

theorem repairedBottomBag_legal (b : Cardinal.{u}) (s : SmallSubset (visibleNames D b) ℵ₀) :
    repairedBottomBag D b s ∈ ExactBottomPool D b := by
  have H {r t : Cardinal.{u}} {X : Type u} (h : r = t) (u : SmallSubset X r) :
      (h ▸ u : SmallSubset X t).val = u.val := by subst t; rfl
  change (repairedBottomBag D b s).val ⊆ bottomTokenPool D b
  unfold repairedBottomBag
  rw [H]
  rintro _ ⟨z,_,rfl⟩
  exact ⟨z.val,z.property,rfl⟩

/-- The exact printed finite-exception bottom catalogue, in the actual
prefix model's token type. The bank is fixed before any guest and has
cardinality at most b. For each Wρ component with *finitely* many
finite-degree vertices, it contains a bag covering the full component
shell and having the exact D-neighbor token set at every such vertex.

No claim about the components with infinitely many finite-degree vertices
or the remaining Wρ covering number is included in this theorem. -/
theorem finite_ladder_repaired_bottom_catalogue (b : Cardinal.{u})
    (hb : ℵ₀ ≤ b) (hbκ : b < κ)
    (hSup : (⨆ j : ULift.{u} ℕ, ladderCard ℵ₀ j.down) = κ)
    (hN : Cardinal.mk (visibleNames D b) ≤ b) :
    ∃ B : CountedBags (D.Token (bottomRank D)) (bottomRank D).value b,
      (∀ s ∈ B.bank, s ∈ ExactBottomPool D b) ∧
      ∀ (V : Type u) (G : SimpleGraph V) (e : G ↪g D.graph)
        (_hLabel : ∀ y, D.label (e y) = valency G y) (_hEdge : GuestEdgeGuard D e)
        (x : V) (_hx : D.g (e x) ≤ (bottomRank D).value) (_hbEq : D.entry (e x) = b)
        (_hFinite : {y | y ∈ rankComponent D e (bottomRank D) x ∧ valency G y < ℵ₀}.Finite),
        ∃ s ∈ B.bank,
          (∀ y ∈ rankComponent D e (bottomRank D) x ∪
            boundary (G := G) (rankComponent D e (bottomRank D) x),
              D.nameToken (bottomRank D) (e y) ∈ s.val) ∧
          ∀ y ∈ rankComponent D e (bottomRank D) x, valency G y < ℵ₀ →
            ∀ z : N, D.graph.Adj (e y) z →
              (D.nameToken (bottomRank D) z ∈ s.val ↔ z ∈ e '' G.neighborSet y) := by
  have hLocal := finite_ladder_carrier_cover (θ := (ℵ₀ : Cardinal.{u})) (κ := κ)
    le_rfl hb hbκ hSup ℵ₀ le_rfl (visibleNames D b) hN
  obtain ⟨A,hA,hCov⟩ := hLocal
  let R := finiteRepairFamily (D.graph.induce (visibleNames D b)) A
  let B : CountedBags (D.Token (bottomRank D)) (bottomRank D).value b :=
    ⟨repairedBottomBag D b '' R,
      Cardinal.mk_image_le.trans (finiteRepairFamily_card _ A hb hN hA)⟩
  refine ⟨B,?_,?_⟩
  · rintro _ ⟨t,_,rfl⟩
    exact repairedBottomBag_legal D b t
  · intro V G e hLabel hEdge x hx hbEq hFinite
    have hBase (b' : Cardinal.{u}) (he : D.entry (e x) = b')
        (C : Set (SmallSubset (visibleNames D b') ℵ₀))
        (hC : ∀ s : SmallSubset (visibleNames D b') ℵ₀, ∃ t ∈ C, s.val ⊆ t.val) :
        ∃ t ∈ finiteRepairFamily (D.graph.induce (visibleNames D b')) C,
          e '' (rankComponent D e (bottomRank D) x ∪
              boundary (G := G) (rankComponent D e (bottomRank D) x)) ⊆ Subtype.val '' t.val ∧
          ∀ y ∈ rankComponent D e (bottomRank D) x, valency G y < ℵ₀ →
            (Subtype.val '' t.val) ∩ D.graph.neighborSet (e y) = e '' G.neighborSet y := by
      subst b'
      exact finite_component_bottom_repair D e hLabel hEdge x hx hFinite C hC
    obtain ⟨t,ht,htShell,htStars⟩ := hBase b hbEq A hCov
    refine ⟨repairedBottomBag D b t,⟨t,ht,rfl⟩,?_,?_⟩
    · intro y hy
      exact (repairedBottomBag_mem D b t (e y)).mpr (htShell ⟨y,hy,rfl⟩)
    · intro y hy hd z hAdj
      rw [repairedBottomBag_mem]
      constructor
      · intro h
        exact (htStars y hy hd) ▸ (show z ∈ (Subtype.val '' t.val) ∩ D.graph.neighborSet (e y) from ⟨h,hAdj⟩)
      · intro h
        exact (show z ∈ (Subtype.val '' t.val) ∩ D.graph.neighborSet (e y) from
          (htStars y hy hd).symm ▸ h).1

end
#print axioms finite_ladder_repaired_bottom_catalogue
end IU.ValencyUpper

