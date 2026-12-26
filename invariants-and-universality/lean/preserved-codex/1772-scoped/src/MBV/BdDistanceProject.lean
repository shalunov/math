import MBV.FoJoin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 500000
noncomputable section
universe u
namespace MixedBV.Wood
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {P V W : Type u} [Preorder P]
local notation "B" => PosetRO P

namespace TreeMetric

/-- A row of the retraction assigns one projected vertex on each piece. -/
abbrev Projection (P V : Type u) [Preorder P] :=
  {r : V → PosetRO P // (⨆ x, r x) = ⊤ ∧ ∀ x y, x ≠ y → Disjoint (r x) (r y)}

/-- At an occupied address take its unique preimage. At every unoccupied
address inherit the parent's choice, using a fixed fallback at empty roots. -/
theorem project (par : W → W) (ht : W → ℕ) (x₀ : V) {f : V → W → B}
    (inj : ∀ x y i, x ≠ y → Disjoint (f x i) (f y i))
    (height : ∀ i, par i ≠ i → ht (par i) < ht i) :
    ∃ g : W → V → B, Functional g ∧ (∀ x i, f x i ≤ g i x) ∧
      ∀ i, par i ≠ i → ∀ x, g i x ≤ f x i ⊔ g (par i) x := by
  let root : Projection P V := by
    refine ⟨fun x => if x = x₀ then ⊤ else ⊥,top_unique (le_iSup_of_le x₀ (by simp)),?_⟩
    intro x y ne
    rcases eq_or_ne x x₀ with rfl|hn
    · simp [ne.symm]
    simp [hn]
  let empty (i : W) := (⨆ x, f x i)ᶜ
  have missing (x : V) (i : W) : Disjoint (f x i) (empty i) :=
    disjoint_iff_inf_le.mpr ((inf_le_inf (le_iSup (fun z => f z i) x) le_rfl).trans_eq
      inf_compl_eq_bot)
  let store (i : W) (r : Projection P V) : Projection P V := by
    refine ⟨fun x => f x i ⊔ (empty i ⊓ r.val x),?_,?_⟩
    · rw [iSup_sup_eq,← inf_iSup_eq,r.property.1,inf_top_eq]
      exact sup_compl_eq_top
    · intro x y ne
      rw [disjoint_sup_left,disjoint_sup_right,disjoint_sup_right]
      exact ⟨⟨inj x y i ne,(missing x i).mono_right inf_le_left⟩,
        ⟨(missing y i).symm.mono_left inf_le_left,
          (r.property.2 x y ne).mono inf_le_right inf_le_right⟩⟩
  let step (i : W) (prev : ∀ j, ht j < ht i → Projection P V) : Projection P V :=
    store i (if h : par i ≠ i then prev (par i) (height i h) else root)
  let wf : WellFounded (fun j i => ht j < ht i) := InvImage.wf ht wellFounded_lt
  let A := wf.fix (C := fun _ => Projection P V) step
  have eq (i : W) : A i = store i (if par i ≠ i then A (par i) else root) := by
    have h : A i = step i (fun j _ => A j) := wf.fix_eq _ _
    simpa only [step,dite_eq_ite] using h
  refine ⟨fun i => (A i).val,
    ⟨fun i => (A i).property.1,fun i => (A i).property.2⟩,?_,?_⟩
  · intro x i
    dsimp only
    rw [eq i]
    exact le_sup_left
  · intro i ne x
    dsimp only
    rw [eq i,ite_eq_left ne]
    exact sup_le_sup le_rfl inf_le_right

variable {G : BooleanSimpleGraph (PosetRO P) V} {H : BooleanSimpleGraph (PosetRO P) W}

/-- Adjacent addresses project to the same guest vertex or to an edge.
A child in the image has its parent there by the closure condition. -/
theorem project_edges (par : W → W) {f : V → W → B} {g : W → V → B}
    (gg : Functional g) (ext : ∀ x i, f x i ≤ g i x)
    (inherit : ∀ i, par i ≠ i → ∀ x, g i x ≤ f x i ⊔ g (par i) x)
    (tree : ∀ i j, H.bit i j ≠ ⊥ → par i = j ∨ par j = i)
    (closed : ∀ x i, par i ≠ i → f x i ≤ ⨆ y, f y (par i) ⊓ G.bit x y) :
    ∀ i j x y, x ≠ y → g i x ⊓ g j y ⊓ H.bit i j ≤ G.bit x y := by
  have up (i : W) (hne : par i ≠ i) (x y : V) (ne : x ≠ y) :
      g i x ⊓ g (par i) y ≤ G.bit x y := by
    apply (inf_le_inf (inherit i hne x) le_rfl).trans
    rw [inf_sup_right]
    apply sup_le
    · apply (inf_le_inf (closed x i hne) le_rfl).trans
      rw [iSup_inf_eq]
      apply iSup_le
      intro z
      rcases eq_or_ne z y with rfl|nz
      · exact inf_le_left.trans inf_le_right
      exact ((inf_le_inf (inf_le_left.trans (ext z _)) le_rfl).trans
        (disjoint_iff_inf_le.mp (gg.2 _ _ _ nz))).trans bot_le
    exact (disjoint_iff_inf_le.mp (gg.2 _ _ _ ne)).trans bot_le
  intro i j x y ne
  rcases eq_or_ne (H.bit i j) ⊥ with h|h
  · exact (inf_le_right.trans_eq h).trans bot_le
  have ij : i ≠ j := by
    intro e
    subst j
    exact h (H.loopless i)
  rcases tree i j h with a|a
  · subst j
    exact inf_le_left.trans (up i ij.symm x y ne)
  · subst i
    rw [G.symm x y, inf_comm (g (par j) x)]
    exact inf_le_left.trans (up j ij y x ne.symm)

#print axioms Projection
#print axioms project
#print axioms project_edges
end TreeMetric
end MixedBV.Wood
end
