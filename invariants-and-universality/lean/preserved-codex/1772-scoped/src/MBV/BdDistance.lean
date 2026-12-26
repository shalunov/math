import MBV.BdDistanceProject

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
variable {G : BooleanSimpleGraph (PosetRO P) V} {H : BooleanSimpleGraph (PosetRO P) W}
  {f : V → W → PosetRO P}

/-- Total functional tables carrying each edge to an edge or a single
vertex carry every finite path to one of no greater length. -/
theorem carry (ff : Functional f)
    (step : ∀ x y i j, i ≠ j → f x i ⊓ f y j ⊓ G.bit x y ≤ H.bit i j)
    (x y : V) (i j : W) (n : ℕ) :
    f x i ⊓ f y j ⊓ nearBy G.bit n x y ≤ nearBy H.bit n i j := by
  induction n generalizing x y i j with
  | zero =>
    rw [nearBy,nearBy]
    rcases eq_or_ne i j with rfl|hij
    · rw [ite_eq_left rfl]
      exact le_top
    rcases eq_or_ne x y with rfl|hxy
    · exact ((inf_le_left.trans (disjoint_iff_inf_le.mp (ff.2 _ _ _ hij))).trans bot_le)
    rw [ite_eq_right hxy,inf_bot_eq]
    exact bot_le
  | succ n ih =>
    have via (z : V) (k : W) (c : B) (hx : c ≤ f x i) (hy : c ≤ f y j) (hz : c ≤ f z k)
        (edge : c ≤ G.bit x z) (tail : c ≤ nearBy G.bit n z y) :
        c ≤ nearBy H.bit (n+1) i j := by
      have path := (le_inf (le_inf hz hy) tail).trans (ih z y k j)
      rw [nearBy]
      rcases eq_or_ne i k with rfl|hn
      · exact path.trans le_sup_left
      exact le_sup_of_le_right (le_iSup_of_le k
        (le_inf ((le_inf (le_inf hx hz) edge).trans (step x z i k hn)) path))
    rw [nearBy,inf_sup_left]
    apply sup_le
    · rw [nearBy]
      exact (ih x y i j).trans le_sup_left
    rw [inf_iSup_eq]
    apply iSup_le
    intro z
    let c := f x i ⊓ f y j ⊓ (G.bit x z ⊓ nearBy G.bit n z y)
    calc
      c = c ⊓ (⨆ k, f z k) := by rw [ff.1,inf_top_eq]
      _ ≤ _ := by
        rw [inf_iSup_eq]
        apply iSup_le
        intro k
        exact via z k _ (inf_le_left.trans (inf_le_left.trans inf_le_left))
          (inf_le_left.trans (inf_le_left.trans inf_le_right)) inf_le_right
          (inf_le_left.trans (inf_le_right.trans inf_le_left))
          (inf_le_left.trans (inf_le_right.trans inf_le_right))

theorem forward (single : ∀ x i j, i ≠ j → Disjoint (f x i) (f x j))
    (edges : ∀ x y, G.bit x y ≤ ⨆ i, ⨆ j, f x i ⊓ f y j ⊓ H.bit i j)
    (x y : V) (i j : W) : f x i ⊓ f y j ⊓ G.bit x y ≤ H.bit i j := by
  apply (inf_le_inf le_rfl (edges x y)).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro k
  rw [inf_iSup_eq]
  apply iSup_le
  intro l
  rcases eq_or_ne i k with rfl|hn
  · rcases eq_or_ne j l with rfl|hm
    · exact inf_le_right.trans inf_le_right
    exact ((inf_le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans
      (disjoint_iff_inf_le.mp (single y j l hm))).trans bot_le
  exact ((inf_le_inf inf_le_left (inf_le_left.trans inf_le_left)).trans
    (disjoint_iff_inf_le.mp (single x i k hn))).trans bot_le
end TreeMetric

/-- A parent-closed image is isometric in the whole address forest.
The ancestor projection contracts every host path, including walks
leaving the image and passing through unused addresses. -/
theorem tree_metric {G : BooleanSimpleGraph B V} {H : BooleanSimpleGraph B W}
    (par : W → W) (ht : W → ℕ) {f : V → W → B}
    (total : ∀ x, (⨆ i, f x i) = ⊤)
    (single : ∀ x i j, i ≠ j → Disjoint (f x i) (f x j))
    (inj : ∀ x y i, x ≠ y → Disjoint (f x i) (f y i))
    (edges : ∀ x y, G.bit x y ≤ ⨆ i, ⨆ j, f x i ⊓ f y j ⊓ H.bit i j)
    (height : ∀ i, par i ≠ i → ht (par i) < ht i)
    (tree : ∀ i j, H.bit i j ≠ ⊥ → par i = j ∨ par j = i)
    (closed : ∀ x i, par i ≠ i → f x i ≤ ⨆ y, f y (par i) ⊓ G.bit x y) :
    (∀ x y i j n, f x i ⊓ f y j ⊓ nearBy G.bit n x y =
      f x i ⊓ f y j ⊓ nearBy H.bit n i j) ∧
    (∀ x y i j, f x i ⊓ f y j ⊓ G.bit x y = f x i ⊓ f y j ⊓ H.bit i j) := by
  by_cases hV : Nonempty V
  swap
  · exact ⟨fun x => (hV ⟨x⟩).elim,fun x => (hV ⟨x⟩).elim⟩
  obtain ⟨x₀⟩ := hV
  obtain ⟨g,gg,ext,inherit⟩ := TreeMetric.project par ht x₀ inj height
  have go := TreeMetric.forward single edges
  have back := TreeMetric.project_edges par gg ext inherit tree closed
  constructor
  · intro x y i j n
    apply le_antisymm
    · exact le_inf inf_le_left (TreeMetric.carry ⟨total,single⟩ (fun a b k l _ =>
        go a b k l) x y i j n)
    exact le_inf inf_le_left ((inf_le_inf (inf_le_inf (ext x i) (ext y j)) le_rfl).trans
      (TreeMetric.carry gg back i j x y n))
  · intro x y i j
    refine le_antisymm (le_inf inf_le_left (go x y i j)) (le_inf inf_le_left ?_)
    rcases eq_or_ne x y with rfl|hxy
    · rcases eq_or_ne i j with rfl|hij
      · exact (inf_le_right.trans_eq (H.loopless i)).trans bot_le
      exact (inf_le_left.trans (disjoint_iff_inf_le.mp (single x i j hij))).trans bot_le
    exact (inf_le_inf (inf_le_inf (ext x i) (ext y j)) le_rfl).trans (back i j x y hxy)

#check tree_metric
#print axioms TreeMetric.carry
#print axioms TreeMetric.forward
#print axioms tree_metric
end MixedBV.Wood
end
