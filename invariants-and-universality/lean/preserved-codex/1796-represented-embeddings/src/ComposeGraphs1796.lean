import NewExponents1796

/-! Composition of named relations, with an arbitrary middle carrier.
The resulting graph is supported on the two endpoint names. -/
noncomputable section
namespace IU1796.Groups
open Cardinal Filter EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}

def through (L Q x y : Name B) : B :=
  ⨆ z : Name B, mem (pair x z) L ⊓ mem (pair z y) Q

def graphComp (A D L Q : Name B) : Name B :=
  .sup (A.idx × D.idx) (fun i => pair (A.item i.1) (D.item i.2))
    (fun i => A.weight i.1 ⊓ D.weight i.2 ⊓ through L Q (A.item i.1) (D.item i.2))

lemma through_congr {p : B} {x y x' y' : Name B} (L Q : Name B)
    (e : p ≤ beq x x') (g : p ≤ beq y y') : p ⊓ through L Q x y ≤ through L Q x' y' := by
  rw [through,inf_iSup_eq]
  refine iSup_le fun z => le_iSup_of_le z (le_inf ?_ ?_)
  · exact (le_inf (pair_congr (inf_le_left.trans e) (le_top.trans (beq_refl _).ge))
      (inf_le_right.trans inf_le_left)).trans (mem_congr_item _ _ _)
  · exact (le_inf (pair_congr (le_top.trans (beq_refl _).ge) (inf_le_left.trans g))
      (inf_le_right.trans inf_le_right)).trans (mem_congr_item _ _ _)

theorem comp_read (A D L Q x y : Name B) :
    mem (pair x y) (graphComp A D L Q) = mem x A ⊓ mem y D ⊓ through L Q x y := by
  change (⨆ i : A.idx × D.idx, (A.weight i.1 ⊓ D.weight i.2 ⊓ through L Q (A.item i.1)
      (D.item i.2)) ⊓ beq (pair x y) (pair (A.item i.1) (D.item i.2))) = _
  simp only [canonicalPair_beq_eq]
  apply le_antisymm
  · refine iSup_le fun i => le_inf (le_inf
      (le_iSup_of_le i.1 (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
        (inf_le_right.trans inf_le_left)))
      (le_iSup_of_le i.2 (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
        (inf_le_right.trans inf_le_right)))) ?_
    exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans
      (through_congr L Q (inf_le_left.trans (beq_symm _ _).le)
        (inf_le_right.trans (beq_symm _ _).le))
  · unfold mem
    rw [iSup_inf_eq,iSup_inf_eq]
    refine iSup_le fun i => ?_
    rw [inf_iSup_eq,iSup_inf_eq]
    refine iSup_le fun j => le_iSup_of_le (i,j) ?_
    have step {p : B} (a : p ≤ A.weight i ⊓ beq x (A.item i))
        (b : p ≤ D.weight j ⊓ beq y (D.item j)) (c : p ≤ through L Q x y) :=
      le_inf (le_inf (le_inf (a.trans inf_le_left) (b.trans inf_le_left))
        ((le_inf le_rfl c).trans (through_congr L Q (a.trans inf_le_right) (b.trans inf_le_right))))
        (le_inf (a.trans inf_le_right) (b.trans inf_le_right))
    exact step (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right

theorem composition :
    ∀ᶠ M in club, ∀ G : Generic M B, ∀ A, Own M A → ∀ D, Own M D →
      ∀ L, Own M L → ∀ Q, Own M Q →
      ∃ R : Name B, Own M R ∧ ∀ x, Own M x → In G x A → ∀ y, Own M y → In G y D →
        (In G (pair x y) R ↔ ∃ z, Own M z ∧ In G (pair x z) L ∧ In G (pair z y) Q) := by
  have t (L Q x y : Name B) := Truth.some fun z : Name B =>
    (Truth.atom (mem (pair x z) L)).and (Truth.atom (mem (pair z y) Q))
  unfold Truth at t
  filter_upwards [diagonal fun A => diagonal fun D => diagonal fun L => diagonal fun Q =>
    own (graphComp (B := B) A D L Q),
    diagonal fun L => diagonal fun Q => diagonal fun x => diagonal (t L Q x)]
    with M c r G A ha D hd L hl Q hq
  refine ⟨_,c _ ha _ hd _ hl _ hq,fun x hx mx y hy my => ?_⟩
  rw [In,comp_read,G.inf]
  exact and_iff_right (G.meet mx my) |>.trans (r L hl Q hq x hx y hy G)

end IU1796.Groups
