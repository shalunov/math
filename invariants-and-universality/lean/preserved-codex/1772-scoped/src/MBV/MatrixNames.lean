import MBV.Matrix
import MBV.NamedUniversal
import MBV.CrossEdges

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name

variable {P V : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B
variable {G H : BooleanSimpleGraph (PosetRO P) V} {c : PosetRO P}
  {L : V → PSet.{u}} {p : P}

theorem roster_at (v : N) :
    mem v (check (ProofRoster V L)) = ⨆ i, beq v (check (L i)) := by
  change (⨆ i, (⊤ : B) ⊓ beq v (check (L i))) = _
  simp only [top_inf_eq]

theorem graph_at_images (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    {x y : N} {i j : V} (hi : c ≤ beq x (check (L i))) (hj : c ≤ beq y (check (L j))) :
    c ⊓ mem (pair x y) (H.readGraph L) = c ⊓ H.bit i j := by
  rw [BooleanSimpleGraph.readGraph,← ground_graphMatrix_read L hl H.bit i j]
  have h := pair_congr hi hj
  exact le_antisymm
    (le_inf inf_le_left ((inf_le_inf h le_rfl).trans (mem_congr_item _ _ _)))
    (le_inf inf_le_left ((inf_le_inf (h.trans (beq_symm _ _).le) le_rfl).trans
      (mem_congr_item _ _ _)))

theorem to_map (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y) {z : V → N}
    (ht : ∀ x, c ≤ mem (z x) (check (ProofRoster V L)))
    (hi : ∀ x y, x ≠ y → c ≤ (beq (z x) (z y))ᶜ)
    (hs : ∀ x y, c ⊓ G.bit x y = c ⊓ mem (pair (z x) (z y)) (H.readGraph L)) :
    MapAt c G H (fun x i => beq (z x) (check (L i))) := by
  classical
  constructor
  · exact fun x => (ht x).trans_eq (roster_at _)
  · intro x i j ne
    apply bot_unique
    refine (inf_le_inf (inf_le_right.trans (beq_symm _ _).le) le_rfl).trans
      ((beq_trans _ _ _).trans ?_)
    rw [check_beq,ite_eq_right (fun h => ne (hl i j h))]
  · intro x y i ne
    apply bot_unique
    have he : c ⊓ beq (z x) (check (L i)) ⊓ beq (z y) (check (L i)) ≤ beq (z x) (z y) :=
      (inf_le_inf inf_le_right (beq_symm _ _).le).trans (beq_trans _ _ _)
    exact (le_inf he (inf_le_left.trans (inf_le_left.trans (hi _ _ ne)))).trans (disjoint_iff_inf_le.1 disjoint_compl_right)
  · intro x y i j
    let d := c ⊓ beq (z x) (check (L i)) ⊓ beq (z y) (check (L j))
    have e := graph_at_images (H := H) (c := d) hl (inf_le_left.trans inf_le_right) inf_le_right
    have h : d ≤ c := inf_le_left.trans inf_le_left
    exact (show d ⊓ G.bit x y = d ⊓ mem (pair (z x) (z y)) (H.readGraph L) by
      simpa only [← inf_assoc,inf_eq_left.2 h] using congrArg (d ⊓ ·) (hs x y)).trans e

theorem MapAt.to_named (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    {f : V → V → B} (h : MapAt (condition p) G H f) :
    ∃ z, LocalNamedEmbedding L p G H z := by
  classical
  let a (x i : V) := condition p ⊓ f x i
  let z (x : V) := mix (a x) (fun i => check (L i))
  have atZ (x i : V) : a x i ≤ beq (z x) (check (L i)) := by
    refine mix_at _ _ ?_ i
    intro j k ne
    apply disjoint_iff_inf_le.2
    exact (inf_le_inf le_rfl inf_le_right).trans (h.unique x j k ne).le
  have cover (x : V) : condition p ≤ ⨆ i, a x i := by
    unfold a
    rw [← inf_iSup_eq]
    exact le_inf le_rfl (h.total x)
  refine ⟨z,fun x => (cover x).trans ((iSup_mono (atZ x)).trans_eq (roster_at _).symm),?_,?_⟩
  · intro x y ne
    apply le_compl_iff_disjoint_right.2
    apply disjoint_iff_inf_le.2
    refine (inf_le_inf (le_inf (cover x) (cover y)) le_rfl).trans ?_
    rw [iSup_inf_eq,iSup_inf_eq]
    apply iSup_le
    intro i
    rw [inf_iSup_eq,iSup_inf_eq]
    apply iSup_le
    intro j
    by_cases eq : i = j
    · subst j
      exact inf_le_left.trans ((inf_le_inf le_rfl inf_le_right).trans (h.inj x y i ne).le)
    have h1 : a x i ⊓ a y j ⊓ beq (z x) (z y) ≤ beq (check (L i)) (z y) :=
      (inf_le_inf (inf_le_left.trans ((atZ x i).trans (beq_symm _ _).le)) le_rfl).trans
        (beq_trans _ _ _)
    refine (le_inf h1 (inf_le_left.trans (inf_le_right.trans (atZ y j)))).trans
      ((beq_trans _ _ _).trans ?_)
    rw [check_beq,ite_eq_right (fun e => eq (hl i j e))]
  · intro x y
    have haux (i j : V) :
        a x i ⊓ a y j ⊓ G.bit x y = a x i ⊓ a y j ⊓ mem (pair (z x) (z y)) (H.readGraph L) := by
      rw [graph_at_images hl (inf_le_left.trans (atZ x i)) (inf_le_right.trans (atZ y j))]
      have ee : a x i ⊓ a y j = condition p ⊓ f x i ⊓ f y j := by
        unfold a
        rw [← inf_assoc,inf_eq_left.2 inf_le_left]
      rw [ee,h.signs]
    have e : condition p = (⨆ i, a x i) ⊓ (⨆ j, a y j) :=
      le_antisymm (le_inf (cover x) (cover y)) (inf_le_left.trans (iSup_le fun _ => inf_le_left))
    rw [e,iSup_inf_eq,iSup_inf_eq,iSup_inf_eq]
    apply iSup_congr
    intro i
    rw [inf_iSup_eq,iSup_inf_eq,iSup_inf_eq]
    exact iSup_congr (haux i)

#print axioms to_map
#print axioms MapAt.to_named
end MixedBV
