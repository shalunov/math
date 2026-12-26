import IU1637Binary
import IU1637Ordinal

/-! Named binary embeddings on one Boolean condition. The host is read at
the actual ordered pair of graph values. Both whole graphs are chosen
outside the meet over the guest entries. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1637.Normal
open Cardinal EastonGround EastonBV EastonBV.Name IU1637Cohen IU1631 IU1632
variable {P : Type u} [Preorder P] {lam κ : Cardinal.{u}} {p : PosetRO P}
  {A H K F G : Name (PosetRO P)}

def namedRun (lam κ : Cardinal.{u}) (A H F G : Name (PosetRO P)) : PosetRO P :=
  (typed (Carrier lam) κ F ⊓ typed (Carrier lam) κ G) ⊓
  ⨅ i : Carrier lam, ⨅ j : Carrier lam,
    LockedRows.biimp (mem (point P i j) A) (mem (pair (Raw.read F i) (Raw.read G j)) H)

def represented (lam κ : Cardinal.{u}) (A H : Name (PosetRO P)) : PosetRO P :=
  ⨆ F, ⨆ G, namedRun lam κ A H F G

theorem biimp_on {a b : PosetRO P} :
    p ≤ LockedRows.biimp a b ↔ p ⊓ a = p ⊓ b := by
  constructor
  · exact fun h => le_antisymm (le_inf inf_le_left (le_himp_iff.mp (h.trans inf_le_left)))
      (le_inf inf_le_left (le_himp_iff.mp (h.trans inf_le_right)))
  · exact fun e => le_inf (le_himp_iff.mpr (e.le.trans inf_le_right))
      (le_himp_iff.mpr (e.ge.trans inf_le_right))

theorem run_congr (he : p ≤ beq H K) (h : p ≤ namedRun lam κ A H F G) :
    p ≤ namedRun lam κ A K F G := by
  refine le_inf (h.trans inf_le_left) (le_iInf fun i => le_iInf fun j => biimp_on.mpr ?_)
  exact (biimp_on.mp (((h.trans inf_le_right).trans (iInf_le _ i)).trans
    (iInf_le _ j))).trans (name_mem_context he _)

theorem represented_congr (he : p ≤ beq H K) (h : p ≤ represented lam κ A H) :
    p ≤ represented lam κ A K := by
  refine (le_inf le_rfl h).trans ?_
  unfold represented
  rw [inf_iSup_eq]
  refine iSup_le fun F => ?_
  rw [inf_iSup_eq]
  exact iSup_le fun G => le_iSup_of_le F (le_iSup_of_le G
    (run_congr (inf_le_left.trans he) inf_le_right))

/-- Reading an entry on a joint cell uses equality of ordered pairs. -/
theorem read_pair_on {D E : Labels P lam κ}
    (hd : ∀ i k, p ⊓ D.cell i k = p ⊓ labelCell F i k)
    (he : ∀ i k, p ⊓ E.cell i k = p ⊓ labelCell G i k)
    (i j : Carrier lam) (k l : Carrier κ) (H : Name (PosetRO P)) :
    (p ⊓ (D.cell i k ⊓ E.cell j l)) ⊓ mem (pair (Raw.read F i) (Raw.read G j)) H =
    (p ⊓ (D.cell i k ⊓ E.cell j l)) ⊓ matrix κ H k l := by
  let q := p ⊓ (D.cell i k ⊓ E.cell j l)
  have hk : q ≤ labelCell F i k :=
    (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
      ((hd i k).le.trans inf_le_right)
  have hl : q ≤ labelCell G j l :=
    (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
      ((he j l).le.trans inf_le_right)
  have h : q ≤ beq (pair (Raw.read F i) (Raw.read G j)) (point P k l) := pair_congr hk hl
  exact le_antisymm (le_inf inf_le_left ((inf_le_inf_right _ h).trans
    (mem_congr_item _ _ H))) (le_inf inf_le_left
      ((inf_le_inf_right _ (h.trans_eq (beq_symm _ _))).trans (mem_congr_item _ _ H)))

theorem run_iff {D E : Labels P lam κ}
    (hf : p ≤ typed (Carrier lam) κ F) (hg : p ≤ typed (Carrier lam) κ G)
    (hd : ∀ i k, p ⊓ D.cell i k = p ⊓ labelCell F i k)
    (he : ∀ i k, p ⊓ E.cell i k = p ⊓ labelCell G i k) :
    p ≤ namedRun lam κ A H F G ↔ p ≤ matchesTable (matrix lam A) (matrix κ H) D E := by
  constructor
  · intro h
    refine le_iInf fun i => le_iInf fun j => le_iInf fun k => le_iInf fun l =>
      le_himp_iff.mpr (biimp_on.mpr ?_)
    have hij := ((h.trans inf_le_right).trans (iInf_le _ i)).trans (iInf_le _ j)
    exact (biimp_on.mp (inf_le_left.trans hij)).trans (read_pair_on hd he i j k l H)
  · intro h
    refine le_inf (le_inf hf hg) (le_iInf fun i => le_iInf fun j => ?_)
    have total : (⨆ k, ⨆ l, p ⊓ (D.cell i k ⊓ E.cell j l)) = p := by
      simp only [← inf_iSup_eq, E.total, inf_top_eq, D.total]
    rw [← total]
    refine iSup_le fun k => iSup_le fun l => biimp_on.mpr ?_
    have hkl := (((h.trans (iInf_le _ i)).trans (iInf_le _ j)).trans
      (iInf_le _ k)).trans (iInf_le _ l)
    exact (biimp_on.mp (le_himp_iff.mp hkl)).trans (read_pair_on hd he i j k l H).symm

/-- Equality of Boolean existential values, before any host is selected. -/
theorem represented_eq (hκ : ℵ₀ ≤ κ) (A H : Name (PosetRO P)) :
    represented lam κ A H = ⨆ D, ⨆ E, matchesTable (matrix lam A) (matrix κ H) D E := by
  refine le_antisymm (iSup_le fun F => iSup_le fun G => ?_)
    (iSup_le fun D => iSup_le fun E => ?_)
  · let b := namedRun lam κ A H F G
    have hf : b ≤ typed (Carrier lam) κ F := inf_le_left.trans inf_le_left
    have hg : b ≤ typed (Carrier lam) κ G := inf_le_left.trans inf_le_right
    obtain ⟨D,hd⟩ := local_labels hκ hf
    obtain ⟨E,he⟩ := local_labels hκ hg
    exact le_iSup_of_le D (le_iSup_of_le E ((run_iff hf hg hd he).mp le_rfl))
  · obtain ⟨F,hf,hd⟩ := labels_graph D
    obtain ⟨G,hg,he⟩ := labels_graph E
    exact le_iSup_of_le F (le_iSup_of_le G
      ((run_iff (le_top.trans hf.ge) (le_top.trans hg.ge)
        (fun i k => congrArg _ (hd i k).symm)
        (fun j l => congrArg _ (he j l).symm)).mpr le_rfl))

end IU1637.Normal
