import LowCard1634
import CohenPower1634

/-! Extract distinct Boolean names uniformly from the lower half of
the full power-set cardinality assertion. In particular the higher
power may be supplied as a cardinality equality instead of a matrix. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order EastonGround EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {κ α : Cardinal.{u}}

/-- If the entries cover on p, the graph on the checked cardinal
witnesses the Boolean size bound there. -/
theorem coveredSmall {E : Name B} (hn : (⨆ x, mem x E) = ⊤)
    (a : I → Name B) {p : B} (hp : ∀ x, p ⊓ mem x E ≤ ⨆ i, beq x (a i)) :
    p ≤ Raw.smallValue E #I := by
  let d := (#I).ord
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType (#I))
  let f (i : d.ToType) := a (e i)
  let G := namedFamilyGraph (ordLabel d) f
  let J : Name B := check (ordPreset d)
  have single (i x y : Name B) : mem i J ⊓ (mem (pair i x) G ⊓ mem (pair i y) G) ≤ beq x y := by
    unfold J
    rw [checkedRoster_mem,iSup_inf_eq]
    refine iSup_le fun k => ?_
    have h (z : Name B) : beq i (check (ordLabel d k)) ⊓ mem (pair i z) G ≤ beq z (f k) :=
      (predicate_graph G z i (check (ordLabel d k))).trans_eq
        (namedFamilyGraph_read (ordLabel d) f (ordLabel_inj d) k z)
    exact (le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (h x))
      ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
        ((h y).trans_eq (beq_symm _ _)))).trans (beq_trans _ _ _)
  refine le_inf (le_top.trans hn.ge) (le_iSup_of_le G (le_inf ?_ ?_))
  · refine le_iInf fun i => le_himp_iff.mpr (le_iInf fun x =>
      le_himp_iff.mpr (le_iInf fun y => le_himp_iff.mpr (le_himp_iff.mpr ?_)))
    exact (le_inf (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
      inf_le_right).trans (single i x y)
  · refine le_iInf fun x => le_himp_iff.mpr ((hp x).trans (iSup_le fun i => ?_))
    refine le_iSup_of_le (check (ordLabel d (e.symm i))) ?_
    rw [checkedRoster_mem_at,top_inf_eq,namedFamilyGraph_read _ _ (ordLabel_inj _)]
    unfold f
    rw [e.apply_symm_apply]

theorem freshBits (h : Power B α κ) (hs : #I < κ) (a : I → Color α → B) :
    ∃ b : Color α → B, ∀ i, beq (bitsName b) (bitsName (a i)) = ⊥ := by
  obtain ⟨E,hE,hκ,hsm⟩ := h
  let t (i : I) := bitsName (a i)
  let W := namedFamilyValues t
  let F (x : Name B) := mem x E ⊓ (mem x W)ᶜ
  have congrF (x y : Name B) : beq x y ⊓ F x ≤ F y := by
    refine le_inf ((inf_le_inf_left _ inf_le_left).trans (mem_congr_item x y E)) ?_
    rw [le_compl_iff_disjoint_right, disjoint_iff_inf_le]
    have hs : (beq x y ⊓ F x) ⊓ mem y W ≤ mem x W :=
      (le_inf ((inf_le_left.trans inf_le_left).trans_eq (beq_symm _ _)) inf_le_right).trans
        (mem_congr_item _ _ _)
    exact (le_inf hs (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans inf_compl_eq_bot.le
  obtain ⟨x,hx⟩ := Raw.maximum F congrF
  have htop : (⊤ : B) ≤ F x := by
    have hn : (⨆ z, mem z E) = ⊤ :=
      top_unique (hκ.ge.trans inf_le_left)
    have hc : (F x)ᶜ ≤ Raw.smallValue E #I := by
      refine coveredSmall hn t (fun z => ?_)
      rw [← range_mem]
      apply disjoint_compl_right_iff.mp
      apply disjoint_iff_inf_le.mpr
      rw [inf_assoc]
      exact (inf_le_inf_left _ ((le_iSup F z).trans_eq hx.symm)).trans compl_inf_eq_bot.le
    have hx' := bot_unique (hc.trans (hsm _ hs).le)
    rw [← compl_compl (F x), hx', compl_bot]
  let b (i : Color α) := mem (check (ordLabel α.ord i)) x
  have heq : beq x (bitsName b) = ⊤ := by
    have hs := (htop.trans inf_le_left).trans_eq (hE x)
    have hy := normalize_check_subset (ordPreset α.ord) hs
    rw [check_ordPreset] at hy
    exact top_unique hy
  refine ⟨b,fun i => bot_unique ?_⟩
  have hxw : mem x W ≤ ⊥ := (le_inf le_rfl (le_top.trans (htop.trans inf_le_right))).trans
    inf_compl_eq_bot.le
  refine le_trans ?_ hxw
  unfold W
  rw [range_mem]
  exact le_iSup_of_le i ((le_inf (le_top.trans heq.ge) le_rfl).trans (beq_trans _ _ _))

/-- Transfinite recursion with a fresh subset at each stage. -/
theorem Power.witness (h : Power B α κ) :
    ∃ f : Color κ → Color α → B,
      ∀ i j, i ≠ j → beq (bitsName (f i)) (bitsName (f j)) = ⊥ := by
  let step (i : Color κ) (g : ∀ j : Color κ, j < i → Color α → B) :=
    (freshBits h (DeltaCount.stage_initial_small i) (fun t => g t.val t.property)).choose
  let f : Color κ → Color α → B := wellFounded_lt.fix step
  have ht (i j : Color κ) (hji : j < i) : beq (bitsName (f i)) (bitsName (f j)) = ⊥ := by
    have he : f i = step i (fun k _ => f k) := wellFounded_lt.fix_eq step i
    rw [he]
    exact (freshBits h (DeltaCount.stage_initial_small i) (fun t => f t.val)).choose_spec ⟨j,hji⟩
  refine ⟨f,fun i j hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hij|hji
  · rw [beq_symm]; exact ht _ _ hij
  · exact ht _ _ hji

end IU1634
#print axioms IU1634.Power.witness
