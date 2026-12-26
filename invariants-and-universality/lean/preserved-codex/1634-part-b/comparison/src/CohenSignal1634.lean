import NegativeTables1634

/-! §16.3.4(b). Observations used before the comparison Cohen step.
One bipartite guest has a vertex for each row and bit position on the
left, and one vertex for each column on the right. All reads use the
same named induced embedding of that guest into the given host. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order IU1631 IU1632 EastonGround EastonBV EastonBV.Name Borel
universe u
variable {P : Type u} [Preorder P]
local notation "B" => PosetRO P

private abbrev SignalAxis := (C K2.{u} × ℕ) ⊕ C K2.{u}

private theorem signal_axis : Nonempty (SignalAxis.{u} ≃ C K2.{u}) := by
  apply Cardinal.eq.mp
  simp only [SignalAxis,C,Color,mk_sum,mk_prod,lift_id,lift_uzero,mk_nat,lift_aleph0,mk_ord_toType]
  rw [mul_eq_left inf2 inf2 aleph0_pos.ne',add_eq_self inf2]

private def signalEdge (a : C K2.{u} → C K2.{u} → ℕ → B) :
    SignalAxis.{u} → SignalAxis.{u} → B
  | .inl (i,n), .inr j => a i j n
  | .inr j, .inl (i,n) => a i j n
  | _, _ => ⊥

private theorem signal_sub (F : BooleanSimpleGraph B (C K2.{u})) :
    (⊤ : B) ≤ sub (F.readGraph (ordLabel K2.ord)) (check (groundPairs (ordLabel K2.ord))) := by
  refine le_iInf fun t => le_himp_iff.mpr ?_
  change C K2.{u} × C K2.{u} at t
  refine le_top.trans ?_
  change (⊤ : B) ≤ mem (pair (check (ordLabel K2.ord t.1)) (check (ordLabel K2.ord t.2)))
    (check (groundPairs (ordLabel K2.ord)))
  rw [← check_groundPair]
  exact entry_mem (check (groundPairs (ordLabel K2.ord))) t

/-- The read of the image of every vertex can be normalized on the
embedding's own Boolean region, without deciding its ordinal value. -/
private theorem signal_image (F H : BooleanSimpleGraph B (C K2.{u}))
    (Z : C K2.{u} → Name B) :
    ∃ z : C K2.{u} → Index B (C K2.{u}), ∀ x y,
      namedEmbeddingValue (ordLabel K2.ord) F H Z ≤
        same (cell H.bit (z x) (z y)) (F.bit x y) := by
  let p := namedEmbeddingValue (ordLabel K2.ord) F H Z
  have : Nonempty (C K2.{u}) := colorNonempty inf2
  have hOrd : ProofRoster (C K2.{u}) (ordLabel K2.ord) = ordPreset K2.ord := by
    rw [ordPreset]; rfl
  have ht (x : C K2.{u}) : p ≤ ⨆ i, beq (Z x) (check (ordLabel K2.ord i)) := by
    rw [← checkedRoster_mem,← hOrd]
    exact inf_le_left.trans (inf_le_left.trans (iInf_le _ x))
  choose z hz using fun x => Index.select _ (ht x)
  refine ⟨z,fun x y => ?_⟩
  have hp : p ≤ same (F.bit x y) (mem (pair (Z x) (Z y)) (H.readGraph (ordLabel K2.ord))) :=
    (inf_le_right.trans (iInf_le _ x)).trans (iInf_le _ y)
  have split : p = ⨆ i, ⨆ j, p ⊓ ((z x).piece i ⊓ (z y).piece j) := by
    simp only [← inf_iSup_eq,Index.total,inf_top_eq]
  change p ≤ _
  rw [split]
  refine iSup_le fun i => iSup_le fun j => ?_
  let t := p ⊓ ((z x).piece i ⊓ (z y).piece j)
  let u := pair (Z x) (Z y)
  let w := pair (check (ordLabel K2.ord i) : Name B) (check (ordLabel K2.ord j))
  let A := H.readGraph (ordLabel K2.ord)
  have he : t ≤ beq u w :=
    pair_congr ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (hz x i))
      ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hz y j))
  have hm : t ≤ same (H.bit i j) (mem u A) := by
    have hr : mem w A = H.bit i j := ground_graphMatrix_read _ (ordLabel_inj _) _ i j
    rw [← hr]
    exact le_inf (le_himp_iff.mpr ((inf_le_inf_right _ (he.trans_eq
      (beq_symm _ _))).trans (mem_congr_item _ _ _)))
      (le_himp_iff.mpr ((inf_le_inf_right _ he).trans (mem_congr_item _ _ _)))
  have hc : t ≤ same (cell H.bit (z x) (z y)) (H.bit i j) :=
    inf_le_right.trans (fixed_cell _ _ _ _ _)
  have hg : t ≤ same (F.bit x y) (mem u A) := inf_le_left.trans hp
  have heq := ((local_same hc).trans (local_same hm)).trans (local_same hg).symm
  exact le_inf (le_himp_iff.mpr (heq.le.trans inf_le_right))
    (le_himp_iff.mpr (heq.ge.trans inf_le_right))

theorem cohenSignal (H : BooleanSimpleGraph B (C K2.{u})) (h : IU1635.Universal P K2 H)
    (a : C K2.{u} → C K2.{u} → ℕ → B) :
    (⨆ f : C K2.{u} → ℕ → Index B (C K2.{u}), ⨆ g : C K2.{u} → Index B (C K2.{u}),
      ⨅ i, ⨅ j, ⨅ n, same (cell H.bit (f i n) (g j)) (a i j n)) = ⊤ := by
  obtain ⟨e⟩ := signal_axis.{u}
  let M : BooleanSimpleGraph B SignalAxis.{u} := {
    bit := signalEdge a
    symm := by intro i j; cases i <;> cases j <;> rfl
    loopless := by intro i; cases i <;> rfl
  }
  let F := M.relabel e.symm
  let l := ordLabel K2.{u}.ord
  let X := F.readGraph l
  have read (x y : C K2.{u}) : checkedGraphRead K2.ord K2.ord X x y = F.bit x y :=
    ground_graphMatrix_read l (ordLabel_inj _) _ _ _
  obtain ⟨G,hG,hZ⟩ := h X ⊤ (signal_sub F)
    (fun x y => by rw [read,read,F.symm]) (fun x => by rw [read,F.loopless,top_inf_eq])
  have hbits (x y : C K2.{u}) : G.bit x y = F.bit x y := by
    let w := pair (check (l x) : Name B) (check (l y))
    have hr : mem w (G.readGraph l) = G.bit x y := ground_graphMatrix_read l (ordLabel_inj _) _ x y
    have hs : mem w X = F.bit x y := read x y
    rw [← hr,← hs]
    rw [beq_iff] at hG
    apply le_antisymm
    · exact (le_inf le_top le_rfl).trans (mem_congr_set (hG.trans inf_le_right))
    · exact (le_inf le_top le_rfl).trans (mem_congr_set (hG.trans inf_le_left))
  apply top_unique
  refine hZ.trans (iSup_le fun Z => ?_)
  obtain ⟨z,hz⟩ := signal_image G H Z
  refine le_iSup_of_le (fun i n => z (e (.inl (i,n))))
    (le_iSup_of_le (fun j => z (e (.inr j)))
      (le_iInf fun i => le_iInf fun j => le_iInf fun n => ?_))
  have hi := hz (e (.inl (i,n))) (e (.inr j))
  rw [hbits] at hi
  simpa only [F,BooleanSimpleGraph.relabel,e.symm_apply_apply,M,signalEdge] using hi

end IU1634
#print axioms IU1634.cohenSignal
