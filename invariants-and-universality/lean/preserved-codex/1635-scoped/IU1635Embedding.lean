import IU1635Read
/-! Mix the actual target ordinals. The witnesses are W-names and
arbitrary local W-graph names are normalized in their original context. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}
open ShelahActual
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V
namespace Gates
variable {g : Gates θ ν}

local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
namespace Script
variable (s : Script g)

local notation "C" => PosetRO g.Full
local notation "N" => Name C

include s in
theorem targets (h : ν.IsRegular) (i : T) :
    ∃ Z : V → N, ∀ (x : V) (p : g.Full), ∃ q ≤ p, ∃ y : V,
      (i,.image x y) ∈ q.val.2.entries ∧ condition q ≤ beq (Z x) (check (L y)) := by
  let A (x y : V) := event (fun p : g.Full => (i,.image x y) ∈ p.val.2.entries)
  have hc (x : V) : (⨆ y, A x y) = ⊤ := by
    apply eq_top_of_all_roSet
    intro p
    apply (roSet_iSup _ _).mpr
    intro r _
    obtain ⟨q,hq,y,hy⟩ := s.source h r i x
    exact ⟨q,hq,y,(condition_le_iff _ _).mp
      (show condition q ≤ A x y from le_iSup_of_le ⟨q,hy⟩ le_rfl)⟩
  choose D hd ha hu using fun x => arbitrary_cover_partition (A x) (hc x)
  refine ⟨fun x => mix (D x) (fun y => check (L y)),fun x p => ?_⟩
  obtain ⟨r,hr,y,hy⟩ := condition_choose (show condition p ≤ ⨆ y, D x y by rw [hd x]; exact le_top)
  obtain ⟨q,hq,w,hw,hqw⟩ := event_iff.mp (hy.trans (ha x y)) r le_rfl
  exact ⟨q,hq.trans hr,y,hqw.2.2 hw,
    (condition_mono hq).trans (hy.trans (mix_at _ _ (hu x) y))⟩

theorem embedding (h : Hyp (succ ν) θ ν) (cc : g.CC) (hs : s.Scheduled)
    (F : BooleanSimpleGraph C V) :
    ∃ Z : V → N, namedEmbeddingValue L F g.host Z = ⊤ := by
  classical
  obtain ⟨i,hi⟩ := s.signs h cc hs F
  obtain ⟨Z,hz⟩ := s.targets h.reg i
  have dense (x y : V) (p : g.Full) :
      ∃ q ≤ p, ∃ z w : V, (x = y ↔ z = w) ∧
        condition q ⊓ F.bit x y = condition q ⊓ g.host.bit z w ∧
        condition q ≤ beq (Z x) (check (L z)) ∧ condition q ≤ beq (Z y) (check (L w)) := by
    obtain ⟨r,hr,z,hz',hz1⟩ := hz x p
    obtain ⟨q,hq,w,hw,hw1⟩ := hz y r
    have hm := hi q x y z w (hq.2.2 hz') hw
    exact ⟨q,hq.trans hr,z,w,hm.1,hm.2,(condition_mono hq).trans hz1,hw1⟩
  refine ⟨Z,top_unique (le_inf (le_inf ?_ ?_) ?_)⟩
  · refine le_iInf fun x => le_of_positive_dense ?_
    intro p _
    obtain ⟨q,hq,y,_,he⟩ := hz x p
    have hh : condition q ≤ mem (check (L y)) (check (ProofRoster V L)) := by
      simp only [ProofRoster,check,mem,idx,item,weight,top_inf_eq]
      exact le_iSup_of_le y (by rw [beq_refl]; exact le_top)
    rw [beq_symm] at he
    exact ⟨q,hq,(condition_le_iff _ _).mp ((le_inf he hh).trans (mem_congr_item _ _ _))⟩
  · refine le_iInf fun x => le_iInf fun y => le_of_positive_dense ?_
    intro p _
    obtain ⟨q,hq,z,w,he,_,hx,hy⟩ := dense x y.val p
    rw [beq_symm] at hx
    have hn : ¬ PSet.Equiv (L z) (L w) := fun h => y.property (he.mpr (ordLabel_inj _ _ _ h))
    refine ⟨q,hq,(condition_le_iff _ _).mp (le_compl_iff_disjoint_right.mpr
      (disjoint_iff_inf_le.mpr ?_))⟩
    have heq := (le_inf ((le_inf (inf_le_left.trans hx)
      (show condition q ⊓ beq (Z x) (Z y.val) ≤ beq (Z x) (Z y.val) from inf_le_right)).trans
      (beq_trans _ _ _)) (inf_le_left.trans hy)).trans (beq_trans _ _ _)
    exact heq.trans_eq ((check_beq _ _).trans (ite_eq_right hn))
  · refine le_iInf fun x => le_iInf fun y => le_of_positive_dense ?_
    intro p _
    obtain ⟨q,hq,z,w,_,he,hx,hy⟩ := dense x y p
    have hp := pair_congr hx hy
    let H := g.host.readGraph L
    have hh : mem (pair (check (L z)) (check (L w))) H = g.host.bit z w :=
      ground_graphMatrix_read _ (ordLabel_inj _) _ _ _
    refine ⟨q,hq,(condition_le_iff _ _).mp ((equivBool_context ..).mpr ?_)⟩
    rw [he,← hh]
    apply le_antisymm
    · rw [beq_symm] at hp
      exact le_inf inf_le_left ((le_inf (inf_le_left.trans hp) inf_le_right).trans
        (mem_congr_item _ _ _))
    · exact le_inf inf_le_left ((le_inf (inf_le_left.trans hp) inf_le_right).trans
        (mem_congr_item _ _ _))

theorem universal (h : Hyp (succ ν) θ ν) (cc : g.CC) (hs : s.Scheduled) :
    Universal g.Full (succ ν) g.host := by
  intro X c hd hsym hl
  obtain ⟨F,hF,_⟩ := normalizeActualGraph_in_context L X c hd hsym hl
  obtain ⟨Z,hz⟩ := s.embedding h cc hs F
  exact ⟨F,hF,le_iSup_of_le Z (le_top.trans_eq hz.symm)⟩

end Script
end Gates
end IU1635
