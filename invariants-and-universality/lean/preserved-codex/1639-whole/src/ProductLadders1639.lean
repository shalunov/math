import SignedClubs1639

/-! The original ground ladder family still guesses after adjoining
all the reals. The ladder index may itself be chosen locally. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {P Q : Type} [Preorder P] [Preorder Q] {X Y : Type}

open Set
variable {B : Type} [CompleteBooleanAlgebra B] {L : IntervalLadderSystem K ℵ₁}

def Reflects (B : Type) [CompleteBooleanAlgebra B] (L : IntervalLadderSystem K ℵ₁) :=
  ∀ f : Tag → Tag → Index B Tag, ⊤ ≤ ⨆ i, ⨅ j, closedAt f (L.ladder i j)

theorem closed_bound {f : Tag → Tag → Index (PosetRO (P × Q)) Tag}
    {u : Tag → Tag → Index (PosetRO P) Tag}
    (h : ∀ i j b x, b < x → Disjoint (fstB P Q ((u i j).piece b)) ((f i j).piece x))
    (z : Tag) : fstB P Q (closedAt u z) ≤ closedAt f z := by
  unfold closedAt
  simp only [map_iInf,map_iSup]
  refine iInf_mono fun i => iInf_mono fun j => iSup_le fun b => ?_
  apply split_at (f i.val j.val)
  intro x
  by_cases hx : x < z
  · exact le_iSup_of_le ⟨x,hx⟩ inf_le_right
  exact (disjoint_iff_inf_le.mp (h _ _ _ _ (lt_of_lt_of_le b.property (not_lt.mp hx)))).trans bot_le

theorem product_reflects (hp : Protects P Tag ℵ₁) (cl : SparseSpectrum.ClosedBelow ℵ₁ P)
    (hg : GuessTruth (PosetRO P) L) (cc : Ccc Q) : Reflects (PosetRO (P × Q)) L := by
  intro f
  choose u hu using fun i j => bound_index cl cc second_regular
    (aleph0_lt_aleph_one.trans first_lt_second) (f i j)
  have h := OrderHomClass.mono (fstB P Q) (guess_closure hp cl hg u)
  rw [map_top,map_iSup] at h
  refine h.trans (iSup_mono fun i => ?_)
  rw [map_iInf]
  exact iInf_mono fun _ => closed_bound hu _

theorem named_guess (r : Reflects B L) : GuessTruth B L := by
  classical
  intro C
  let E (a : Tag) := mem (check (ordLabel K.ord a)) C
  let b := IU.Model1636.clubTruth E
  let : Nonempty Tag := ⟨zeroSlot second_regular.aleph0_le⟩
  let w (i j x : Tag) := if max i j < x then E x else ⊥
  have h (i j) : b ≤ ⨆ x, w i j x := by
    apply (inf_le_left.trans (iInf_le _ (max i j))).trans
    exact iSup_le fun x => le_iSup_of_le x.val (by rw [show w i j x.val = E x.val from
      ite_eq_left (mem_Ioi.mp x.property)])
  choose f hf using fun i j => Index.select _ (h i j)
  refine split_join (le_top.trans (r f)) fun i p hp he => le_iSup_of_le i (le_iInf fun j => ?_)
  let z := L.ladder i j
  have hl : Order.IsSuccLimit z := by
    have ha := L.limit i j
    have hz : 0 < (z : Ordinal.{0}) :=
      Ordinal.omega0_pos.trans_le (Ordinal.omega0_le_of_isSuccLimit ha)
    let low := Ordinal.ToType.mk (⟨0,hz.trans z.toOrd.property⟩ : Set.Iio K.ord)
    have hlow : low < z := by
      apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
      unfold low
      rw [OrderIso.symm_apply_apply]
      exact hz
    refine ⟨not_isMin_iff.mpr ⟨low,hlow⟩,fun a he => ?_⟩
    obtain ⟨b,hb,hbz⟩ := interval_between_limit he.lt ha
    exact hbz.not_ge (he.ge_of_gt hb)
  have hc : p ≤ closedAt f z := he.trans (iInf_le _ j)
  apply le_trans _ (le_himp_iff.mp ((hp.trans inf_le_right).trans (iInf_le _ ⟨z,hl⟩)))
  refine le_inf le_rfl (le_iInf fun a => ?_)
  refine split_join (hc.trans (iInf_le_of_le a (iInf_le _ a))) fun x q hq hx => ?_
  have he' := (le_inf (hq.trans hp) hx).trans (hf a.val a.val x.val)
  unfold w at he'
  split at he'
  · rename_i ht
    exact le_iSup_of_le ⟨x.val,(le_max_left _ _).trans_lt ht,x.property⟩ he'
  exact he'.trans bot_le

theorem product_ladders (h : GCH.{0}) {g : Gates} (a : First g) :
    ∃ L : IntervalLadderSystem K ℵ₁, GuessTruth (PosetRO g.Full) L ∧
      Reflects (All g.Full) L ∧ GuessTruth (All g.Full) L := by
  let : Nonempty g.Full := a.live
  obtain ⟨L,hL⟩ := guess_from_positive a.guesses
  have r : Reflects (All g.Full) L := product_reflects
    (first_protection h a second_regular first_lt_second) a.fusion hL
    (IU1637Cohen.chainCondition isRegular_aleph0 (powerlt_aleph0 le_rfl).le)
  exact ⟨L,hL,r,named_guess r⟩

end IU1639.NamedGroup.Successive
