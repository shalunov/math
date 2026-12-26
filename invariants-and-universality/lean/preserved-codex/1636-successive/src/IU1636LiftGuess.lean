import IU1636Restriction

/-! A club in the final extension contains a club named in the first.
The ladder enumeration is unchanged, including the truth value for
clubs which are only locally clubs. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal EastonGround IU1631 IU1632 IU1633 DeltaCount Order Set
open EastonBV EastonBV.Name IU.Root.Ch17.JointGroups LockedRows
variable {P : Type} [Preorder P] {F : Table P} {e : Roster}
local notation "B" => PosetRO P
local notation "D" => PosetRO (Pair F e)
local notation "V" => Stage lam

theorem limit_le {Q : Type} [Preorder Q] {f : V → PosetRO Q} (ht : clubValue f = ⊤)
    {z : V} (hz : IsSuccLimit z) :
    (⨅ a : Iio z, ⨆ x : {x : V // a.val < x ∧ x < z}, f x.val) ≤ f z := by
  exact himp_eq_top_iff.mp (top_unique (ht.ge.trans
    (inf_le_right.trans (iInf_le _ (⟨z,hz⟩ : {z : V // IsSuccLimit z})))))

theorem club_down (hc : SparseSpectrum.ClosedBelow nu P) (f : V → D) (ht : clubValue f = ⊤) :
    clubValue (fun z => push (f z)) = ⊤ := by
  let : NoMaxOrder V := Cardinal.noMaxOrder uncountable_lam.le
  refine top_unique (le_inf (le_iInf fun a => ?_) (le_iInf fun z => ?_))
  · refine dense_le fun p _ => ?_
    let W (x y : P × V) :=
      pull F e (condition y.1) ≤ ⨆ i : {i : V // x.2 < i ∧ i ≤ y.2}, f i.val
    have hw (x : P × V) : ∃ y : P × V, y.1 ≤ x.1 ∧ x.2 < y.2 ∧ W x y := by
      have hu : (⨆ i : Ioi x.2, f i.val) = ⊤ :=
        top_unique (ht.ge.trans (inf_le_left.trans (iInf_le _ x.2)))
      obtain ⟨q,hq,z,hz⟩ := window regular_lam uncountable_lam hc x.1
        (fun i : Ioi x.2 => f i.val) hu Subtype.val
      obtain ⟨v,hv⟩ := exists_gt (max x.2 z)
      refine ⟨(q,v),hq,(le_max_left _ _).trans_lt hv,hz.trans (iSup_le fun i => ?_)⟩
      exact le_iSup_of_le ⟨i.val.val,i.val.property,i.property.trans
        ((le_max_right _ _).trans hv.le)⟩ le_rfl
    obtain ⟨q,hq,z,haz,hz,s,hs,hl⟩ := actual_omega_cut_fusion aleph0_lt_aleph_one
      (uncountable_lam.trans_eq (stage_cof regular_lam).symm) hc W hw p a
    refine ⟨q,hq,le_iSup_of_le ⟨z,haz⟩ (adjoint.mp (le_trans ?_ (limit_le ht hz)))⟩
    refine le_iInf fun b => ?_
    obtain ⟨n,hn⟩ := hl b b.property
    refine (pull_order.mpr (condition_mono (hs (n+1)).1)).trans
      ((hs n).2.2.trans (iSup_le fun i => ?_))
    exact le_iSup_of_le ⟨i.val,(hn _ le_rfl).trans i.property.1,
      i.property.2.trans_lt (hs (n+1)).2.1⟩ le_rfl
  · rw [top_le_iff,himp_eq_top_iff,← adjoint]
    refine le_trans ?_ (limit_le ht z.property)
    rw [pull_iInf]
    refine le_iInf fun a => (iInf_le _ a).trans ?_
    rw [pull_iSup]
    exact iSup_mono fun _ => adjoint.mpr le_rfl

theorem same_ladders {L : IntervalLadderSystem lam nu} (hc : SparseSpectrum.ClosedBelow nu P)
    (hg : GuessTruth B L) : GuessTruth D L := by
  let : NoMaxOrder V := Cardinal.noMaxOrder uncountable_lam.le
  intro C
  let f (z : V) := mem (check (ordLabel lam.ord z)) C
  let A := clubValue f
  let v := pasteClub A f
  let w (z : V) := push (v z)
  let W : Name B := .sup V (fun z => check (ordLabel lam.ord z)) w
  have he : (fun z => mem (check (ordLabel lam.ord z)) W) = w :=
    funext (ground_indicator_read _ (ordLabel_inj _) w)
  have h : clubTruth w ≤ ⨆ i, ⨅ j, w (L.ladder i j) := by
    rw [← he]
    exact hg W
  have ht : (⨆ i, ⨅ j, w (L.ladder i j)) = ⊤ :=
    top_unique ((club_down hc v (pasteClub_isClub f)).ge.trans h)
  have hu : (⨆ i, ⨅ j, pull F e (w (L.ladder i j))) = ⊤ := by
    simp only [← pull_iInf,← pull_iSup,ht,pull_top]
  change A ≤ ⨆ i, ⨅ j, f (L.ladder i j)
  apply le_trans (show A ≤ A ⊓ (⨆ i, ⨅ j, pull F e (w (L.ladder i j))) by rw [hu,inf_top_eq])
  rw [inf_iSup_eq]
  refine iSup_mono fun i => le_iInf fun j => ?_
  have hv : pull F e (w (L.ladder i j)) ≤ v (L.ladder i j) := adjoint.mpr le_rfl
  exact (inf_le_inf_left A ((iInf_le _ j).trans hv)).trans
    ((pasteClub_context A f _).le.trans inf_le_right)
end IU.Model1636.Steps
