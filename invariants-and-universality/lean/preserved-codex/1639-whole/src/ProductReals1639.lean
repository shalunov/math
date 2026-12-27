import ProductPowers1639

/-! Reading reals locally from the Cohen factor gives a short
enumeration despite the larger algebra of the product. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle

open IU1637Cohen IU1638
variable {P : Type} [Preorder P]

theorem column_names (h : GCH.{0}) :
    #(NatKey.{0} → PosetRO Columns) ≤ Order.succ K := by
  let : Nontrivial (PosetRO Columns) := add_nontrivial (Order.succ K)
  have hk := second_regular.{0}.aleph0_le
  have hδ := hk.trans (Order.le_succ _)
  have hpow := successor_power hk (ch_power ((h _ le_rfl).trans succ_aleph0))
  have hsize := ((((IU1631.exactTransfer _ hδ).1 (PosetRO Columns)).2.2
    (add_density hδ)).2 (add_ccc _) hpow).size
  have hN : #(NatKey.{0}) = ℵ₀ := by simp [NatKey]
  rw [mk_arrow,lift_id,lift_id,hN]
  exact (power_le_power_right hsize).trans_eq hpow

theorem list_reals (h : GCH.{0}) (cl : SparseSpectrum.ClosedBelow ℵ₁ P) :
    Lists (All P) NatKey.{0} (Order.succ K) := by
  let e := toOrdinalSlots (column_names h)
  let F (i : Slot (Order.succ K)) := sndB P Columns ∘ Function.invFun e i
  refine ⟨F,fun x => ?_⟩
  apply le_of_positive_dense
  rintro ⟨p,q⟩ _
  have cc : Ccc Columns := chainCondition isRegular_aleph0 (powerlt_aleph0 le_rfl).le
  obtain ⟨a,ha,u,hu⟩ := freeze_sequence cl cc (fun n => binaryName (x ⟨n⟩)) p
  let v (n : NatKey.{0}) := (u n.down).piece yes
  refine ⟨(a,q),⟨ha,le_rfl⟩,(condition_le_iff _ _).mp (le_iSup_of_le (e v) ?_)⟩
  have hle : condition (a,q) ≤ fstB P Columns (condition a) :=
    ((left P Columns).hit _ _).mpr le_rfl
  apply hle.trans
  unfold F
  rw [Function.leftInverse_invFun e.injective]
  apply le_iInf
  rintro ⟨n⟩
  exact le_inf (le_himp_iff.mpr (reverse_index (t := imageIndex (sndB P Columns) (u n))
    (u := binaryName (x ⟨n⟩)) (hu n) yes)) (le_himp_iff.mpr (hu n yes))

theorem product_powers (h : GCH.{0}) {g : Gates} (a : First g) :
    ExactPower (All g.Full) NatKey.{0} Delta ∧
    ExactPower (All g.Full) (Slot ℵ₁) Theta ∧ ExactPower (All g.Full) Tag Theta := by
  have cc : IU1635.CC (g.Full × Columns) K := count_cc h a.chain _
  have ht := thin_of_cc cc
  have hb : Separated (PosetRO Columns) NatKey.{0} (Order.succ K) := by
    obtain ⟨f,hf⟩ := add_separation (Order.succ K)
    exact ⟨f,fun i j hn => (same_asSet _ _).trans (hf i j hn)⟩
  have hr := power_exact (Order.lt_succ K) ht (list_reals h a.fusion)
    (separated_mapped (sndB g.Full Columns) hb)
  have eq : Order.succ K = Delta := succ_two
  exact ⟨(congrArg (ExactPower (All g.Full) NatKey.{0}) eq).mp hr,power_exact second_lt_fourth ht
    (of_count (large_names h a ((mk_ord_toType _).le.trans first_lt_second.le)))
    (separated_mapped (fstB g.Full Columns) (signed_branches a.powers.1)),
    power_exact second_lt_fourth ht (of_count (large_names h a (mk_ord_toType _).le))
    (separated_mapped (fstB g.Full Columns) (signed_branches a.powers.2))⟩

end IU1639.NamedGroup.Successive
