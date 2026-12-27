import ProductSquare1639

/-! A single chain bound for the signed factor with all Cohen columns.
The finite Cohen conditions can first be thinned on their common root. -/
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

open IU1637Cohen
theorem count_cc (h : GCH.{0}) (hc : IU1635.CC P K) (X : Type) :
    IU1635.CC (P × Cond ℵ₀ X) K := by
  have hk := second_regular.{0}
  have sm := DeltaCount.regular_small_power_of_local_gch hk (fun b hb _ => h b hb)
  apply DeltaCount.cc_of_stage
  intro f
  let v i := (f i).2
  obtain ⟨T,hT,r,hr⟩ := DeltaCount.delta_general hk sm.le
    (fun i => dom (v i)) (fun i => (v i).small.trans_le hk.aleph0_le)
  have hn : Nontrivial T := Cardinal.one_lt_iff_nontrivial.mp
    (((one_lt_aleph0.trans_le hk.aleph0_le).trans (Order.lt_succ _)).trans_eq hT.symm)
  obtain ⟨a,b,hab⟩ := exists_pair_ne T
  have hs := DeltaCount.root_subset hr a.property b.property (fun e => hab (Subtype.ext e))
  have hb : #r ≤ K :=
    (mk_le_mk_of_subset hs).trans ((v a).small.le.trans hk.aleph0_le)
  let code (i : T) := project r (v i)
  obtain ⟨w,hw⟩ := DeltaCount.full_size_fiber (isRegular_succ hk.aleph0_le) hT.ge
    ((IU1638.retained_coords_le hk.aleph0_le hb).trans_lt (Order.lt_succ _)) code
  obtain ⟨e⟩ := Cardinal.le_def _ _ |>.mp ((mk_ord_toType _).trans_le hw)
  obtain ⟨i,j,hij,p,hi,hj⟩ := DeltaCount.stage_of_cc hc
    (fun x => ⟨x,le_rfl,le_rfl⟩) (fun i => (f (e i).val).1)
  have hne : (e i).val.val ≠ (e j).val.val :=
    fun he => hij (e.injective (Subtype.ext (Subtype.ext he)))
  have he : code (e i).val = code (e j).val := (e i).property.trans (e j).property.symm
  have hq : SparseNames.Compatible (v (e i).val) (v (e j).val) := by
    apply compatible_of_agree le_rfl
    intro x y z hy hz
    have hx : x ∈ r := by
      rw [← hr _ (e i).val.property _ (e j).val.property hne]
      exact ⟨⟨(x,y),hy,rfl⟩,⟨(x,z),hz,rfl⟩⟩
    have hm : (x,y) ∈ (code (e i).val).val.graph := ⟨hy,hx⟩
    rw [he] at hm
    exact (code (e j).val).val.functional hm ⟨hz,hx⟩
  obtain ⟨q,qi,qj⟩ := hq
  exact ⟨_,_,hne,(p,q),⟨hi,qi⟩,⟨hj,qj⟩⟩

def Thin (κ : Cardinal.{0}) (B : Type) [CompleteBooleanAlgebra B] : Prop :=
  ∀ A : Set B, IU1631.IsAntichainBV A → #A ≤ κ

theorem thin_of_cc {κ : Cardinal.{0}} (hc : IU1635.CC P κ) :
    Thin κ (PosetRO P) :=
  fun A ha => Order.lt_succ_iff.mp (ro_cc hc A ha.1 ha.2)

theorem count_theta [Nonempty P] (h : GCH.{0}) (hc : IU1635.CC P K) (hs : #P ≤ Theta) :
    IU1631.Result (PosetRO P) Theta := by
  have H := parameters h
  let : Nontrivial (PosetRO P) := completion_nontrivial (Classical.arbitrary P)
  apply (((IU1631.exactTransfer Theta H.big).1 (PosetRO P)).2.2 (completion_density hs)).1
  intro A ha hn
  exact le_antisymm ((power_le_power_left
    (aleph0_pos.trans_le H.big).ne' (thin_of_cc hc A ha)).trans H.power.le)
    (self_le_power _ (Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr hn.to_subtype)))

abbrev Columns := AddPoset (ℵ₀ : Cardinal.{0}) (Order.succ K)
abbrev Short (i : Stage K) := Retained (ℵ₀ : Cardinal.{0}) (initialCoords i)
abbrev All (P : Type) [Preorder P] := PosetRO (P × Columns)
abbrev Cut (P : Type) [Preorder P] (i : Stage K) := PosetRO (P × Short i)

theorem short_chain (hc : IU1635.CC P K) (i : Stage K) :
    IU1635.CC (P × Short i) K := by
  have hk := second_regular.{0}.aleph0_le
  have h := DeltaCount.small_factor_product_cc (isRegular_succ hk)
    ((stage_size hk i).trans_lt (Order.lt_succ _)) hc
  apply DeltaCount.cc_of_stage
  intro f
  obtain ⟨a,b,hab,v,ha,hb⟩ := DeltaCount.stage_of_cc h
    (fun x => ⟨x,le_rfl,le_rfl⟩) (fun j => (f j).swap)
  exact ⟨a,b,hab,v.swap,⟨ha.2,ha.1⟩,⟨hb.2,hb.1⟩⟩

structure Resources (R : Type) [Preorder R] : Prop where
  thin : Thin K (PosetRO R)
  count : #(Index (PosetRO R) (Slot Theta)) ≤ Theta
  streams : Streams K (PosetRO R)
  square : ColorSquare R (Slot K) (Slot K)

theorem resources (h : GCH.{0}) {g : Gates} (a : First g) (i : Stage K) :
    Resources (g.Full × Short i) := by
  have hk := second_regular.{0}.aleph0_le
  have hs := stage_size hk i
  have hc := short_chain a.chain i
  let : Nonempty g.Full := a.live
  let : Nonempty (Short i) := ⟨project _ (blank le_rfl)⟩
  let : Nonempty (Slot K) := ⟨zeroSlot hk⟩
  have hv := count_theta h hc (IU1635.prod_bound (parameters h).big a.bound
    (hs.trans second_lt_fourth.le))
  have hp := ch_power ((h _ le_rfl).trans succ_aleph0)
  let : Nontrivial (AddStage i) := stage_nontrivial i
  have hr := (((IU1631.exactTransfer K hk).1 (AddStage i)).2.2
    (stage_density hk i)).2 (stage_ccc i) hp
  obtain ⟨d⟩ := Cardinal.eq.mp ((mk_ord_toType _).trans hr.count.symm)
  exact ⟨thin_of_cc hc,hv.count.le,streams_product a.fusion (IU1638.retained_cc _) hk hp d,
    square_product a.fusion (IU1638.retained_cc _) a.painted d⟩

end IU1639.NamedGroup.Successive
