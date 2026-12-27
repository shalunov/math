import ProductLadders1639

/-! Boolean interval reflection for hosts with κ local addresses.
Both colors and the address lookup close at the same ordinal. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {B Y : Type} [CompleteBooleanAlgebra B] {p q r : B}
abbrev Rung := Slot (ℵ₁ : Cardinal.{0})
abbrev Ladder := IntervalLadderSystem K ℵ₁
variable {L : Ladder}

structure Test (B Y : Type) [CompleteBooleanAlgebra B] where
  eq : Y → Y → B
  v : Tag → Y
  net : ∀ x, ⊤ ≤ ⨆ i, eq x (v i)
  sym : ∀ x y, eq x y ≤ eq y x
  trans : ∀ x y z, eq x y ⊓ eq y z ≤ eq x z
  phi : Bool → Y → Y → B
  changeL : ∀ b x y z, eq x y ⊓ phi b x z ≤ phi b y z
  changeR : ∀ b x y z, eq x y ⊓ phi b z x ≤ phi b z y

def Under (u : Index B Tag) (z : Tag) := ⨆ x : Set.Iio z, u.piece x.val

theorem join_bounds (u v : Index B Tag) :
    ∃ w : Index B Tag, ∀ z, Under w z ≤ Under u z ⊓ Under v z := by
  let : Nonempty Tag := ⟨zeroSlot second_regular.aleph0_le⟩
  let F (i : Tag) := (⨆ x : Set.Iic i, u.piece x.val) ⊓ (⨆ x : Set.Iic i, v.piece x.val)
  have ht : ⊤ ≤ ⨆ i, F i := by
    refine split_join u.total.ge fun i _ _ hi =>
      split_join (le_top.trans v.total.ge) fun j _ hj he => le_iSup_of_le (max i j) ?_
    exact le_inf (le_iSup_of_le ⟨i,Set.mem_Iic.mpr (le_max_left _ _)⟩ (hj.trans hi))
      (le_iSup_of_le ⟨j,Set.mem_Iic.mpr (le_max_right _ _)⟩ he)
  obtain ⟨w,hw⟩ := Index.select F ht
  refine ⟨w,fun z => iSup_le fun i => ((top_inf_eq _).ge.trans (hw i.val)).trans ?_⟩
  exact inf_le_inf (iSup_le fun x =>
    le_iSup_of_le ⟨x.val,Set.mem_Iio.mpr (lt_of_le_of_lt x.property i.property)⟩ le_rfl)
    (iSup_le fun x => le_iSup_of_le ⟨x.val,Set.mem_Iio.mpr (lt_of_le_of_lt x.property i.property)⟩ le_rfl)

namespace Test
variable (T : Test B Y)

def Closed (a : Tag → Y) (p : B) (z : Tag) : Prop :=
  (∀ i < z, p ≤ ⨆ x : Set.Iio z, T.eq (a i) (T.v x.val)) ∧
  ∀ x < z, ∀ i < z, ∀ k > i, ∀ b, p ⊓ T.phi b (T.v x) (a k) ≤
    ⨆ j : Set.Ioo i z, T.phi b (T.v x) (a j.val)

theorem reflected (a : Tag → Y) :
    ∃ f : Tag → Tag → Index B Tag, ∀ z p, p ≤ closedAt f z → T.Closed a p z := by
  classical
  let : Nonempty Tag := ⟨zeroSlot second_regular.aleph0_le⟩
  choose u hu using fun i => Index.select _ (T.net (a i))
  let E (x i : Tag) (b : Bool) (k : Tag) := if i < k then T.phi b (T.v x) (a k) else ⊥
  choose v hv using fun x i b => Index.select (E x i b) le_rfl
  choose w hw using fun x i => join_bounds (v x i false) (v x i true)
  choose f hf using fun x i => join_bounds (u i) (w x i)
  refine ⟨f,fun z p h => ?_⟩
  have he (x i : Set.Iio z) :=
    (h.trans (iInf_le_of_le x (iInf_le _ i))).trans (hf x.val i.val z)
  constructor
  · intro i hi
    let j : Set.Iio z := ⟨i,hi⟩
    exact ((he j j).trans inf_le_left).trans (iSup_mono fun k =>
      (top_inf_eq _).ge.trans (hu _ _))
  intro x hx i hi k hik b
  have hv' : p ≤ Under (v x i b) z := by
    have hh := ((he ⟨x,hx⟩ ⟨i,hi⟩).trans inf_le_right).trans (hw _ _ _)
    cases b
    · exact hh.trans inf_le_left
    exact hh.trans inf_le_right
  refine split_join (inf_le_left.trans hv') fun j _ hr hj => ?_
  have hk : T.phi b (T.v x) (a k) ≤ ⨆ k, E x i b k :=
    le_iSup_of_le k (ite_eq_left hik).ge
  have ht := (le_inf ((hr.trans inf_le_right).trans hk) hj).trans (hv x i b j.val)
  unfold E at ht
  split at ht
  · rename_i hlt
    exact le_iSup_of_le ⟨j.val,hlt,j.property⟩ ht
  exact ht.trans bot_le

def Seal (L : Ladder) (a : Tag → Y) (p : B) (i x : Tag) : Prop :=
  (∀ ξ, T.Closed a p (L.ladder i ξ)) ∧
    p ≤ T.eq (a (intervalDistinctTags second_regular first_lt_second L.ladder i)) (T.v x)

theorem sealing (h : Reflects B L) (a : Tag → Y) (hp : ⊥ < p) :
    ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ i x, T.Seal L a q i x := by
  obtain ⟨f,hf⟩ := T.reflected a
  obtain ⟨i,hi⟩ := refine_sup (le_top.trans (h f)) hp
  let j := intervalDistinctTags second_regular first_lt_second L.ladder i
  obtain ⟨x,hx⟩ := refine_sup (le_top.trans (T.net (a j))) hi
  exact ⟨_,hx,inf_le_left.trans inf_le_left,i,x,fun ξ => hf _ _
    (inf_le_left.trans (inf_le_right.trans (iInf_le _ ξ))),inf_le_right⟩
end Test

end IU1639.NamedGroup.Successive
