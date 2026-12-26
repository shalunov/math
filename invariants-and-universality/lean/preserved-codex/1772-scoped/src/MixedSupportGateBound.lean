import MixedSupportGateDensity

/-! Every small family of events on the actual full order has a single
least stage of support. This includes all bits of an arbitrary graph name. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedSupport.Gate
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual IU1635
open DeltaCount (Stage)
variable {θ ν : Cardinal.{u}} {g : Gates θ ν}
local notation "T" => Stage θ
local notation "V" => Stage (succ ν)
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

theorem before_condition (hν : ν.IsRegular) (t : T) (p : g.Full)
    (hp : ∀ z ∈ p.val.2.entries, z.1 < t) :
    (before hν g t).pull (condition ((before hν g t).read p)) = condition p := by
  let π := before hν g t
  refine le_antisymm ?_ ((π.read_condition _ _).2 le_rfl)
  intro v hv
  apply (lower_mem_double (principalDown g.Full p) v).2
  intro r hr
  have hd : π.read v ∈ roSet (condition (π.read p)) := hv
  obtain ⟨s,hs,hs'⟩ := (lower_mem_double (principalDown (g.Before t) (π.read p)) _).1 hd
    (π.read r) (π.mono hr)
  obtain ⟨w,hw,he⟩ := π.lift r s hs
  have hwp : π.read w ≤ π.read p := he.le.trans hs'
  exact ⟨w,hw,show w ≤ p from ⟨hwp.1,hwp.2.1,fun z hz => (hwp.2.2 ⟨hz,hp z hz⟩).1⟩⟩

theorem small_antichain
    (hc : DeltaCount.ChainCondition (succ (succ ν)) (@SparseNames.Compatible g.Full _))
    (b : PosetRO g.Full) :
    ∃ A : Set g.Full, #A ≤ succ ν ∧ (⨆ p : A, condition p.val) = b := by
  let D (p : g.Full) := condition p ≤ b ∨ condition p ≤ bᶜ
  have hd (p : g.Full) : ∃ q ≤ p, D q := by
    let d (i : Bool) := if i then b else bᶜ
    have h : condition p ≤ ⨆ i, d i := by
      refine le_top.trans ?_
      rw [← (sup_compl_eq_top : b ⊔ bᶜ = ⊤)]
      exact sup_le (le_iSup d true) (le_iSup d false)
    obtain ⟨q,hq,i,hi⟩ := condition_choose h
    exact ⟨q,hq,by cases i; exact Or.inr hi; exact Or.inl hi⟩
  obtain ⟨C,hC,hanti,hcover⟩ := SparseNames.exists_deciding_antichain D hd
  let A := {p ∈ C | condition p ≤ b}
  have hs : #A ≤ succ ν := (mk_le_mk_of_subset (sep_subset C _)).trans
    (Order.lt_succ_iff.1 (hc C fun _ hi _ hj ne => hanti hi hj ne))
  refine ⟨A,hs,le_antisymm (iSup_le fun w => w.property.2) ?_⟩
  apply le_of_positive_dense
  intro p hp
  obtain ⟨q,hq,r,hr,hqr⟩ := hcover p
  rcases hC q hq with h|h
  · exact ⟨r,hr,(condition_le_iff _ _).1
      (le_iSup_of_le (⟨q,hq,h⟩ : A) (condition_mono hqr))⟩
  · exact (incompatible_decided_signs r b ((condition_mono hr).trans
      ((condition_le_iff _ _).2 hp)) ((condition_mono hqr).trans h)).elim

private theorem bounded_union {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) {I : Type u} (hi : #I ≤ κ)
    (f : I → Set T) (h : ∀ i, #(f i) ≤ κ) : #(⋃ i, f i) ≤ κ :=
  (mk_iUnion_le f).trans ((mul_le_mul' hi (ciSup_le' h)).trans_eq
    ((mul_eq_max hk hk).trans (max_self _)))

theorem common_support (hν : ν.IsRegular) (hθ : succ ν < Order.cof T)
    (hc : DeltaCount.ChainCondition (succ (succ ν)) (@SparseNames.Compatible g.Full _))
    {J : Type u} (hj : #J ≤ succ ν) (b : J → PosetRO g.Full) :
    ∃ t : T, ∀ j, (before hν g t).saturate (b j) = b j := by
  choose A hs ha using fun j => small_antichain hc (b j)
  let U := ⋃ j, ⋃ p : A j, Prod.fst '' p.val.val.2.entries
  have ht := hν.aleph0_le.trans (le_succ ν)
  have hu : #U ≤ succ ν :=
    bounded_union ht hj _ fun j => bounded_union ht (hs j) _ fun p =>
      mk_image_le.trans (p.val.val.2.small.le.trans (le_succ ν))
  have hnc : ¬ IsCofinal U := fun he => (hu.trans_lt hθ).not_ge (Order.cof_le he)
  unfold IsCofinal at hnc
  push Not at hnc
  obtain ⟨t,ht'⟩ := hnc
  refine ⟨t,fun j => (before_fixed g hν t _).2 ?_⟩
  let π := before hν g t
  refine ⟨⨆ p : A j, condition (π.read p.val),?_⟩
  rw [Projection.pull_iSup,← ha j]
  apply iSup_congr
  intro p
  apply before_condition
  intro z hz
  exact ht' _ (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨p,⟨z,hz,rfl⟩⟩⟩)

theorem least_support (hν : ν.IsRegular) (hθ : succ ν < Order.cof T)
    (hc : DeltaCount.ChainCondition (succ (succ ν)) (@SparseNames.Compatible g.Full _))
    {J : Type u} (hj : #J ≤ succ ν) (b : J → PosetRO g.Full) :
    ∃ t : T, ∀ i : T, t ≤ i ↔ ∀ j, (before hν g i).saturate (b j) = b j := by
  let S : Set T := {i | ∀ j, (before hν g i).saturate (b j) = b j}
  have hs : S.Nonempty := common_support hν hθ hc hj b
  let t := wellFounded_lt.min S hs
  have ht : t ∈ S := wellFounded_lt.min_mem _ hs
  exact ⟨t,fun i => ⟨fun e j => fixed_mono g hν e (ht j),fun h =>
    le_of_not_gt fun e => wellFounded_lt.not_lt_min S (show i ∈ S from h) e⟩⟩


/-- Every actual binary name on the checked roster has all its membership
bits represented on one least proper prefix. This gives equality of the
checked bits without claiming equality of arbitrary unnormalized names. -/
theorem name_origin (hν : ν.IsRegular) (hθ : succ ν < Order.cof T)
    (hc : DeltaCount.ChainCondition (succ (succ ν)) (@SparseNames.Compatible g.Full _))
    (X : Name (PosetRO g.Full)) :
    ∃ t : T, ∀ i : T, t ≤ i ↔
      ∃ Y : Name (PosetRO (g.Before i)), ∀ x y,
        checkedGraphRead (succ ν).ord (succ ν).ord ((before hν g i).name Y) x y =
          checkedGraphRead (succ ν).ord (succ ν).ord X x y := by
  let b (j : V × V) := checkedGraphRead (succ ν).ord (succ ν).ord X j.1 j.2
  have hj : #(V × V) ≤ succ ν := by
    rw [mk_prod,Cardinal.lift_id,mk_ord_toType,mul_eq_self (hν.aleph0_le.trans (le_succ ν))]
  obtain ⟨t,ht⟩ := least_support hν hθ hc hj b
  refine ⟨t,fun i => (ht i).trans ?_⟩
  let π := before hν g i
  constructor
  · intro h
    refine ⟨graphMatrix L (fun x y => π.project (b (x,y))),?_⟩
    intro x y
    unfold checkedGraphRead
    rw [Projection.name_edge,ground_graphMatrix_read L (ordLabel_inj _)]
    exact h (x,y)
  · rintro ⟨Y,hY⟩ j
    apply (before_fixed g hν i _).2
    refine ⟨checkedGraphRead (succ ν).ord (succ ν).ord Y j.1 j.2,?_⟩
    have he := hY j.1 j.2
    unfold checkedGraphRead at he
    rw [Projection.name_edge] at he
    exact he

theorem site_name_origin {g : Gates (succ (succ ν)) ν} (hν : ν.IsRegular) (hCC : g.CC)
    (hprep : DeltaCount.ChainCondition (succ (succ ν))
      (@SparseNames.Compatible (Prep (succ (succ ν)) ν) _))
    (X : Name (PosetRO g.Full)) :
    ∃ t, ∀ i, t ≤ i ↔ ∃ Y : Name (PosetRO (g.Before i)), ∀ x y,
      checkedGraphRead (succ ν).ord (succ ν).ord ((before hν g i).name Y) x y =
        checkedGraphRead (succ ν).ord (succ ν).ord X x y :=
  name_origin hν ((lt_succ _).trans_eq
    (DeltaCount.stage_cof (isRegular_succ (hν.aleph0_le.trans (le_succ ν)))).symm)
    (g.mixed_outer_cc hν hprep hCC) X

end MixedSupport.Gate
