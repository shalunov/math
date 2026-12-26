import IU1635Names

/-! Local support bounds in the actual joint order. An antichain entry
is a complete condition. Only its lower occupied rows need be avoided,
because the eventual change leaves the entire top and Cohen parts fixed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}

variable {P X : Type u} [Preorder P]
local notation "V" => Stage (succ ν)
local notation "I" => Stage ν
local notation "T" => Stage θ
local notation "B" => PosetRO P

def Deciders (d : P → Set T) (K : Set T) (D : B) : Prop :=
  ∀ p, ∃ q ≤ p, ∃ u, q ≤ u ∧ d u ⊆ K ∧ (condition u ≤ D ∨ condition u ≤ Dᶜ)

theorem host_support (h : Hyp (succ ν) θ ν) (cc : CC P (succ ν))
    (d : P → Set T) (hd : ∀ p, #(d p) < ν)
    {μ : Cardinal.{u}} (hm : μ < θ) (hx : #X ≤ succ ν)
    (H : Stage μ → X → B) :
    ∃ K : Set T, #K < θ ∧ ∀ i x, Deciders d K (H i x) := by
  choose s hs hsign hdec using fun i x => signed_bank cc (H i x)
  let U (i : Stage μ) := ⋃ x : X, ⋃ u : s i x, d u.val
  have hu : ∀ i, #(U i) ≤ succ ν := fun i =>
    union_bound h.omega hx fun x => union_bound h.omega (hs i x)
      fun u => (hd u.val).le.trans (le_succ ν)
  have hK : #(⋃ i, U i) < θ := by
    apply (mk_iUnion_le _).trans_lt
    exact (mul_le_max _ _).trans_lt (max_lt_iff.mpr ⟨max_lt_iff.mpr
      ⟨(mk_ord_toType μ).trans_lt hm,(ciSup_le' hu).trans_lt h.large⟩,h.omega.trans_lt h.large⟩)
  refine ⟨_,hK,?_⟩
  intro i x p
  obtain ⟨q,hq,u,hu',hqu⟩ := hdec i x p
  exact ⟨q,hq,u,hqu,fun _ he => (mem_iUnion.mpr ⟨i,mem_iUnion.mpr
    ⟨x,mem_iUnion.mpr ⟨⟨u,hu'⟩,he⟩⟩⟩),hsign i x u hu'⟩

def Probes (d : P → Set T) (K : Set T) (t : I → Label P (succ ν)) (p : P) : Prop :=
  ∀ r ≤ p, ∀ y : I, ∃ q ≤ r, ∃ u, q ≤ u ∧ d u ⊆ K ∧ ∃ j, condition u ≤ (t y).piece j

/-- First make Λ-sized ground deciding banks. In the extension just
ν witnesses are needed, so the regularity of Λ bounds their indices
simultaneously on a refinement. This works also with the real factor. -/
theorem probe_support (h : Hyp (succ ν) θ ν) (cc : CC P (succ ν))
    (hp : Protects P V ν) (d : P → Set T) (hd : ∀ p, #(d p) < ν)
    (t : I → Label P (succ ν)) (p : P) :
    ∃ q ≤ p, ∃ K : Set T, #K ≤ ν ∧ Probes d K t q := by
  classical
  have bank (y : I) : ∃ s : Set P, #s ≤ succ ν ∧
      (∀ u ∈ s, ∃ j, condition u ≤ (t y).piece j) ∧ (⨆ u : s, condition u.val) = ⊤ := by
    obtain ⟨s,hs,ha,hp'⟩ := SparseNames.exists_deciding_antichain
      (fun u : P => ∃ j, condition u ≤ (t y).piece j)
      (fun u => condition_choose (p := u) (D := (t y).piece)
        (by rw [(t y).total]; exact le_top))
    refine ⟨s,lt_succ_iff.mp (cc s (fun _ hx _ hy h' => ha hx hy h')),hs,?_⟩
    apply eq_top_of_all_roSet
    intro r
    apply (roSet_iSup _ _).2
    intro z _
    obtain ⟨u,hu,v,hv,hvu⟩ := hp' z
    exact ⟨v,hv,⟨u,hu⟩,(condition_le_iff _ _).1 (condition_mono hvu)⟩
  choose s hs hd' ht using bank
  let e (y : I) : s y ↪ V := Classical.choice ((Cardinal.le_def _ _).1
    ((hs y).trans_eq (mk_ord_toType _).symm))
  let f (y : I) (z : V) := ⨆ u : {u : s y // e y u = z}, condition u.val.val
  have hf (y : I) : (⨆ z, f y z) = ⊤ := by
    apply top_unique
    rw [← ht y]
    exact iSup_le fun u => le_iSup_of_le (e y u) (le_iSup_of_le ⟨u,rfl⟩ le_rfl)
  obtain ⟨q,hq,b,hb⟩ := joint_witness_bound hp (mk_ord_toType ν).le f p hf
  have hi : #(Iic b) ≤ ν := by
    obtain ⟨c,hc⟩ := @exists_gt _ _ (Cardinal.noMaxOrder h.omega) b
    exact (mk_le_mk_of_subset (show Iic b ⊆ Iio c from fun _ hx => lt_of_le_of_lt hx hc)).trans
      (lt_succ_iff.mp (DeltaCount.stage_initial_small _))
  let U (y : I) := (e y) ⁻¹' Iic b
  let K := ⋃ y, ⋃ u : U y, d u.val.val
  have hK : #K ≤ ν := union_bound h.reg.aleph0_le (mk_ord_toType ν).le fun y =>
    union_bound h.reg.aleph0_le ((mk_preimage_of_injective _ _ (e y).injective).trans hi)
      fun u => (hd u.val.val).le
  refine ⟨q,hq,K,hK,?_⟩
  intro r hr y
  obtain ⟨z,hz,k,hk⟩ := condition_choose ((condition_mono hr).trans (hb y))
  obtain ⟨w,hw,u,hu⟩ := condition_choose hk
  obtain ⟨v,hv,hvu⟩ := (lower_mem_double _ _).1 ((condition_le_iff _ _).1 hu) w le_rfl
  have he : u.val ∈ U y := show e y u.val ≤ b from u.property.trans_le k.property
  exact ⟨v,hv.trans (hw.trans hz),u.val.val,hvu,fun _ hh =>
    (mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨⟨u.val,he⟩,hh⟩⟩),hd' y _ u.val.property⟩

end IU1635
