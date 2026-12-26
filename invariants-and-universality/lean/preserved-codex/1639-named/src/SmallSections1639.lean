import ImageSections1639
import StageGraphs1639

/-! Compress a named host to a family of small ordinary groups. The
index of the cut is chosen after the whole guest map is given. Each
cut consists of sections of the original host on the original piece. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open IU1631 IU1632
namespace IU1639.NamedGroup
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]

namespace Fiber
variable (K : Fiber κ B)

def name (x : K.Point) : Index B (Slot κ) :=
  let : Nonempty (Slot κ) := K.inhabited
  (Index.select x.val x.cover).choose

theorem name_injective : Function.Injective K.name := by
  let : Nonempty (Slot κ) := K.inhabited
  have read (x : K.Point) (i) : K.p ⊓ (K.name x).piece i ≤ x.val i :=
    (Index.select x.val x.cover).choose_spec i
  intro x y he
  refine Point.ext fun i => ?_
  have full : x.val i ≤ ⨆ j, (K.name x).piece j :=
    le_top.trans (K.name x).total.ge
  refine split_join full fun j _ hs hj => ?_
  have ht := hs.trans (x.small _)
  refine split_bit (x.only hs ((le_inf ht hj).trans (read x j))) fun eq => ?_
  subst j
  rw [he] at hj
  exact (le_inf ht hj).trans (read y _)

end Fiber

def extendIndex (i : Stage κ) (x : Index (AddStage i) (Slot κ)) :
    Index (AddFull κ) (Slot κ) where
  piece := addStageMap i ∘ x.piece
  total := by simp only [Function.comp_apply,← map_iSup,x.total,map_top]
  apart := by
    intro a b h
    rw [disjoint_iff,Function.comp_apply,Function.comp_apply,← map_inf,(x.apart h).eq_bot,map_bot]

theorem extendIndex_range (i : Stage κ) (l : Index (AddFull κ) (Slot κ))
    (v : Slot κ → AddStage i) (h : ∀ j, addStageMap i (v j) = l.piece j) :
    ∃ x, extendIndex i x = l := by
  have ht : (⨆ j, v j) = ⊤ := by
    apply addStageMap_injective i
    rw [map_iSup,map_top]
    exact (iSup_congr h).trans l.total
  have hd : ∀ ⦃a b⦄, a ≠ b → Disjoint (v a) (v b) := by
    intro a b hn
    apply disjoint_iff.mpr
    apply addStageMap_injective i
    rw [map_inf,h,h,(l.apart hn).eq_bot,map_bot]
  refine ⟨⟨v,ht,hd⟩,?_⟩
  have he : addStageMap i ∘ v = l.piece := funext h
  unfold extendIndex
  cases l
  congr

namespace Fiber
variable (K : Fiber κ (AddFull κ))

def cut (i : Stage κ) : Subgroup K.Point :=
  Subgroup.closure (Set.range (fun x => Function.invFun K.name (extendIndex i x)))

theorem cut_size (hk : ℵ₀ ≤ κ) (h : HypothesisA κ) (i : Stage κ) :
    #(K.cut i) ≤ κ := by
  let : Nontrivial (AddStage i) := stage_nontrivial i
  have hn := (stage_decoder (B := AddStage i) hk h (stage_density hk i) (stage_ccc i)).1.count
  exact subgroup_closure_card_le hk (mk_range_le.trans_eq hn)

theorem cut_map (hk : ℵ₀ ≤ κ) {S : Type u} [Group S] (hs : #S ≤ κ) (f : S →* K.Point) :
    ∃ i, ∃ g : S →* K.cut i, ∀ a b, g a = g b ↔ f a = f b := by
  obtain ⟨i,hi⟩ := stage_values (κ := κ) (B := AddFull κ) (S := AddStage (κ := κ))
    hk (add_ccc _) (addStageMap (κ := κ)) (addStage_mono κ) (addStage_dense hk)
    (slot_card_pair hk hs (mk_ord_toType κ).le)
    (fun z => (K.name (f z.1)).piece z.2)
  obtain ⟨v,hv⟩ := hi i le_rfl
  have hf (a) : f a ∈ K.cut i := by
    obtain ⟨x,hx⟩ := extendIndex_range i (K.name (f a)) (fun k => v (a,k))
      (fun k => congrFun hv (a,k))
    refine Subgroup.subset_closure ⟨x,?_⟩
    change Function.invFun K.name (extendIndex i x) = f a
    rw [hx,Function.leftInverse_invFun K.name_injective]
  exact ⟨i,f.codRestrict _ hf,fun a b => Subtype.ext_iff⟩

end Fiber

/-- One ordinary list independent of the guest and its congruence.
The homomorphism records exactly the equality relation on a refinement. -/
def Detects (p : B) (κ : Cardinal.{u}) (R : ℕ → B) {I : Type u}
    (Y : I → Type u) [∀ i, Group (Y i)] : Prop :=
  ∀ (S : Type u) [Group S], #S ≤ κ → ∀ D : EqValue B S, SectionModels p R D →
    ∃ i, ∃ s : B, ⊥ < s ∧ s ≤ p ∧ ∃ f : S →* Y i, ∀ a b, f a = f b ↔ s ≤ D.eq a b

theorem compress (hk : ℵ₀ ≤ κ) (h : HypothesisA κ)
    {p : AddFull κ} (hp : ⊥ < p) {V : ℕ → AddFull κ}
    {t : Bool} {q : Cardinal.{u}} (hf : Family t p κ V q) :
    ∃ (I : Type u) (Y : I → Type u) (inst : ∀ i, Group (Y i)), letI := inst
      #I ≤ q * #(AddFull κ) * Order.succ κ ∧ (∀ i, #(Y i) ≤ κ) ∧ Detects p κ V Y := by
  obtain ⟨J,H,hJ,hg,_,hc⟩ := hf
  let L := {z : J × AddFull κ // ⊥ < z.2 ∧ z.2 ≤ p}
  let K (z : L) : Fiber κ (AddFull κ) :=
    ⟨H z.val.1,z.val.2,z.property.2.trans (hg _),slot_nonempty hk⟩
  let I := L × Stage κ
  let Y (i : I) := ↥((K i.1).cut i.2)
  have hL : #L ≤ q * #(AddFull κ) := by
    refine (mk_subtype_le _).trans ?_
    rw [mk_prod,lift_id,lift_id,hJ]
  refine ⟨I,Y,(fun i => inferInstanceAs (Group ((K i.1).cut i.2))),?_,
    fun i => (K i.1).cut_size hk h i.2,?_⟩
  · unfold I Stage
    rw [mk_prod,lift_id,lift_id,mk_ord_toType]
    exact mul_le_mul' hL le_rfl
  intro S _ hS D hm
  let U := Roster.make D hS
  have he := (le_inf le_rfl (U.model hm)).trans (hc U.A)
  obtain ⟨j,hj⟩ := positivePiece hp he
  obtain ⟨F,hF⟩ := positivePiece hj inf_le_right
  let z : L := ⟨(j,_),hF,inf_le_left.trans inf_le_left⟩
  obtain ⟨f,hf⟩ := U.image (K z) (F := F) inf_le_right
  obtain ⟨i,g,heq⟩ := (K z).cut_map hk hS f
  exact ⟨(z,i),_,hF,z.property.2,g,fun a b => (heq a b).trans (hf a b)⟩

end IU1639.NamedGroup
