import SignedCuts1639

/-! An internal bound uses local representatives. A set of representatives
need not contain all the sections obtained by mixing its members. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {B : Type} [CompleteBooleanAlgebra B] {p q r : B} {κ μ : Cardinal.{0}}
variable {C : Type} [CommGroup C] {G H : Type} [Group G] [Group H]
    {m n : ℕ}

def Net (κ : Cardinal.{0}) (D : EqValue B G) : Prop :=
  ∃ f : Slot κ → G, ∀ x, ⊤ ≤ ⨆ i, D.eq x (f i)

theorem net_of_family {I : Type} {D : EqValue B G} (hi : #I ≤ κ) (f : I → G)
    (hf : ∀ x, ⊤ ≤ ⨆ i, D.eq x (f i)) : Net κ D := by
  classical
  let e := toOrdinalSlots hi
  let w (i : Slot κ) := if h : ∃ j, e j = i then f h.choose else 1
  refine ⟨w,fun x => (hf x).trans (iSup_le fun j => le_iSup_of_le (e j) ?_)⟩
  have h : ∃ a, e a = e j := ⟨j,rfl⟩
  unfold w
  rw [dite_eq_left h,e.injective h.choose_spec]

theorem net_points (L : Fiber K B) : Net K L.congruence := by
  choose f hf using fun i => L.extend_label (inf_le_left : L.p ⊓ L.A.1 i ≤ L.p) i inf_le_right
  refine ⟨f,fun x => ?_⟩
  rw [← sup_inf_inf_compl (x := (⊤ : B)) (y := L.p)]
  apply sup_le
  · refine x.decide inf_le_right fun i s _ hs => le_iSup_of_le i ?_
    refine le_iInf fun j => over fun _ hr hj => ?_
    exact split_bit (x.only (hr.trans hs) hj) fun h =>
      h ▸ ((hr.trans hs).trans ((le_inf (x.small _) (x.typed _)).trans (hf i)))
  · refine le_iSup_of_le (zeroSlot second_regular.aleph0_le) (le_iInf fun j => ?_)
    exact over fun _ hr hj =>
      ((le_inf (hj.trans (x.small _)) (hr.trans inf_le_right)).trans_eq inf_compl_eq_bot).trans bot_le

theorem net_roster {D : EqValue B G} (h : Net κ D) (s : #G ≤ μ) :
    Net κ (fib (Roster.make D s) ⊤).congruence := by
  let U := Roster.make D s
  obtain ⟨f,hf⟩ := h
  refine ⟨fun i => pointHom U ⊤ (f i),fun x => cases_pt U x fun q _ a ha => ?_⟩
  exact split_join (le_top.trans (hf a)) fun i _ hr hi => le_iSup_of_le i
    (joinEq (hr.trans ha) ((pt_iff U le_top _ _).mpr hi))

theorem thin_index {I : Type} (ht : Thin κ B) (t : Index B I) :
    #{i : I // t.piece i ≠ ⊥} ≤ κ := by
  let J := {i : I // t.piece i ≠ ⊥}
  let f (i : J) := t.piece i.val
  have hd (i j : J) (h : i ≠ j) : Disjoint (f i) (f j) :=
    t.apart (fun e => h (Subtype.ext e))
  have he : Function.Injective f := by
    intro i j hij
    by_contra h
    have hc := hd i j h
    rw [← hij,disjoint_self] at hc
    exact i.property hc
  rw [← mk_range_eq f he]
  refine ht _ ⟨?_,?_⟩
  · rintro ⟨i,hi⟩
    exact i.property hi
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
  exact hd i j (fun e => h (congrArg f e))

theorem net_subgroup (hk : ℵ₀ ≤ κ) (ht : Thin κ B) {D : EqValue B G}
    (h : Net κ D) (L : Subgroup G) : Net κ (pullEq D L.subtype) := by
  obtain ⟨f,hf⟩ := h
  let b (i : Slot κ) (x : L) := D.eq (f i) x.val
  choose t ht' using fun i => Index.select (b i) le_rfl
  let S (i : Slot κ) : Set L := {x | (t i).piece x ≠ ⊥}
  have hs : #(⋃ i, S i) ≤ κ :=
    (mk_iUnion_le S).trans ((mul_le_mul' (mk_ord_toType _).le
      (ciSup_le' fun i => thin_index ht (t i))).trans_eq (Cardinal.mul_eq_self hk))
  refine net_of_family hs Subtype.val fun x => split_join (hf x.val) fun i q _ he => ?_
  apply split_at (t i)
  intro y
  by_cases hy : (t i).piece y = ⊥
  · rw [hy,inf_bot_eq]
    exact bot_le
  have hs' : y ∈ ⋃ i, S i := Set.mem_iUnion.mpr ⟨i,hy⟩
  refine le_iSup_of_le ⟨y,hs'⟩ (joinEq (D := D) (x := x.val) (z := y.val) (inf_le_left.trans he) ?_)
  exact (le_inf ((inf_le_left.trans (flipEq he)).trans (le_iSup (b i) x))
    inf_le_right).trans (ht' i y)

theorem small_closure (hk : ℵ₀ ≤ κ) {D : EqValue B G} (h : Net κ D) :
    ∃ L : Subgroup G, #L ≤ κ ∧ ∀ x, ⊤ ≤ ⨆ y : L, D.eq x y.val := by
  obtain ⟨f,hf⟩ := h
  let L := Subgroup.closure (Set.range f)
  refine ⟨L,subgroup_closure_card_le hk (mk_range_le.trans_eq (mk_ord_toType _)),
    fun x => (hf x).trans (iSup_le fun i => ?_)⟩
  exact le_iSup (fun y : L => D.eq x y.val) ⟨f i,Subgroup.subset_closure ⟨i,rfl⟩⟩

end IU1639.NamedGroup.Successive
