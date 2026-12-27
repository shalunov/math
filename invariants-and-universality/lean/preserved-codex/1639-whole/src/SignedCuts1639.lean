import ProductChain1639

/-! Complete bounded-stage maps and simultaneous support for all bits
of an arbitrary final Boolean multiplication table. -/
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

def restrictMap (P : Type) [Preorder P] (i : Stage K) :
    OpenMap (P × Columns) (P × Short i) where
  f z := (z.1,project (initialCoords i) z.2)
  mono _ _ h := ⟨h.1,project_mono _ h.2⟩
  lift z x h := by
    obtain ⟨q,hq,he,_⟩ := lift_refinement le_rfl z.2 x.2 h.2
    exact ⟨(x.1,q),⟨h.1,hq⟩,⟨le_rfl,(project_le_iff _ _).mpr he⟩⟩

abbrev cutHom (P : Type) [Preorder P] (i : Stage K) :
    CompleteLatticeHom (Cut P i) (All P) := (restrictMap P i).hom

theorem cut_injective (i : Stage K) : Function.Injective (cutHom P i) :=
  (restrictMap P i).inj fun x => ⟨(x.1,x.2.val),Prod.ext rfl (project_fix _)⟩

theorem cut_principal (i : Stage K) (p : P) (q : Short i) :
    cutHom P i (condition (p,q)) = condition (p,q.val) := by
  apply le_antisymm
  · apply le_of_positive_dense
    rintro ⟨x,y⟩ h
    have hm := ((restrictMap P i).mem _ (x,y)).mp h
    obtain ⟨z,hz,hz'⟩ := (lower_mem_double (principalDown (P × Short i) (p,q))
      (x,project _ y)).mp hm _ le_rfl
    have hle : z ≤ (p,q) := hz'
    obtain ⟨r,hr,he,_⟩ := lift_refinement le_rfl y z.2 hz.2
    exact ⟨(z.1,r),⟨hz.1,hr⟩,(condition_le_iff _ _).mp
      (condition_mono ⟨hle.1,he.trans hle.2⟩)⟩
  · apply ((restrictMap P i).hit _ _).mpr
    exact condition_mono ⟨le_rfl,(project_le_iff _ _).mpr le_rfl⟩

theorem cut_bit (hc : IU1635.CC (P × Columns) K) (b : All P) :
    ∃ i : Stage K, ∀ j ≥ i, ∃ a : Cut P j, cutHom P j a = b := by
  have hk := second_regular.{0}.aleph0_le
  have hcc : IU1635.CC (P × Columns) (Order.succ ℵ₁) := by
    rw [succ_one]
    exact hc
  obtain ⟨U,hU,hb⟩ := IU1635.Gates.event_bank hcc b
  rw [succ_one] at hU
  choose k hk' using fun u : U =>
    bounded hk (u.val.2.small.le.trans hk) (fun x => x.val.1)
  obtain ⟨i,hi⟩ := bounded hk hU k
  refine ⟨i,fun j hj => ?_⟩
  have hr (u : U) : Retains (initialCoords j) u.val.2 :=
    fun x hx => ((hk' u ⟨x,hx⟩).trans (hi u)).trans_le hj
  refine ⟨⨆ u : U, condition (u.val.1,(⟨u.val.2,hr u⟩ : Short j)),?_⟩
  rw [map_iSup,hb]
  exact iSup_congr fun u => cut_principal _ _ _

theorem cut_array (hc : IU1635.CC (P × Columns) K) (hx : #X ≤ K) (v : X → All P) :
    ∃ i : Stage K, ∀ j ≥ i, ∃ w : X → Cut P j, cutHom P j ∘ w = v := by
  choose k hk using fun x => cut_bit hc (v x)
  obtain ⟨i,hi⟩ := bounded second_regular.aleph0_le hx k
  refine ⟨i,fun j hj => ?_⟩
  choose f hf using fun x => hk x j ((hi x).le.trans hj)
  exact ⟨f,funext hf⟩

theorem cut_table (hc : IU1635.CC (P × Columns) K) (A : Table K (All P)) :
    ∃ i : Stage K, ∀ j ≥ i, ∃ T : Table K (Cut P j), push (cutHom P j) T = A := by
  have hk := second_regular.{0}.aleph0_le
  have hs : #(Slot K) ≤ K := (mk_ord_toType _).le
  obtain ⟨i,hi⟩ := cut_array hc hs A.1
  obtain ⟨l,hl⟩ := cut_array hc (slot_card_pair hk hs (slot_card_pair hk hs hs)) A.2
  refine ⟨max i l,fun j hj => ?_⟩
  obtain ⟨d,hd⟩ := hi j ((le_max_left _ _).trans hj)
  obtain ⟨t,ht⟩ := hl j ((le_max_right _ _).trans hj)
  exact ⟨(d,t),Prod.ext hd ht⟩

end IU1639.NamedGroup.Successive
