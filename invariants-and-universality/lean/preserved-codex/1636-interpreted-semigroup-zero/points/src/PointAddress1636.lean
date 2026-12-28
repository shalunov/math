import IU1636Windows

/-! Exact comparison of IU1645.Val with elements of the interpreted
cardinal. Addresses can be extracted below a local support. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632 IU1645
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}

theorem address_exists (x : Hosts.Point A) :
    ∃ a : Name A, ∀ i : Hosts.V, x.piece i ≤ beq a (tag i) := by
  let f (a : Name A) := ⨆ i : Hosts.V, x.piece i ⊓ beq a (tag i)
  obtain ⟨a,e⟩ := Raw.maximum f (Stable.any (f := fun i a => x.piece i ⊓ beq a (tag i))
    (fun _ => (Stable.const _).and (Stable.eq _)))
  have h : (⊤ : A) ≤ f a := by
    rw [e,← x.total]
    exact iSup_le fun i => le_iSup_of_le (tag i)
      (le_iSup_of_le i (le_inf le_rfl reflN))
  refine ⟨a,fun i => ?_⟩
  apply (le_inf le_rfl (le_top.trans h)).trans
  unfold f
  rw [inf_iSup_eq]
  refine iSup_le fun j => ?_
  by_cases q : i = j
  · subst j;exact inf_le_right.trans inf_le_right
  · exact (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
      ((disjoint_iff_inf_le.mp (x.apart q)).trans bot_le)

def addr (x : Hosts.Point A) : Name A := (address_exists x).choose

theorem addr_at (x : Hosts.Point A) (i : Hosts.V) : x.piece i ≤ beq (addr x) (tag i) :=
  (address_exists x).choose_spec i

theorem addr_total (x : Hosts.Point A) {p : A} : p ≤ mem (addr x) (oname lam.ord) := by
  apply (le_top.trans x.total.ge).trans
  exact iSup_le fun i => member (revN (addr_at x i)) (tag_mem i)

theorem addr_eq (x y : Hosts.Point A) : beq (addr x) (addr y) = x.agree y := by
  apply le_antisymm
  · let b := beq (addr x) (addr y)
    refine (le_inf le_rfl (le_top.trans x.total.ge)).trans ?_
    rw [inf_iSup_eq]
    refine iSup_le fun i => (le_inf le_rfl (le_top.trans y.total.ge)).trans ?_
    rw [inf_iSup_eq]
    refine iSup_le fun j => ?_
    by_cases h : i = j
    · subst j
      exact le_iSup_of_le i (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
    · have g : b ⊓ x.piece i ⊓ y.piece j ≤ beq (tag i) (tag j) :=
        transN (revN ((inf_le_left.trans inf_le_right).trans (addr_at x i)))
          (transN (inf_le_left.trans inf_le_left) (inf_le_right.trans (addr_at y j)))
      exact g.trans (((ordinal_list _).apart i j h).le.trans bot_le)
  · exact iSup_le fun i => transN (inf_le_left.trans (addr_at x i))
      (revN (inf_le_right.trans (addr_at y i)))

theorem local_address (a : Name A) :
    ∃ x : Hosts.Point A, mem a (oname lam.ord) ≤ beq a (addr x) := by
  let _ : Nonempty Hosts.V := mk_ne_zero_iff.mp
    ((mk_ord_toType lam).trans_ne (ne_of_gt (aleph0_pos.trans uncountable_lam)))
  obtain ⟨x,h⟩ := Index.select (fun i : Hosts.V => beq a (tag i))
    (show mem a (oname lam.ord) ≤ _ from ((ordinal_list _).covers _).le)
  refine ⟨x,(le_inf le_rfl (le_top.trans x.total.ge)).trans ?_⟩
  rw [inf_iSup_eq]
  exact iSup_le fun i => transN (h i) (revN (inf_le_right.trans (addr_at x i)))

def pt (U : Ultra A) (x : Hosts.Point A) := obj U (addr x)

theorem pt_eq (x y : Hosts.Point A) : pt U x = pt U y ↔ U.holds (x.agree y) := by
  rw [pt,pt,eq_obj,addr_eq]

theorem pt_in (U : Ultra A) (x : Hosts.Point A) : pt U x ∈ card U lam := U.up (addr_total x) U.top

theorem points (U : Ultra A) (v : Obj U) (h : v ∈ card U lam) :
    ∃ x, pt U x = v := by
  obtain ⟨a,rfl⟩ := onto U v
  obtain ⟨x,hx⟩ := local_address a
  exact ⟨x,((eq_obj U).mpr (U.up hx h)).symm⟩
end IU.Model1636.Extension
