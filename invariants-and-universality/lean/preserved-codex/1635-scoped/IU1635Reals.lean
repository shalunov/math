import IU1635Names
import IU1635Cohen
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}


theorem add_size (h : Hyp Λ θ ν) : #(Add Λ) ≤ Λ := by
  let X := Stage Λ × Stage (ℵ₀ : Cardinal.{u})
  let f (p : Add Λ) : {s : Set (X × Bool) // #s < ℵ₀} :=
    ⟨p.graph,by
      let g (w : p.graph) : IU1637Cohen.dom p := ⟨w.val.1, w.val, w.property,rfl⟩
      have hi : Function.Injective g := by
        rintro ⟨⟨x,b⟩,hb⟩ ⟨⟨y,c⟩,hc⟩ e
        have he : x = y := congrArg Subtype.val e
        subst y
        exact Subtype.ext (Prod.ext rfl (p.functional hb hc))
      exact (mk_le_of_injective hi).trans_lt p.small⟩
  have hi : Function.Injective f := fun _ _ e => IU1637Cohen.graph_ext (congrArg Subtype.val e)
  have hx : #X ≤ Λ := prod_bound h.omega (mk_ord_toType Λ).le ((mk_ord_toType _).trans_le h.omega)
  apply (mk_le_of_injective hi).trans
  apply DeltaCount.small_subsets_card_le h.omega h.omega _ (powerlt_aleph0 h.omega).le
  rw [mk_prod,Cardinal.lift_uzero]
  have hb : Cardinal.lift.{u} #Bool ≤ Λ := by
    rw [← mk_uLift]
    exact (Cardinal.lt_aleph0_iff_finite.mpr inferInstance).le.trans h.omega
  exact (mul_le_max _ _).trans (max_le (max_le hx hb) h.omega)

theorem reals_size (h : Hyp Λ θ ν) : #(WithReals Λ θ ν) ≤ θ :=
  prod_bound h.big ((add_size h).trans h.large.le) (prep_size h).le

theorem reals_cc (h : Hyp Λ θ ν) : CC (WithReals Λ θ ν) Λ :=
  DeltaCount.small_factor_product_cc (isRegular_succ h.omega)
    ((add_size h).trans_lt (lt_succ _)) (prep_cc h)

theorem reals_middle (h : Hyp Λ θ ν) : Protects (WithReals Λ θ ν) (Stage Λ) ν := by
  obtain rfl := h.next
  have hm := coherent_preparation_middle_protection (A := Stage θ) h.reg h.sm
  exact (product_protects_named_chain hm
    (fun i => lt_succ_iff.mp (DeltaCount.stage_initial_small i))
    (cohen_named_pair h.reg.aleph0_le hm)
    (Classical.choice (stage_nonempty_of_regular (isRegular_succ h.reg.aleph0_le)))).orderIso
      OrderIso.prodComm

end IU1635
