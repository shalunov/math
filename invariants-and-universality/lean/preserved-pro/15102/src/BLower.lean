import BHost
import BTGuest
import BTCard
import BHQuotient

namespace Blocks
universe u
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups
variable {k : Type u} [Field k] {lie : Bool} {T : Set (Term k × Term k)}
  {n : ℕ} {μ a b q : Cardinal.{u}}

theorem legal_codes (he : Exact lie T n) (hμ : 1 ≤ μ) (ha : ℵ₀ ≤ a)
    (hk : #k ≤ a) {X : Type u} (hx : #X ≤ a) (D : (Fin (n+1) → X) → Bool) :
    ∃ G : Algebra k, #G.V ≤ a ∧ Member lie T n μ G.op ∧ Codes G D := by
  obtain ⟨A,ad,mo,m,hm,v,hv⟩ := he.2
  let _ := ad
  let _ := mo
  obtain ⟨G,add,modl,p,g,ht,hg,hd,hr⟩ := table_guest hm v hv D
  let _ := add
  let _ := modl
  refine ⟨⟨G,add,modl,p⟩,gen_card hg ha hk ?_,
    member_of_singletons ht (he.1 _ p ht) hμ g hg hd, g,hr⟩
  rw [mk_prod, lift_uzero, mk_fin, lift_natCast]
  exact (mul_le_mul' (natCast_le_aleph0.trans ha) hx).trans_eq (mul_eq_self ha)

/-- No nilpotence, identity, kernel, or deletion hypothesis on external hosts. -/
theorem arbitrary_lower (he : Exact lie T n) (hμ : ℵ₀ ≤ μ) (ha : ℵ₀ ≤ a)
    (hk : #k ≤ a) (hab : a ≤ b) {internal : Bool} (h : Budget lie T n μ a b q internal) :
    ArrayNumber (n+1) a b Bitslot.{u} ≤ q := by
  obtain ⟨J,H,hJ,hsize,hcover⟩ := h
  let e (j : J) : (H j).V ↪ Slot b := toOrdinalSlots (hsize j).1
  let bank (j : J) := hostRead (H j) (e j) n
  apply le_trans _ hJ
  apply (arrayCover_iff_number ha hab _).mp
  refine ⟨Set.range bank, mk_range_le, ?_⟩
  intro D
  obtain ⟨G,hg,hm,hr⟩ := legal_codes he (one_lt_aleph0.le.trans hμ) ha hk
    (mk_ord_toType a).le (fun x => (D x).down)
  obtain ⟨j,hj⟩ := hcover G hg hm
  exact ⟨bank j, ⟨j,rfl⟩, hostRead_receives (H j) (e j) D (codes_transport hr hj)⟩

end Blocks
