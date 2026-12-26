import Stable1639
import Relative1639
import AddDecoders1639

/-! Ground hosts for arbitrary identity names over the small stages.
The one ground host works on every refinement for all checked class-two
guests there and continues to satisfy the laws after inclusion. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open EastonBV EastonBV.Name IU1631
namespace IU1639
universe u
variable {B C : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
  {κ : Cardinal.{u}}

def checkedLaws (p : B) (V : ℕ → B) {G : Type u} [Group G] (s : G ↪ Slot κ) : Prop :=
  p ≤ lawsAt κ (asSet (fun n : NatKey.{u} => V n.down))
    (asSet (bit B ∘ (guestCode s).1)) (asSet (bit B ∘ (guestCode s).2))

theorem checked_up (p : B) (V : ℕ → B) {G : Type u} [Group G] (s : G ↪ Slot κ)
    (h : checkedLaws p V s) (e : CompleteLatticeHom B C) :
    checkedLaws (e p) (e ∘ V) s := by
  apply (lawsAt_relative _ _ _).mpr
  have hg := (lawsAt_relative p V s).mp h
  intro w hw
  refine hg w (fun hn => hw ?_)
  change e p ⊓ e (V (equationCode w)) = ⊥
  rw [← map_inf,hn,map_bot]

theorem ground_named_host (hk : ℵ₀ ≤ κ) (h : HypothesisA κ) (V : ℕ → B)
    (p : B) (hp : ⊥ < p) :
    ∃ q : B, ⊥ < q ∧ q ≤ p ∧
      ∃ (H : Type u) (_ : Group H) (s : H ↪ Slot κ),
        ClassTwo H ∧ checkedLaws q V s ∧
        ∀ r : B, ⊥ < r → r ≤ q →
          ∀ (G : Type u) [Group G] (g : G ↪ Slot κ), ClassTwo G → checkedLaws r V g →
            ∃ f : G →* H, Function.Injective f := by
  obtain ⟨q,hq,hqp,he⟩ := stable_exponents V p hp
  let E := decided q V
  obtain ⟨H,inst,hH,hm,hr⟩ := GroupHost.joint hk h _ _
    (GroupLaws.n_dvd_m E) (GroupLaws.n_dvd_choose E)
  refine ⟨q,hq,hqp,H,inst,toOrdinalSlots hH,hm.1,?_,?_⟩
  · apply (lawsAt_relative _ _ _).mpr
    intro w hw
    let r := q ⊓ V (equationCode w)
    obtain ⟨em,en⟩ := he r (bot_lt_iff_ne_bot.mpr hw) inf_le_left
    have hh : GroupModels (decided r V) H := by
      apply (GroupLaws.models_iff _ hm.1).mpr
      rw [em,en]
      exact hm.2
    exact hh w inf_le_right
  · intro r hpos hrq G _ g hclass hG
    have hg := (lawsAt_relative r V g).mp hG
    have hE : GroupModels E G := by
      intro w hw
      apply hg
      change r ⊓ V (equationCode w) ≠ ⊥
      rw [inf_eq_left.mpr (hrq.trans hw)]
      exact hpos.ne'
    exact hr G (Cardinal.mk_le_of_injective g.injective |>.trans_eq (mk_ord_toType _))
      ⟨hclass,(GroupLaws.models_iff E hclass).mp hE⟩
end IU1639
