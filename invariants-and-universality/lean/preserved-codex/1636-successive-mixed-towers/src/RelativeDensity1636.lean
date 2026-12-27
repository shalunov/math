import RelativeBasis1636

/-! Lower bound against arbitrary names for a dense list in the
quotient. A single bit beyond the joint bound splits the proposed list. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal EastonGround IU1631 IU1632 IU1633 DeltaCount Order Set
variable {P : Type} [Preorder P] {F : Table P} {e : Roster}
local notation "B" => PosetRO P
local notation "D" => PosetRO (Pair F e)

theorem relative_lower (hp : IU1635.RegularProtection P) {I : Type}
    {u : B} (hu : u ≠ ⊥) {d : I → D} (hd : RelativeDense u d) : lam ≤ #I := by
  by_contra! hsmall
  obtain ⟨p,hp'⟩ := exists_below hu
  let U (i : I) (z : Labels) := event (witness (d i) z)
  obtain ⟨q,hq,z,hz⟩ := joint_witness_bound (hp regular_lam hsmall) le_rfl U p
    (fun i => witness_total (d i))
  obtain ⟨a,ha⟩ := (Cardinal.noMaxOrder uncountable_lam.le).exists_gt z
  let b := pull F e (condition q) ⊓ Pair.real F e a 0
  have hb : b ≠ ⊥ := by
    obtain ⟨t,_,ht,hb⟩ := Pair.fresh (Pair.empty F e q)
      (z := z) (by intro x hx; exact (Finset.notMem_empty x hx).elim) ha true
    have htb : condition t ≤ b := le_inf
      ((pull_iff t _).mpr (by rw [ht]; exact le_rfl)) hb
    exact fun he => positive t (bot_unique (htb.trans_eq he))
  obtain ⟨i,v,hne,hv⟩ := hd b hb
    (inf_le_left.trans (pull_order.mpr ((condition_mono hq).trans hp')))
  obtain ⟨s,hs⟩ := exists_below hne
  have hs' := (pull_iff s _).mp (hs.trans inf_le_left)
  have hsq := (pull_iff s _).mp ((hs.trans hv).trans inf_le_left)
  obtain ⟨l,hl,k,hk⟩ := condition_choose (hsq.trans (hz i))
  obtain ⟨m,hm,x,hx,hmx⟩ := event_refine hk
  have hms := hm.trans hl
  rcases hx with hzero|⟨r,rfl,hr,hrd⟩
  · have hsx : s.move hms ≤ s := ⟨hms,le_rfl⟩
    apply positive (s.move hms)
    exact bot_unique ((le_inf ((pull_iff _ _).mpr (condition_mono hmx))
      ((condition_mono hsx).trans (hs.trans inf_le_right))).trans_eq hzero)
  · obtain ⟨t,ht,htm,hbit⟩ := (r.move hmx).fresh (z := k.val) hr
      ((mem_Iic.mp k.property).trans_lt ha) false
    have htr : t ≤ r := ht.trans ⟨hmx,le_rfl⟩
    have htv : condition t ≤ pull F e v := (pull_iff _ _).mpr
      (by rw [htm]; exact (condition_mono hms).trans hs')
    have htb := (le_inf htv ((condition_mono htr).trans hrd)).trans hv
    exact positive t (bot_unique ((le_inf (htb.trans inf_le_right)
      (show condition t ≤ (Pair.real F e a 0)ᶜ from hbit)).trans inf_compl_eq_bot.le))

end IU.Model1636.Steps
