module
public import JointGroupsOlivePairExact

@[expose] public section
open scoped Classical Cardinal
open Cardinal Ordinal Order
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure IntervalLadderSystem (c d : Cardinal.{u}) where
  ladder : IntervalOrdinal c → IntervalOrdinal d → IntervalOrdinal c
  mono : ∀ i, StrictMono (ladder i)
  limit : ∀ i x, IsSuccLimit (ladder i x : Ordinal.{u})
  guesses : ∀ E : Set (IntervalOrdinal c), IsClub E → ∃ i, Set.range (ladder i) ⊆ E

theorem one_interval_for_addressed_hosts {c d : Cardinal.{u}} (hc : c.IsRegular)
    (huc : ℵ₀ < c) (hd : ℵ₀ ≤ d) (hdc : d < c) (hlarge : c < 2 ^ d)
    (L : IntervalLadderSystem c d) {H : Type u}
    (phi : H → Bool → IntervalOrdinal c → IntervalOrdinal c → Prop)
    (psi : H → IntervalOrdinal c → IntervalOrdinal c → IntervalOrdinal c → Prop)
    (hex : ∀ h, IntervalExclusion (phi h) (psi h))
    (hall : ∀ f : IntervalOrdinal c → IntervalOrdinal c → Bool,
      ∃ h : H, ∃ a : IntervalOrdinal c → IntervalOrdinal c, IntervalRealizes (phi h) (psi h) f a) :
    2 ^ d ≤ Cardinal.mk H := by
  let := Cardinal.noMaxOrder hd
  let k := intervalDistinctTags hc hdc L.ladder
  have hk : Function.Injective k := (intervalDistinctTags_strictMono hc hdc L.ladder).injective
  have habove : ∀ i x, L.ladder i x < k i := intervalDistinctTags_above hc hdc L.ladder
  have hs (s : IntervalOrdinal d → Bool) := hall (intervalBitTable k L.ladder s)
  choose h a ha using hs
  let e : IntervalOrdinal c ↪ IntervalOrdinal c := Function.Embedding.refl _
  have hC (s : IntervalOrdinal d → Bool) := sealedIntervalReflection_club hc huc e (phi (h s)) (a s)
  choose E hE hRef using hC
  have hj (s : IntervalOrdinal d → Bool) := L.guesses (E s) (hE s)
  choose j hj' using hj
  let enc (s : IntervalOrdinal d → Bool) := (h s,j s,a s (k (j s)))
  have he : Function.Injective enc := by
    intro s t ht
    have hH : h s = h t := congrArg Prod.fst ht
    have hJ : j s = j t := congrArg (fun x => x.2.1) ht
    have hD : a s (k (j s)) = a t (k (j s)) := by
      have hd' : a s (k (j s)) = a t (k (j t)) := congrArg (fun x => x.2.2) ht
      rw [← hJ] at hd'
      exact hd'
    funext ξ
    have hm := L.mono (j s) (Order.lt_succ ξ)
    have hm' := L.limit (j s) (Order.succ ξ)
    have hRs := hRef s _ (hj' s ⟨Order.succ ξ,rfl⟩)
    have hRt : SealedIntervalReflection e (phi (h s)) (a t) (L.ladder (j s) (Order.succ ξ)) := by
      rw [hH,hJ]
      exact hRef t _ (hj' t ⟨Order.succ ξ,rfl⟩)
    have ht' : IntervalRealizes (phi (h s)) (psi (h s)) (intervalBitTable k L.ladder t) (a t) := by
      rw [hH]
      exact ha t
    cases hs' : s ξ <;> cases ht'': t ξ
    · rfl
    · exact False.elim (intervalPair_excludes e _ _ (hex (h s)) k hk L.ladder L.mono habove
        s t (j s) ξ hs' ht'' (a s) (a t) (ha s) ht' hm' hm hRs hRt hD)
    · exact False.elim (intervalPair_excludes e _ _ (hex (h s)) k hk L.ladder L.mono habove
        t s (j s) ξ ht'' hs' (a t) (a s) ht' (ha s) hm' hm hRt hRs hD.symm)
    · rfl
  have hb := Cardinal.mk_le_of_injective he
  simp only [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_uzero,Cardinal.lift_ofNat,Cardinal.mk_bool,
    Cardinal.mk_ord_toType,Cardinal.mk_prod,Cardinal.mul_eq_self hc.1] at hb
  by_contra h
  exact (Cardinal.mul_lt_of_lt (hc.1.trans hlarge.le) (lt_of_not_ge h) hlarge).not_ge hb

#print axioms one_interval_for_addressed_hosts
end
end IU.Root.Ch17.JointGroups
