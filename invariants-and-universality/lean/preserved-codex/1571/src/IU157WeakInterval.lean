module
public import JointGroupsOneIntervalExact

/-! The weak one-interval argument for Theorem 15.7.1 (uni:mbo:olive).
The additional edge φ₀(a,c) is obtained by reflecting two tests simultaneously. -/

@[expose] public section
open scoped Classical Cardinal
open Cardinal Ordinal Order
universe u
namespace IU.Root.Ch17.JointGroups.Boundary

/-- Take the diagonal intersection of the published reflection clubs, one for each
address of the extra parameter in the conjunction. -/
private theorem weakReflectionClub {c : Cardinal.{u}} {Y : Type u} (hc : c.IsRegular)
    (huc : ℵ₀ < c) (e : Y ↪ IntervalOrdinal c) (phi : Bool → Y → Y → Prop)
    (a : IntervalOrdinal c → Y) :
    ∃ E : Set (IntervalOrdinal c), IsClub E ∧ ∀ γ ∈ E,
      (∀ i < γ, e (a i) < γ) ∧
      (∀ (x y : Y) (i k : IntervalOrdinal c) (b : Bool), e x < γ → e y < γ →
        i < γ → i < k → phi false x (a k) → phi b y (a k) →
        ∃ j, i < j ∧ j < γ ∧ phi false x (a j) ∧ phi b y (a j)) := by
  let := Cardinal.noMaxOrder hc.1
  let := cardinalOrder_regular hc
  have hω : Order.cof (IntervalOrdinal c) ≠ ℵ₀ := by
    rw [Ordinal.cof_toType, hc.cof_ord]
    exact huc.ne'
  let test (v : IntervalOrdinal c) (b : Bool) (y z : Y) :=
    (∃ x, e x = v ∧ phi false x z) ∧ phi b y z
  choose E hE R using fun v => sealedIntervalReflection_club hc huc e (test v) a
  refine ⟨_, IsClub.diag hω hE, ?_⟩
  intro γ hγ
  constructor
  · intro i hi
    exact (R i γ (hγ i hi)).1 i hi
  · intro x y i k b hx hy hi hik h₀ h₁
    obtain ⟨j, hij, hj, ⟨x', he, hp⟩, hq⟩ :=
      (R (e x) γ (hγ _ hx)).2 y i k b hy hi hik ⟨⟨x, rfl, h₀⟩, h₁⟩
    have hxx := e.injective he
    subst x'
    exact ⟨j, hij, hj, hp, hq⟩

/-- In one host with at most c tuples, the long diagrams force the full H⁺. -/
theorem weak_interval {c d : Cardinal.{u}} (hc : c.IsRegular) (huc : ℵ₀ < c)
    (hd : ℵ₀ ≤ d) (hdc : d < c) (hlarge : c < 2 ^ d) (L : IntervalLadderSystem c d)
    {Y : Type u} (hY : Cardinal.mk Y ≤ c) (phi : Bool → Y → Y → Prop)
    (psi : Y → Y → Y → Prop)
    (h : ∀ f : IntervalOrdinal c → IntervalOrdinal c → Bool, ∃ a, IntervalRealizes phi psi f a) :
    ∃ a b z w, phi false a b ∧ phi true b z ∧ phi true b w ∧ psi a z w ∧
      phi false a z ∧ phi false a w ∧ phi false z w := by
  let := Cardinal.noMaxOrder hd
  let e : Y ↪ IntervalOrdinal c := Classical.choice
    ((Cardinal.le_def _ _).mp (hY.trans_eq (Cardinal.mk_ord_toType c).symm))
  let k := intervalDistinctTags hc hdc L.ladder
  have hk : Function.Injective k := (intervalDistinctTags_strictMono hc hdc L.ladder).injective
  choose a ha using fun s => h (intervalBitTable k L.ladder s)
  choose E hE R using fun s => weakReflectionClub hc huc e phi (a s)
  choose j hj using fun s => L.guesses (E s) (hE s)
  let enc (s : IntervalOrdinal d → Bool) := (j s, e (a s (k (j s))))
  by_contra hex
  have clash (s t : IntervalOrdinal d → Bool) (he : enc s = enc t)
      (ξ : IntervalOrdinal d) (hs : s ξ = false) (ht : t ξ = true) : False := by
    let i := j s
    have hJ : i = j t := congrArg Prod.fst he
    have hD : a s (k i) = a t (k i) := by
      have eq : a s (k i) = a t (k (j t)) := e.injective (congrArg Prod.snd he)
      rwa [← hJ] at eq
    let γ := L.ladder i (Order.succ ξ)
    have hγk : γ < k i := intervalDistinctTags_above hc hdc L.ladder i _
    have hRs := R s γ (hj s ⟨Order.succ ξ, rfl⟩)
    have hRt := R t γ (hj t ⟨Order.succ ξ, by rw [← hJ]⟩)
    obtain ⟨p, hp, hp'⟩ := interval_between_limit (L.mono i (Order.lt_succ ξ))
      (L.limit i (Order.succ ξ))
    have zero (x) (hx : L.ladder i ξ < x) (hx' : x ≤ γ) :=
      (intervalBitTable_on k hk L.ladder L.mono s x i ξ ⟨hx, hx'⟩).trans hs
    have hA : phi false (a s p) (a s (k i)) := by
      have hpw := (ha s).1 (hp'.trans hγk)
      rwa [zero p hp hp'.le] at hpw
    have hAt : phi false (a s p) (a t (k i)) := hD ▸ hA
    have hP := hRs.1 p hp'
    obtain ⟨q, hpq, hq, hab, _⟩ := hRt.2 (a s p) (a s p) p (k i) false
      hP hP hp' (hp'.trans hγk) hAt hAt
    have hB : phi true (a t q) (a s (k i)) := by
      have hqw := (ha t).1 (hq.trans hγk)
      have bit := (intervalBitTable_on k hk L.ladder L.mono t q i ξ
        ⟨hp.trans hpq, hq.le⟩).trans ht
      rwa [bit, ← hD] at hqw
    obtain ⟨r, hqr, hr, haz, hbz⟩ := hRs.2 (a s p) (a t q) q (k i) true
      hP (hRt.1 q hq) hq (hq.trans hγk) hA hB
    have hZ : ∀ x ∈ Set.Icc p r, intervalBitTable k L.ladder s x (k i) = false :=
      fun x hx => zero x (hp.trans_le hx.1) (hx.2.trans hr.le)
    have hzw := (ha s).1 (hr.trans hγk)
    rw [hZ r ⟨(hpq.trans hqr).le, le_rfl⟩] at hzw
    exact hex ⟨_, _, _, _, hab, hbz, hB, (ha s).2 (hpq.trans hqr) (hr.trans hγk) hZ, haz, hA, hzw⟩
  have hinj : Function.Injective enc := by
    intro s t he
    funext ξ
    cases hs : s ξ <;> cases ht : t ξ
    · rfl
    · exact (clash s t he ξ hs ht).elim
    · exact (clash t s he.symm ξ ht hs).elim
    · rfl
  have hb := Cardinal.mk_le_of_injective hinj
  simp only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_uzero, Cardinal.lift_ofNat,
    Cardinal.mk_bool, Cardinal.mk_ord_toType, Cardinal.mk_prod, Cardinal.mul_eq_self hc.1] at hb
  exact hlarge.not_ge hb

#print axioms weak_interval
end IU.Root.Ch17.JointGroups.Boundary
