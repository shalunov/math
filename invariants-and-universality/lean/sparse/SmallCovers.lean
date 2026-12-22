module

public import InvariantsAndUniversality.Universality.RootValency.HostCoverage
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root

/-- Bounded subsets for the description pools in Chapter 17. -/
def SmallSubset (X : Type u) (r : Cardinal.{u}) :=
  {s : Set X // Cardinal.mk s ≤ r}

/-- A family of subsets of size at most r, cofinal among such subsets, with budget q. -/
def HasSmallCover (X : Type u) (r q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (s t : SmallSubset X r) => s.val ⊆ t.val) q

def smallImage {X Y : Type u} {r : Cardinal.{u}}
    (f : X → Y) (s : SmallSubset X r) : SmallSubset Y r :=
  ⟨f '' s.val, Cardinal.mk_image_le.trans s.property⟩

def smallPreimage {X Y : Type u} {r : Cardinal.{u}}
    (f : X ↪ Y) (s : SmallSubset Y r) : SmallSubset X r :=
  ⟨f ⁻¹' s.val, (Cardinal.mk_preimage_of_injective _ _ f.injective).trans s.property⟩

theorem hasSmallCover_iff_family {X : Type u} {r q : Cardinal.{u}} :
    HasSmallCover X r q ↔
      ∃ (J : Type u) (A : J → SmallSubset X r), Cardinal.mk J ≤ q ∧
        ∀ s : SmallSubset X r, ∃ j, s.val ⊆ (A j).val := by
  constructor
  · rintro ⟨T, hT, hcov⟩
    exact ⟨T, Subtype.val, hT, fun s => let ⟨t, ht, hst⟩ := hcov s; ⟨⟨t,ht⟩,hst⟩⟩
  · rintro ⟨J,A,hJ,hcov⟩
    exact ⟨Set.range A,Cardinal.mk_range_le.trans hJ,fun s =>
      let ⟨j,hj⟩ := hcov s; ⟨A j,⟨j,rfl⟩,hj⟩⟩

theorem hasSmallCover_mono {X : Type u} {r p q : Cardinal.{u}} (h : p ≤ q) :
    HasSmallCover X r p → HasSmallCover X r q := by
  rintro ⟨T,hT,hcov⟩
  exact ⟨T,hT.trans h,hcov⟩

theorem hasSmallCover_equiv {X Y : Type u} {r q : Cardinal.{u}} (e : X ≃ Y)
    (h : HasSmallCover X r q) : HasSmallCover Y r q := by
  refine cofinalAt_of_coding (S := fun (s t : SmallSubset X r) => s.val ⊆ t.val)
    (smallPreimage e.toEmbedding) (smallImage e) ?_ q h
  · intro s t hst y hy
    exact ⟨e.symm y,hst (by change e (e.symm y) ∈ s.val; simpa only [e.apply_symm_apply]),e.apply_symm_apply y⟩

theorem hasSmallCover_full {X : Type u} {r q : Cardinal.{u}}
    (hX : Cardinal.mk X ≤ r) (hq : 1 ≤ q) : HasSmallCover X r q := by
  let t : SmallSubset X r := ⟨Set.univ, Cardinal.mk_univ.trans_le hX⟩
  exact ⟨{t},(Cardinal.mk_singleton t).trans_le hq, fun s => ⟨t,Set.mem_singleton _,Set.subset_univ _⟩⟩

/-- Bounded sets lie inside one local carrier; take the union of the local catalogs. -/
theorem hasSmallCover_of_bounded {X I : Type u} {r q : Cardinal.{u}} {Y : I → Type u}
    (f : ∀ i, Y i ↪ X) (hr : ℵ₀ ≤ q) (hI : Cardinal.mk I ≤ q)
    (hLocal : ∀ i, HasSmallCover (Y i) r q)
    (hBound : ∀ s : SmallSubset X r, ∃ i, s.val ⊆ Set.range (f i)) :
    HasSmallCover X r q := by
  classical
  choose J A hJ hA using fun i => hasSmallCover_iff_family.mp (hLocal i)
  apply hasSmallCover_iff_family.mpr
  refine ⟨Σ i, J i,fun j => smallImage (f j.1) (A j.1 j.2),?_,?_⟩
  · rw [Cardinal.mk_sigma]
    exact ((Cardinal.sum_le_mk_mul_iSup _).trans
      (mul_le_mul' hI (ciSup_le' hJ))).trans_eq (Cardinal.mul_eq_self hr)
  · intro s
    obtain ⟨i,hi⟩ := hBound s
    obtain ⟨j,hj⟩ := hA i (smallPreimage (f i) s)
    refine ⟨⟨i,j⟩,?_⟩
    intro x hx
    obtain ⟨y,rfl⟩ := hi hx
    exact ⟨y,hj hx,rfl⟩

/-- When a small family of carriers covers X, merge one local choice per carrier.
This is the limit step; the output set size and catalog size are separate. -/
theorem hasSmallCover_of_union {X I : Type u} {r q : Cardinal.{u}} {Y : I → Type u}
    (f : ∀ i, Y i ↪ X) (hr : ℵ₀ ≤ r) (hI : Cardinal.mk I ≤ r)
    (hLocal : ∀ i, HasSmallCover (Y i) r q)
    (hCover : ∀ x : X, ∃ i, x ∈ Set.range (f i)) :
    HasSmallCover X r (q ^ Cardinal.mk I) := by
  classical
  choose J A hJ hA using fun i => hasSmallCover_iff_family.mp (hLocal i)
  apply hasSmallCover_iff_family.mpr
  refine ⟨∀ i, J i,fun j => ⟨⋃ i, (smallImage (f i) (A i (j i))).val,?_⟩,?_,?_⟩
  · exact ((Cardinal.mk_iUnion_le _).trans (mul_le_mul' hI
      (ciSup_le' fun i => (smallImage (f i) (A i (j i))).property))).trans_eq (Cardinal.mul_eq_self hr)
  · rw [Cardinal.mk_pi,← Cardinal.prod_const']
    exact Cardinal.prod_le_prod _ _ hJ
  · intro s
    choose j hj using fun i => hA i (smallPreimage (f i) s)
    refine ⟨j,?_⟩
    intro x hx
    obtain ⟨i,y,rfl⟩ := hCover x
    exact Set.mem_iUnion.mpr ⟨i,⟨y,hj i hx,rfl⟩⟩

private def segment {a : Cardinal.{u}} (i : a.ord.ToType) : Set.Iio i ↪ a.ord.ToType :=
  ⟨Subtype.val,Subtype.val_injective⟩

private theorem mk_segment_lt {a : Cardinal.{u}} (i : a.ord.ToType) : Cardinal.mk (Set.Iio i) < a := by
  simpa only [Cardinal.mk_ord_toType] using Cardinal.mk_Iio_lt i
    (by rw [Cardinal.mk_ord_toType]; exact (Ordinal.type_toType a.ord).symm)

private theorem small_set_bounded {a r : Cardinal.{u}} (hr : r < a.ord.cof)
    (s : SmallSubset a.ord.ToType r) :
    ∃ i, s.val ⊆ Set.range (segment i) := by
  classical
  have hn : ¬ IsCofinal s.val := by
    intro h
    exact (not_le_of_gt hr) ((Ordinal.cof_toType a.ord ▸ Order.cof_le h).trans s.property)
  rw [IsCofinal] at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  exact ⟨i,fun x hx => ⟨⟨x,hi x hx⟩,rfl⟩⟩

private theorem segment_union {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    {S : Set a.ord.ToType} (hS : IsCofinal S) (x : a.ord.ToType) :
    ∃ i : S, x ∈ Set.range (segment i.val) := by
  let o := (Ordinal.ToType.toOrd x).val
  have ho : Order.succ o < a.ord :=
    (Cardinal.isSuccLimit_ord ha).succ_lt (Ordinal.ToType.toOrd x).property
  let y : a.ord.ToType := Ordinal.ToType.mk ⟨Order.succ o,ho⟩
  have hxy : x < y := by
    apply (Ordinal.ToType.mk (o := a.ord)).symm.lt_iff_lt.mp
    change (Ordinal.ToType.toOrd x).val < (Ordinal.ToType.toOrd y).val
    rw [show Ordinal.ToType.toOrd y = ⟨Order.succ o,ho⟩ from Ordinal.ToType.mk.symm_apply_apply _]
    exact Order.lt_succ o
  obtain ⟨z,hz,hyz⟩ := hS y
  exact ⟨⟨z,hz⟩,⟨⟨x,hxy.trans_le hyz⟩,rfl⟩⟩

/-- The exact general small-cover calculation. The assumption applies only
to infinite limit cardinals in the induction interval, not to successors. -/
theorem small_covers_power (θ r a : Cardinal.{u}) (hθ : ℵ₀ ≤ θ)
    (hθr : θ ≤ r) (hra : r ≤ a)
    (hLimit : ∀ c, r < c → c ≤ a → Order.IsSuccLimit c → c.ord.cof ≤ θ)
    (X : Type u) (hX : Cardinal.mk X = a) : HasSmallCover X r (a ^ θ) := by
  classical
  have hr := hθ.trans hθr
  have go : ∀ c ≤ a, ∀ Y : Type u, Cardinal.mk Y = c → HasSmallCover Y r (a ^ θ) := by
    intro c
    induction c using WellFoundedLT.induction with
    | ind c ih =>
      intro hca Y hY
      have ha := hr.trans hra
      have hapos := (Cardinal.aleph0_pos.trans_le ha).ne'
      have haPow : a ≤ a ^ θ := Cardinal.self_le_power _ ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hθ)
      by_cases hc : c ≤ r
      · exact hasSmallCover_full (hY.trans_le hc) ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans (ha.trans haPow))
      have hrc : r < c := lt_of_not_ge hc
      have hcω := hr.trans hrc.le
      let e : c.ord.ToType ≃ Y :=
        Classical.choice (Cardinal.eq.mp ((Cardinal.mk_ord_toType c).trans hY.symm))
      apply hasSmallCover_equiv e
      by_cases hB : r < c.ord.cof
      · refine hasSmallCover_of_bounded (segment (a := c)) (ha.trans haPow)
          ((Cardinal.mk_ord_toType c).trans_le (hca.trans haPow)) (fun i => ?_)
          (small_set_bounded hB)
        have hi := mk_segment_lt i
        exact ih _ hi (hi.le.trans hca) _ rfl
      · have hLim : Order.IsSuccLimit c := by
          rcases Order.isMin_or_mem_range_succ_or_isSuccLimit c with h0 | ⟨d, hd⟩ | hl
          · exact (not_le_of_gt hrc (h0.eq_bot.symm ▸ (zero_le : 0 ≤ r))).elim
          · have hdω : ℵ₀ ≤ d := hr.trans (Order.le_of_lt_succ (by rw [hd]; exact hrc))
            exact (hB (by rw [← hd,(Cardinal.isRegular_succ hdω).cof_ord,hd]; exact hrc)).elim
          · exact hl
        obtain ⟨S,hS,hScard⟩ := Order.exists_cof_eq c.ord.ToType
        rw [Ordinal.cof_toType] at hScard
        have hsθ := hScard.trans_le (hLimit c hrc hca hLim)
        have hc' := hasSmallCover_of_union
          (fun i : S => segment i.val) hr (hsθ.trans hθr)
          (fun i => let hi := mk_segment_lt i.val; ih _ hi (hi.le.trans hca) _ rfl)
          (segment_union hcω hS)
        apply hasSmallCover_mono _ hc'
        calc
          (a ^ θ) ^ Cardinal.mk S ≤ (a ^ θ) ^ θ :=
            Cardinal.power_le_power_left (Cardinal.power_ne_zero θ hapos) hsθ
          _ = a ^ θ := by rw [← Cardinal.power_mul,Cardinal.mul_eq_self hθ]
  exact go a le_rfl X hX

/-- Literal non-fixed aleph interval of the first clause of uni:val:cover. -/
theorem small_covers_of_aleph_index (α : Ordinal.{u}) (θ r a : Cardinal.{u})
    (hθ : ℵ₀ ≤ θ) (hα : α.card ≤ θ) (hθr : θ ≤ r) (hra : r ≤ a) (ha : a < ℵ_ α)
    (X : Type u) (hX : Cardinal.mk X = a) : HasSmallCover X r (a ^ θ) := by
  apply small_covers_power θ r a hθ hθr hra _ X hX
  intro c hrc hca hLim
  have hωc := (hθ.trans hθr).trans hrc.le
  obtain ⟨β,hβ⟩ := Cardinal.mem_range_aleph_iff.mpr hωc
  have hβα := Cardinal.aleph_lt_aleph.mp (hβ.trans_lt (hca.trans_lt ha))
  have hβLim : Order.IsSuccLimit β := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit β with hb | ⟨d,hd⟩ | hb
    · rw [hb,Cardinal.aleph_zero] at hβ
      exact ((ne_of_gt ((hθ.trans hθr).trans_lt hrc)) hβ.symm).elim
    · rw [← hd,Order.succ_eq_add_one,← Cardinal.succ_aleph] at hβ
      exact (hLim.isSuccPrelimit _ (Order.succ_eq_iff_covBy.mp hβ)).elim
    · exact hb
  calc
    c.ord.cof = β.cof := by rw [← hβ,Cardinal.ord_aleph,Ordinal.cof_omega hβLim]
    _ ≤ β.card := Ordinal.cof_le_card _
    _ ≤ α.card := Ordinal.card_le_card hβα.le
    _ ≤ θ := hα

/-- The finite-successor branch of uni:val:cover, at all infinite θ. -/
theorem small_covers_finite_successor (θ : Cardinal.{u}) (hθ : ℵ₀ ≤ θ)
    (n : ℕ) (r : Cardinal.{u}) (hr : θ ≤ r)
    (X : Type u) (hX : Cardinal.mk X = Order.succ^[n] θ) :
    HasSmallCover X r (Order.succ^[n] θ) := by
  classical
  induction n generalizing X with
  | zero =>
    exact hasSmallCover_full (hX.trans_le hr) ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hθ)
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hX ⊢
    let d := Order.succ^[n] θ
    let c := Order.succ d
    have hdω : ℵ₀ ≤ d := hθ.trans (Function.id_le_iterate_of_id_le (fun x : Cardinal.{u} => Order.le_succ x) n θ)
    have hcω := hdω.trans (Order.le_succ d)
    by_cases hc : c ≤ r
    · exact hasSmallCover_full (hX.trans_le hc) ((by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hcω)
    have hrc : r < c := lt_of_not_ge hc
    let e : c.ord.ToType ≃ X :=
      Classical.choice (Cardinal.eq.mp ((Cardinal.mk_ord_toType c).trans hX.symm))
    apply hasSmallCover_equiv e
    refine hasSmallCover_of_bounded (segment (a := c)) hcω (Cardinal.mk_ord_toType c).le
      (fun i => ?_) (small_set_bounded (by rw [(Cardinal.isRegular_succ hdω).cof_ord]; exact hrc))
    have hi : Cardinal.mk (Set.Iio i) ≤ d := Order.le_of_lt_succ (mk_segment_lt i)
    let f : Set.Iio i ↪ d.ord.ToType := Classical.choice ((Cardinal.le_def _ _).mp
      (hi.trans_eq (Cardinal.mk_ord_toType d).symm))
    have h := ih d.ord.ToType (Cardinal.mk_ord_toType d)
    apply hasSmallCover_mono (Order.le_succ d)
    exact cofinalAt_of_coding (smallImage f) (smallPreimage f)
      (fun s t hst x hx => hst ⟨x,hx,rfl⟩) _ h

/-- The cardinal-power step used to identify the actual description
pool on finite-successor tails. Functions into the regular successor
have bounded range, and are counted on one initial segment. -/
theorem successor_power_le_of_predecessor {θ a : Cardinal.{u}}
    (hθ : ℵ₀ ≤ θ) (ha : θ ≤ a) (hp : a ^ θ ≤ Order.succ a) :
    (Order.succ a) ^ θ ≤ Order.succ a := by
  classical
  let c := Order.succ a
  let D := θ.ord.ToType
  let B := c.ord.ToType
  have hreg : θ < c.ord.cof := by
    rw [(Cardinal.isRegular_succ (hθ.trans ha)).cof_ord]
    exact ha.trans_lt (Order.lt_succ a)
  let map : (Σ i : B, D → Set.Iio i) → (D → B) := fun q x => (q.2 x).val
  have hsur : Function.Surjective map := by
    intro f
    let R : SmallSubset B θ := ⟨Set.range f,
      Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType θ)⟩
    obtain ⟨i,hi⟩ := small_set_bounded hreg R
    have hf (x : D) : f x < i := by
      obtain ⟨z,hz⟩ := hi ⟨x,rfl⟩
      exact hz ▸ z.property
    exact ⟨⟨i,fun x => ⟨f x,hf x⟩⟩,rfl⟩
  have hSize (i : B) : Cardinal.mk (D → Set.Iio i) ≤ c := by
    rw [← Cardinal.power_def,Cardinal.mk_ord_toType]
    exact (Cardinal.power_le_power_right (Order.le_of_lt_succ (mk_segment_lt i))).trans hp
  have hcω : ℵ₀ ≤ c := (hθ.trans ha).trans (Order.le_succ a)
  calc
    c ^ θ = Cardinal.mk (D → B) := by rw [← Cardinal.power_def]; simp [B,D]
    _ ≤ Cardinal.mk (Σ i : B, D → Set.Iio i) := Cardinal.mk_le_of_surjective hsur
    _ ≤ c := by
      rw [Cardinal.mk_sigma]
      exact ((Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul'
        (Cardinal.mk_ord_toType c).le (ciSup_le' hSize))).trans_eq (Cardinal.mul_eq_self hcω)

/-- Exact arithmetic on the entire finite successor ladder. In particular
once the coordinate reaches 2^θ, the pool b^θ is exactly b. -/
theorem finite_successor_power_eq_max (θ : Cardinal.{u}) (hθ : ℵ₀ ≤ θ) (n : ℕ) :
    (Order.succ^[n] θ) ^ θ = max (Order.succ^[n] θ) ((2 : Cardinal.{u}) ^ θ) := by
  have h1 : (1 : Cardinal.{u}) ≤ θ := (by simp : (1 : Cardinal.{u}) ≤ ℵ₀).trans hθ
  have h2 : (2 : Cardinal.{u}) ≤ θ := (by simp : (2 : Cardinal.{u}) ≤ ℵ₀).trans hθ
  induction n with
  | zero =>
    change θ ^ θ = max θ ((2 : Cardinal.{u}) ^ θ)
    rw [Cardinal.power_self_eq hθ, max_eq_right (Cardinal.cantor θ).le]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let a := Order.succ^[n] θ
    let c := Order.succ a
    let K := (2 : Cardinal.{u}) ^ θ
    have ha : θ ≤ a :=
      Function.id_le_iterate_of_id_le (fun x : Cardinal.{u} => Order.le_succ x) n θ
    have hc : θ ≤ c := ha.trans (Order.le_succ a)
    apply le_antisymm _ (max_le (Cardinal.self_le_power _ h1)
      (Cardinal.power_le_power_right (h2.trans hc)))
    by_cases h : c ≤ K
    · calc
        c ^ θ ≤ K ^ θ := Cardinal.power_le_power_right h
        _ = K := by dsimp only [K]; rw [← Cardinal.power_mul,Cardinal.mul_eq_self hθ]
        _ ≤ max c K := le_max_right _ _
    · exact (successor_power_le_of_predecessor hθ ha
        (ih.trans_le (max_le (Order.le_succ a) (le_of_not_ge h)))).trans (le_max_left _ _)

#print axioms finite_successor_power_eq_max

#print axioms small_covers_of_aleph_index
#print axioms small_covers_finite_successor
end IU.Root

