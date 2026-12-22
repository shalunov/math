module

public import RootPackageStatement
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root

/-- Ordinary induced universality at b, with no restriction on the
vertex degrees of either guest or host. -/
noncomputable def ordinaryHostNumber (b : Cardinal.{u}) : Cardinal.{u} :=
  Order.cof (GraphCode b)

theorem one_le_ordinaryHostNumber (b : Cardinal.{u}) : 1 ≤ ordinaryHostNumber b := by
  let _ : Nonempty (GraphCode b) := ⟨⟨∅,⊥⟩⟩
  exact Cardinal.one_le_iff_ne_zero.mpr Order.cof_ne_zero

variable {J : Type u} {κ : Cardinal.{u}}

theorem mk_ordinaryPool (b : Cardinal.{u}) (hb : ℵ₀ ≤ b)
    (G : J → GraphCode b) (hJ : Cardinal.mk J ≤ b) :
    Cardinal.mk (Σ j, (G j).verts) ≤ b := by
  rw [Cardinal.mk_sigma]
  calc
    _ ≤ Cardinal.sum (fun _ : J => b) := Cardinal.sum_le_sum _ _ fun i => (G i).cardVertsLe
    _ = Cardinal.mk J * b := Cardinal.sum_const' _ _
    _ ≤ b * b := mul_le_mul' hJ le_rfl
    _ = b := Cardinal.mul_eq_self hb

/-- Pool the coordinate guests without imposing a strict valency cap at
the scale b. This reuses the disjoint graph and normalized-carrier maps. -/
noncomputable def ordinaryPool (b : Cardinal.{u}) (hb : ℵ₀ ≤ b)
    (G : J → GraphCode b) (hJ : Cardinal.mk J ≤ b) : GraphCode b :=
  GraphCode.ofGraph (sigmaGraph (fun j => (G j).graph)) (mk_ordinaryPool b hb G hJ)

theorem into_ordinaryPool (b : Cardinal.{u}) (hb : ℵ₀ ≤ b)
    (G : J → GraphCode b) (hJ : Cardinal.mk J ≤ b) (j : J) :
    G j ≤ ordinaryPool b hb G hJ :=
  ⟨(GraphCode.normalIso _ (mk_ordinaryPool b hb G hJ)).toEmbedding.comp
    (sigmaGraphIn (fun j => (G j).graph) j)⟩

/-- The members indexed at ordinals below b form a subcatalogue of cardinal
at most b, even when b or the total budget κ is singular. -/
theorem mk_catalogueCut_le (f : J ↪ κ.ord.ToType) (b : Cardinal.{u}) :
    Cardinal.mk {x : J // (Ordinal.ToType.toOrd (f x)).val < b.ord} ≤ b := by
  let g : {x : J // (Ordinal.ToType.toOrd (f x)).val < b.ord} → b.ord.ToType :=
    fun x => Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd (f x.val)).val,x.property⟩
  have hg : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    apply f.injective
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    exact congrArg (fun o : Set.Iio b.ord => o.val) ((Ordinal.ToType.mk (o := b.ord)).injective he)
  exact (Cardinal.mk_le_of_injective hg).trans_eq (Cardinal.mk_ord_toType b)

private theorem not_top_at_bad (b : Cardinal.{u}) (hb : 1 < ordinaryHostNumber b)
    (U : GraphCode b) : ∃ G : GraphCode b, ¬ G ≤ U := by
  by_contra! h
  have he : ordinaryHostNumber b = 1 := Order.cof_eq_one_iff.mpr ⟨U,h⟩
  exact (ne_of_gt hb) he

/-- The diagonal argument needs only that the bad scales are unbounded
strictly below the budget's cutoffs. No SCH, GCH, or forcing. -/
theorem diagonal_product {I : Type u} (b : I → Cardinal.{u}) (hb : ∀ i, ℵ₀ ≤ b i)
    (hbad : ∀ d < κ, ∃ i, d < b i ∧ 1 < ordinaryHostNumber (b i)) :
    κ < Order.cof (Tuple b) := by
  classical
  by_contra! h
  obtain ⟨T,hT,hC⟩ := (orderCof_le_iff_cofinalAt κ).mp h
  obtain ⟨f⟩ : Nonempty (T ↪ κ.ord.ToType) :=
    (Cardinal.le_def T κ.ord.ToType).mp (hT.trans_eq (Cardinal.mk_ord_toType κ).symm)
  let cut := fun i => {x : T // (Ordinal.ToType.toOrd (f x)).val < (b i).ord}
  let U : Tuple b := fun i =>
    ordinaryPool (b i) (hb i) (fun x : cut i => x.val.val i) (mk_catalogueCut_le f (b i))
  let Y : Tuple b := fun i =>
    if h : 1 < ordinaryHostNumber (b i) then Classical.choose (not_top_at_bad (b i) h (U i))
    else ⟨∅,⊥⟩
  obtain ⟨t,ht,hY⟩ := hC Y
  let x : T := ⟨t,ht⟩
  let a : Ordinal.{u} := (Ordinal.ToType.toOrd (f x)).val
  have ha : a.card < κ := Cardinal.lt_ord.mp (Ordinal.ToType.toOrd (f x)).property
  obtain ⟨i,hai,hi⟩ := hbad a.card ha
  have hcut : x ∈ {t : T | (Ordinal.ToType.toOrd (f t)).val < (b i).ord} :=
    Cardinal.lt_ord.mpr hai
  have hinto : t i ≤ U i :=
    into_ordinaryPool (b i) (hb i) (fun z : cut i => z.val.val i)
      (mk_catalogueCut_le f (b i)) ⟨x,hcut⟩
  have hmissed := (not_top_at_bad (b i) hi (U i)).choose_spec
  have hh : Y i ≤ U i := (hY i).trans hinto
  change (if p : 1 < ordinaryHostNumber (b i) then
    Classical.choose (not_top_at_bad (b i) p (U i)) else ⟨∅,⊥⟩) ≤ U i at hh
  rw [dite_eq_left hi] at hh
  exact hmissed hh

/-- A universal family for the capped guests may use completely arbitrary
hosts of size at most κ. The maps still preserve all actual degrees. -/
def ArbitraryValencyCover (κ c : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : CappedGraph κ) (H : GraphCode κ) => UnrootedValMode false G.val H) c

/-- The paired theorem is used only as an interface. In particular the
diagonal imports no subdivision facts or proof details. -/
theorem valencyCover_bounds_product (full : FullRootCalculation.{u})
    (κ : Cardinal.{u}) (hSing : κ.IsSingular) (S : Set Cardinal.{u})
    (hInf : ∀ i ∈ S, ℵ₀ ≤ i) (hBelow : ∀ i ∈ S, i < κ)
    (hIndex : ∀ i ∈ S, Cardinal.mk S ≤ Cardinal.lift.{u+1} i)
    (hCof : ∀ d < κ, ∃ i ∈ S, d ≤ i) :
    ∃ (J : Type u) (e : J ≃ S), ∀ c : Cardinal.{u},
      ArbitraryValencyCover κ c → rootLoss κ (Order.cof (Tuple (fun i : J => (e i).1))) ≤ c := by
  obtain ⟨J,e,P,hgeo,hU,_,_,_⟩ := full κ hSing S hInf hBelow hIndex hCof
  let b : J → Cardinal.{u} := fun i => (e i).1
  refine ⟨J,e,?_⟩
  intro c hc
  let code : Tuple b → CappedGraph κ := fun x => ⟨(P 1 x).base,(hgeo.1 x).2.2.2⟩
  have he := cofinalAt_of_coding code id (fun _ _ h => h) c hc
  exact (hU.2 c).mpr he

/-- Every singular cardinal has a small cofinal bad scale set whenever bad
scales are cofinal. The size bound is imposed above both ℵ₀ and cf κ. -/
theorem small_cofinal_bad_set (κ : Cardinal.{u}) (hSing : κ.IsSingular)
    (hbad : ∀ d < κ, ∃ b < κ, d < b ∧ 1 < ordinaryHostNumber b) :
    ∃ S : Set Cardinal.{u},
      (∀ i ∈ S, ℵ₀ ≤ i) ∧
      (∀ i ∈ S, i < κ) ∧
      (∀ i ∈ S, Cardinal.mk S ≤ Cardinal.lift.{u+1} i) ∧
      (∀ d < κ, ∃ i ∈ S, d < i) ∧
      (∀ i ∈ S, 1 < ordinaryHostNumber i) := by
  classical
  let μ : Cardinal.{u} := κ.ord.cof
  have hμ : μ < κ := hSing.cof_ord_lt
  have hω : ℵ₀ < κ := hSing.aleph0_le.lt_of_ne (by
    intro h
    exact Cardinal.not_isSingular_aleph0 (h.symm ▸ hSing))
  obtain ⟨T,hT,hcard⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType] at hcard
  let r (t : T) := (Ordinal.ToType.toOrd t.val).val
  have hr (t : T) : (r t).card < κ := Cardinal.lt_ord.mp (Ordinal.ToType.toOrd t.val).property
  let d (t : T) := max ℵ₀ (max μ (r t).card)
  have hd (t : T) : d t < κ := max_lt_iff.mpr ⟨hω,max_lt_iff.mpr ⟨hμ,hr t⟩⟩
  choose b hb hdb hBad using fun t : T => hbad (d t) (hd t)
  let S := Set.range b
  have hS : Cardinal.mk S ≤ Cardinal.lift.{u+1} μ := by
    have he := Cardinal.mk_range_le_lift (f := b)
    have liftId (a : Cardinal.{u+1}) : Cardinal.lift.{u} a = a := Cardinal.lift_id'.{u,u+1} a
    change Cardinal.lift.{u} (Cardinal.mk S) ≤ Cardinal.lift.{u+1} (Cardinal.mk T) at he
    rw [liftId,hcard] at he
    exact he
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t,rfl⟩
    exact le_max_left _ _ |>.trans (hdb t).le
  · rintro _ ⟨t,rfl⟩
    exact hb t
  · rintro _ ⟨t,rfl⟩
    exact hS.trans (Cardinal.lift_le.mpr
      ((le_max_left μ (r t).card).trans ((le_max_right ℵ₀ _).trans (hdb t).le)))
  · intro a ha
    let y : κ.ord.ToType := Ordinal.ToType.mk ⟨a.ord,Cardinal.ord_lt_ord.mpr ha⟩
    obtain ⟨z,hz,hy⟩ := hT y
    have hyr : a.ord ≤ r ⟨z,hz⟩ := by
      have he : (Ordinal.ToType.toOrd y).val = a.ord :=
        congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
      rw [← he]
      exact (Ordinal.ToType.mk.symm.monotone hy)
    have hc : a ≤ (r ⟨z,hz⟩).card := Cardinal.ord_le.mp hyr
    exact ⟨b ⟨z,hz⟩,⟨⟨z,hz⟩,rfl⟩,
      (hc.trans ((le_max_right μ _).trans (le_max_right ℵ₀ _))).trans_lt (hdb _)⟩
  · rintro _ ⟨t,rfl⟩
    exact hBad t

#print axioms diagonal_product
#print axioms valencyCover_bounds_product
#print axioms small_cofinal_bad_set

end IU.Root
