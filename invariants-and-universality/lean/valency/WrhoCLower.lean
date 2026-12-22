module
public import WrhoUpper
public import RootNumber

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

noncomputable def wrhoLocalOrdinaryNumber (b : Cardinal.{u}) : Cardinal.{u} :=
  Order.cof (GraphCode b)

theorem one_le_wrhoLocalOrdinaryNumber (b : Cardinal.{u}) : 1 ≤ wrhoLocalOrdinaryNumber b := by
  let _ : Nonempty (GraphCode b) := ⟨⟨∅,⊥⟩⟩
  exact Cardinal.one_le_iff_ne_zero.mpr Order.cof_ne_zero

variable {J : Type u} {κ : Cardinal.{u}}

theorem mk_wrhoOrdinaryPool (b : Cardinal.{u}) (hb : ℵ₀ ≤ b)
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
noncomputable def wrhoOrdinaryPool (b : Cardinal.{u}) (hb : ℵ₀ ≤ b)
    (G : J → GraphCode b) (hJ : Cardinal.mk J ≤ b) : GraphCode b :=
  GraphCode.ofGraph (wrhoPoolSigma (fun j => (G j).graph)) (mk_wrhoOrdinaryPool b hb G hJ)

theorem into_wrhoOrdinaryPool (b : Cardinal.{u}) (hb : ℵ₀ ≤ b)
    (G : J → GraphCode b) (hJ : Cardinal.mk J ≤ b) (j : J) :
    G j ≤ wrhoOrdinaryPool b hb G hJ :=
  ⟨(GraphCode.normalIso _ (mk_wrhoOrdinaryPool b hb G hJ)).toEmbedding.comp
    (wrhoPoolIn (fun j => (G j).graph) j)⟩

/-- The members indexed at ordinals below b form a subcatalogue of cardinal
at most b, even when b or the total budget κ is singular. -/
theorem mk_wrhoCatalogueCut_le (f : J ↪ κ.ord.ToType) (b : Cardinal.{u}) :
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

private theorem wrho_not_top_at_bad (b : Cardinal.{u}) (hb : 1 < wrhoLocalOrdinaryNumber b)
    (U : GraphCode b) : ∃ G : GraphCode b, ¬ G ≤ U := by
  by_contra! h
  have he : wrhoLocalOrdinaryNumber b = 1 := Order.cof_eq_one_iff.mpr ⟨U,h⟩
  exact (ne_of_gt hb) he

/-- The diagonal argument needs only that the bad scales are unbounded
strictly below the budget's cutoffs. No SCH, GCH, or forcing. -/
theorem wrho_diagonal_product {I : Type u} (b : I → Cardinal.{u}) (hb : ∀ i, ℵ₀ ≤ b i)
    (hbad : ∀ d < κ, ∃ i, d < b i ∧ 1 < wrhoLocalOrdinaryNumber (b i)) :
    κ < Order.cof (Tuple b) := by
  classical
  by_contra! h
  obtain ⟨T,hT,hC⟩ := (orderCof_le_iff_cofinalAt κ).mp h
  obtain ⟨f⟩ : Nonempty (T ↪ κ.ord.ToType) :=
    (Cardinal.le_def T κ.ord.ToType).mp (hT.trans_eq (Cardinal.mk_ord_toType κ).symm)
  let cut := fun i => {x : T // (Ordinal.ToType.toOrd (f x)).val < (b i).ord}
  let U : Tuple b := fun i =>
    wrhoOrdinaryPool (b i) (hb i) (fun x : cut i => x.val.val i) (mk_wrhoCatalogueCut_le f (b i))
  let Y : Tuple b := fun i =>
    if h : 1 < wrhoLocalOrdinaryNumber (b i) then Classical.choose (wrho_not_top_at_bad (b i) h (U i))
    else ⟨∅,⊥⟩
  obtain ⟨t,ht,hY⟩ := hC Y
  let x : T := ⟨t,ht⟩
  let a : Ordinal.{u} := (Ordinal.ToType.toOrd (f x)).val
  have ha : a.card < κ := Cardinal.lt_ord.mp (Ordinal.ToType.toOrd (f x)).property
  obtain ⟨i,hai,hi⟩ := hbad a.card ha
  have hcut : x ∈ {t : T | (Ordinal.ToType.toOrd (f t)).val < (b i).ord} :=
    Cardinal.lt_ord.mpr hai
  have hinto : t i ≤ U i :=
    into_wrhoOrdinaryPool (b i) (hb i) (fun z : cut i => z.val.val i)
      (mk_wrhoCatalogueCut_le f (b i)) ⟨x,hcut⟩
  have hmissed := (wrho_not_top_at_bad (b i) hi (U i)).choose_spec
  have hh : Y i ≤ U i := (hY i).trans hinto
  change (if p : 1 < wrhoLocalOrdinaryNumber (b i) then
    Classical.choose (wrho_not_top_at_bad (b i) p (U i)) else ⟨∅,⊥⟩) ≤ U i at hh
  rw [dite_eq_left hi] at hh
  exact hmissed hh

theorem wrhoTailMinimum_le_at {κ k : Cardinal.{u}} (hk : k < κ) :
    ordinaryWrhoTailMinimum κ ≤ Order.cof (OrdinaryWrhoTuple κ k) := by
  let _ : Nonempty (Set.Iio κ) := ⟨⟨k,hk⟩⟩
  exact (ciInf_le' (fun j : Set.Iio κ => Order.cof (OrdinaryWrhoTuple κ j.val)) ⟨k,hk⟩)

theorem wrhoTailMinimum_attained_beyond (κ : Cardinal.{u}) (hκ : 0 < κ)
    (k : Cardinal.{u}) (hk : k < κ) :
    ∃ j : Set.Iio κ, k ≤ j.val ∧ Order.cof (OrdinaryWrhoTuple κ j.val) = ordinaryWrhoTailMinimum κ := by
  obtain ⟨j,hj⟩ := ordinaryWrhoTailMinimum_attained κ hκ
  let t : Set.Iio κ := ⟨max j.val k,max_lt j.property hk⟩
  have hCov := (orderCof_le_iff_cofinalAt (X := OrdinaryWrhoTuple κ j.val)
    (ordinaryWrhoTailMinimum κ)).mp hj.le
  exact ⟨t,le_max_right _ _,le_antisymm
    ((orderCof_le_iff_cofinalAt _).mpr (ordinaryWrhoTail_cover_restrict (le_max_left j.val k) hCov))
    (wrhoTailMinimum_le_at t.property)⟩

theorem wrhoTailMinimum_dichotomy (κ : Cardinal.{u}) (hκ : κ.IsSingular) :
    ordinaryWrhoTailMinimum κ = 1 ∨ κ < ordinaryWrhoTailMinimum κ := by
  classical
  obtain ⟨k,hωk,hk⟩ := wrhoTailMinimum_attained_beyond κ hκ.pos ℵ₀
    (hκ.aleph0_le.lt_of_ne (fun h => Cardinal.not_isSingular_aleph0 (h.symm ▸ hκ)))
  by_cases h : ∃ t < κ, ∀ j : SuccessorEntry κ t, wrhoLocalOrdinaryNumber (entryScale j) = 1
  · obtain ⟨t,ht,hTop⟩ := h
    have K (j : SuccessorEntry κ t) : ∃ U : GraphCode (entryScale j), IsTop U :=
      Order.cof_eq_one_iff.mp (hTop j)
    have hOne : Order.cof (OrdinaryWrhoTuple κ t) = 1 :=
      Order.cof_eq_one_iff.mpr ⟨fun j => (K j).choose,fun X j => (K j).choose_spec (X j)⟩
    let _ : Nonempty (OrdinaryWrhoTuple κ k.val) := ⟨fun _ => ⟨∅,⊥⟩⟩
    have hMinOne : 1 ≤ Order.cof (OrdinaryWrhoTuple κ k.val) :=
      Cardinal.one_le_iff_ne_zero.mpr Order.cof_ne_zero
    exact Or.inl (le_antisymm ((wrhoTailMinimum_le_at ht).trans_eq hOne) (hk ▸ hMinOne))
  · right
    rw [← hk]
    refine wrho_diagonal_product (κ := κ) (entryScale (κ := κ) (k := k.val))
      (fun i => hωk.trans i.property.1) ?_
    intro d hd
    let t := max (Order.succ d) k.val
    have ht : t < κ := max_lt (hκ.isSuccLimit.succ_lt hd) k.property
    have hh : ¬ ∀ j : SuccessorEntry κ t, wrhoLocalOrdinaryNumber (entryScale j) = 1 :=
      fun hAll => h ⟨t,ht,hAll⟩
    push Not at hh
    obtain ⟨j,hj⟩ := hh
    let i : SuccessorEntry κ k.val := ⟨j.val,(le_max_right _ _).trans j.property.1,j.property.2⟩
    exact ⟨i,(Order.lt_succ d).trans_le ((le_max_left _ _).trans j.property.1),
      (one_le_wrhoLocalOrdinaryNumber (entryScale j)).lt_of_ne hj.symm⟩

/-- Unsubdivided root test guests have no exceptional low component: only
the single root could have finite valency. This is the needed restricted
scope, unlike the degree-two paths of the subdivided tests. -/
theorem wrho_pack_exceptional_empty {I : Type u} [Nonempty I] {κ : Cardinal.{u}}
    {b : I → Cardinal.{u}} (s : Scales I κ b) (X : Tuple b) :
    UpperWrhoExceptional (pack s X).base.graph = ∅ := by
  let f := packIso s X
  have hFinite : {x | valency (pack s X).base.graph x < ℵ₀}.Finite := by
    apply (Set.finite_singleton (f none)).subset
    intro x hx
    change valency (pack s X).base.graph x < ℵ₀ at hx
    have hEq := valency_iso f.symm x
    rw [hEq] at hx
    cases h : f.symm x with
    | none =>
      change x = f none
      exact (f.apply_symm_apply x).symm.trans (congrArg f h)
    | some z =>
      obtain ⟨i,y⟩ := z
      change valency (forkGraph (fun i => (X i).graph) (Pad b)) (f.symm x) < ℵ₀ at hx
      have hD := fork_vertex_valency (fun j => (X j).graph) (Pad b) i y
        ((s.infinite i).trans_eq (Cardinal.mk_out (b i)).symm)
        ((X i).cardVertsLe.trans_eq (Cardinal.mk_out (b i)).symm)
      have hlt : valency (forkGraph (fun j => (X j).graph) (Pad b)) (some ⟨i,y⟩) < ℵ₀ :=
        h ▸ hx
      exact (hlt.not_ge ((hD.trans (Cardinal.mk_out (b i))).symm ▸ s.infinite i)).elim
  apply Set.eq_empty_of_forall_notMem
  intro C hC
  exact hC.2 (hFinite.subset (fun _ hx => hx.2))

def WrhoArbitraryCover (κ ρ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : WrhoGuestCode κ ρ) (H : GraphCode κ) =>
    ∃ f : G.val.graph ↪g H.graph, PreservesValency G.val.graph H.graph f) q

theorem wrho_pack_readout_card {I : Type u} [Nonempty I] {κ ρ q : Cardinal.{u}}
    {b : I → Cardinal.{u}} (s : Scales I κ b) (h : WrhoArbitraryCover κ ρ q) :
    1 ≤ q ∧ Order.cof (Tuple b) ≤ q*κ := by
  let code (X : Tuple b) : WrhoGuestCode κ ρ :=
    ⟨(pack s X).base,packDegree s X,by rw [wrho_pack_exceptional_empty]; simp⟩
  obtain ⟨F,hF,hC⟩ := h
  let Y : Tuple b := fun _ => ⟨∅,⊥⟩
  obtain ⟨U,hU,_⟩ := hC (code Y)
  have hOne : 1 ≤ q :=
    (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨U,hU⟩⟩)).trans hF
  let pointed (z : Σ H : F, H.val.verts) : PointedCode κ := ⟨z.1.val,z.2⟩
  have hCount : Cardinal.mk (Σ H : F,H.val.verts) ≤ q*κ := by
    rw [Cardinal.mk_sigma]
    calc
      _ ≤ Cardinal.sum (fun _ : F => κ) := Cardinal.sum_le_sum _ _ fun H => H.val.cardVertsLe
      _ = Cardinal.mk F * κ := Cardinal.sum_const' _ _
      _ ≤ q*κ := mul_le_mul' hF le_rfl
  refine ⟨hOne,(rootedUnsubdividedCover s (q*κ)).mpr ?_⟩
  refine ⟨Set.range pointed,Cardinal.mk_range_le.trans hCount,fun X => ?_⟩
  obtain ⟨H,hH,f,hf⟩ := hC (code X)
  exact ⟨⟨H,f (pack s X).root⟩,⟨⟨⟨H,hH⟩,f (pack s X).root⟩,rfl⟩,f,rfl,hf⟩

theorem wrho_aleph_omega_C_lower (ρ q : Cardinal.{u})
    (h : WrhoArbitraryCover (ℵ_ (Ordinal.omega0 : Ordinal.{u})) ρ q) :
    ordinaryWrhoTailMinimum (ℵ_ (Ordinal.omega0 : Ordinal.{u})) ≤ q := by
  let κ : Cardinal.{u} := ℵ_ (Ordinal.omega0 : Ordinal.{u})
  have hκ : κ.IsSingular := Cardinal.isSingular_aleph_omega0
  have hω : ℵ₀ < κ := hκ.aleph0_le.lt_of_ne
    (fun h => Cardinal.not_isSingular_aleph0 (h.symm ▸ hκ))
  obtain ⟨k,hωk,hk⟩ := wrhoTailMinimum_attained_beyond κ hκ.pos ℵ₀ hω
  let I := SuccessorEntry κ k.val
  let b := entryScale (κ := κ) (k := k.val)
  let _ : Nonempty I := by
    obtain ⟨j,hj⟩ := (show Order.succ k.val ∈ Set.range b from by
      rw [entryScale_range]
      exact ⟨Order.le_succ _,hκ.isSuccLimit.succ_lt k.property,⟨_,rfl⟩⟩)
    exact ⟨j⟩
  have s : Scales I κ b :=
    ⟨hκ.aleph0_le,fun j => hωk.trans j.property.1,fun j => j.val.value_lt,
      fun j => (mk_ladder_entry_le_aleph0 wrho_ladder_at_omega hωk).trans (hωk.trans j.property.1),
      successor_tail_iSup hκ k.property⟩
  obtain ⟨hOne,hRead⟩ := wrho_pack_readout_card s h
  change Order.cof (OrdinaryWrhoTuple κ k.val) ≤ q*κ at hRead
  rw [hk] at hRead
  rcases wrhoTailMinimum_dichotomy κ hκ with he | hl
  · exact he.symm ▸ hOne
  · have hq : κ < q := by
      by_contra! hq
      exact hl.not_ge (hRead.trans ((mul_le_mul' hq le_rfl).trans_eq (Cardinal.mul_eq_self hκ.aleph0_le)))
    exact hRead.trans_eq (Cardinal.mul_eq_left (hκ.aleph0_le.trans hq.le) hq.le hκ.pos.ne')

#print axioms wrho_pack_exceptional_empty
#print axioms wrho_aleph_omega_C_lower
end
end IU.ValencyUpper
