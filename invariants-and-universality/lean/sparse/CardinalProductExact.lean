module
public import SingularValencyGlobalExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.CardinalProduct
open IU.Root IU.Root.GlobalValency IU.ValencyUpper
noncomputable section

abbrev SuccessorOrdinal (b : Cardinal.{u}) := (Order.succ b).ord.ToType

/-- Normalized disjoint sums of increasingly long initial catalogue segments. -/
def chainAt {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (f : SuccessorOrdinal b → GraphCode b) (a : SuccessorOrdinal b) : GraphCode b :=
  ordinaryPool b hb (fun t : Set.Iio a => f t.val) (by
    let g : Set.Iio a ↪ (Ordinal.ToType.toOrd a).val.ToType :=
      ⟨fun x => Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd x.val).val,
        (Ordinal.ToType.mk.symm.lt_iff_lt).mpr x.property⟩,
        fun x y hxy => by
          apply Subtype.ext
          apply Ordinal.ToType.mk.symm.injective
          apply Subtype.ext
          change Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd x.val).val,_⟩ =
            Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd y.val).val,_⟩ at hxy
          have he := (Ordinal.ToType.mk (o := (Ordinal.ToType.toOrd a).val)).injective hxy
          exact congrArg (fun z : Set.Iio (Ordinal.ToType.toOrd a).val => z.val) he⟩
    exact ((Cardinal.mk_le_of_injective g.injective).trans_eq
      (by rw [← Ordinal.card_type LT.lt, Ordinal.type_toType])).trans
        (Order.le_of_lt_succ (Cardinal.lt_ord.mp (Ordinal.ToType.toOrd a).property)))

theorem chainAt_mono {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (f : SuccessorOrdinal b → GraphCode b) : Monotone (chainAt hb f) := by
  intro a c hac
  unfold chainAt ordinaryPool
  let inc : Set.Iio a ↪ Set.Iio c :=
    ⟨fun t => ⟨t.val,t.property.trans_le hac⟩,
      fun x y hxy => Subtype.ext (congrArg (fun (t : Set.Iio c) => t.val) hxy)⟩
  have F : sigmaGraph (fun j : Set.Iio a => (f j.val).graph) ↪g
      sigmaGraph (fun j : Set.Iio c => (f j.val).graph) :=
    ⟨⟨fun x => ⟨inc x.1,x.2⟩,by
      rintro ⟨i,x⟩ ⟨j,y⟩ h
      have hij : i = j := inc.injective (congrArg Sigma.fst h)
      subst j
      have hp : (⟨inc i,x⟩ : Σ j : Set.Iio c, (f j.val).verts) = ⟨inc i,y⟩ := h
      have he : x = y := eq_of_heq (Sigma.mk.inj hp).2
      subst y
      rfl⟩,by
    rintro ⟨i,x⟩ ⟨j,y⟩
    change (sigmaGraph (fun k : Set.Iio c => (f k.val).graph)).Adj
      ⟨inc i,x⟩ ⟨inc j,y⟩ ↔
      (sigmaGraph (fun k : Set.Iio a => (f k.val).graph)).Adj ⟨i,x⟩ ⟨j,y⟩
    by_cases hij : i = j
    · subst j
      simp [sigmaGraph]
      rfl
    · have hne : inc i ≠ inc j := fun h => hij (inc.injective h)
      simp [sigmaGraph,hij,hne]⟩
  exact ⟨(GraphCode.normalIso _ _).toEmbedding.comp
    (F.comp (GraphCode.normalIso _ _).symm.toEmbedding)⟩

theorem chainAt_cofinal {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (f : SuccessorOrdinal b → GraphCode b) (h : ∀ X, ∃ a, X ≤ f a) :
    ∀ X, ∃ a, X ≤ chainAt hb f a := by
  intro X
  obtain ⟨a,ha⟩ := h X
  let aa := Order.succ (Ordinal.ToType.toOrd a).val
  have haa : aa < (Order.succ b).ord :=
    (Cardinal.isSuccLimit_ord (hb.trans (Order.le_succ _))).succ_lt
      (Ordinal.ToType.toOrd a).property
  let c : SuccessorOrdinal b := Ordinal.ToType.mk ⟨aa,haa⟩
  have hac : a < c := by
    apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
    change (Ordinal.ToType.toOrd a).val < (Ordinal.ToType.toOrd c).val
    rw [show Ordinal.ToType.toOrd c = ⟨aa,haa⟩ from Ordinal.ToType.mk.symm_apply_apply _]
    exact Order.lt_succ _
  refine ⟨c,ha.trans ?_⟩
  exact into_ordinaryPool b hb (fun j : Set.Iio c => f j.val) _ ⟨a,hac⟩

theorem chain_readout_pair (b : Cardinal.{u}) (hb : ℵ₀ ≤ b)
    (hcof : ordinaryHostNumber b = Order.succ b) :
    ∃ (f : SuccessorOrdinal b → GraphCode b) (g : GraphCode b → SuccessorOrdinal b),
      Monotone f ∧ Monotone g ∧ (∀ X, X ≤ f (g X)) ∧
      (∀ a, ∃ X, a ≤ g X) := by
  obtain ⟨S,hS,hsize⟩ := Order.exists_cof_eq (GraphCode b)
  let e : SuccessorOrdinal b ≃ S := Classical.choice (Cardinal.eq.mp
    ((Cardinal.mk_ord_toType _).trans (hsize.trans hcof).symm))
  let f : SuccessorOrdinal b → GraphCode b := chainAt hb (fun a => (e a).val)
  have hf : Monotone f := chainAt_mono hb _
  have hn (X : GraphCode b) : {a | X ≤ f a}.Nonempty := by
    apply chainAt_cofinal hb
    intro U
    obtain ⟨Y,hY,hUY⟩ := hS U
    exact ⟨e.symm ⟨Y,hY⟩, by simpa using hUY⟩
  let g (X : GraphCode b) : SuccessorOrdinal b :=
    wellFounded_lt.min {a | X ≤ f a} (hn X)
  have hg (X : GraphCode b) : X ≤ f (g X) :=
    wellFounded_lt.prop_min (hn X)
  refine ⟨f,g,hf,?_,hg,?_⟩
  · intro x y hxy
    exact WellFoundedLT.min_le (s := {a | x ≤ f a}) (hxy.trans (hg y))
  · intro a
    by_contra! hh
    have htop : IsTop (f a) := fun X => (hg X).trans (hf (hh X).le)
    have he : ordinaryHostNumber b = 1 := Order.cof_eq_one_iff.mpr ⟨f a,htop⟩
    rw [hcof] at he
    exact (not_le_of_gt (Order.lt_succ b)) ((he.trans_le
      (Cardinal.one_lt_aleph0.le.trans hb)) : Order.succ b ≤ b)

abbrev BadEntry (κ k : Cardinal.{u}) :=
  {j : SuccessorEntry κ k // 1 < ordinaryHostNumber (entryScale j)}

abbrev BadTuple (κ k : Cardinal.{u}) :=
  ∀ j : BadEntry κ k, SuccessorOrdinal (entryScale j.val)

def cardinalTailMinimum (κ : Cardinal.{u}) : Cardinal.{u} :=
  ⨅ k : Set.Iio κ, Order.cof (BadTuple κ k.val)

private theorem cofinal_iff {T : Type u} [Preorder T] (q : Cardinal.{u}) :
    CofinalAt (fun (X Y : T) => X ≤ Y) q ↔ Order.cof T ≤ q := by
  constructor
  · rintro ⟨S,hs,hS⟩
    exact (Order.cof_le hS).trans hs
  · intro h
    obtain ⟨S,hS,he⟩ := Order.exists_cof_eq T
    exact ⟨S,he.trans_le h,hS⟩

theorem bad_coordinate_cover_restrict {κ k t q : Cardinal.{u}} (h : k ≤ t)
    (hC : CofinalAt (fun (X Y : BadTuple κ k) => X ≤ Y) q) :
    CofinalAt (fun (X Y : BadTuple κ t) => X ≤ Y) q := by
  classical
  let inc (j : BadEntry κ t) : BadEntry κ k :=
    ⟨⟨j.val.val,h.trans j.val.property.1,j.val.property.2⟩,j.property⟩
  let ext (X : BadTuple κ t) (j : BadEntry κ k) : SuccessorOrdinal (entryScale j.val) :=
    if hj : t ≤ entryScale j.val then X ⟨⟨j.val.val,hj,j.val.property.2⟩,j.property⟩
    else Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.mpr (Cardinal.succ_pos _)⟩
  refine cofinalAt_of_coding ext (fun Y j => Y (inc j)) ?_ q hC
  intro X Y hXY j
  have he : ext X (inc j) = X j := by
    unfold ext
    exact dite_eq_left j.val.property.1
  exact he ▸ hXY (inc j)

theorem graph_bad_tail_cover_iff {κ k q : Cardinal.{u}} (hk : ℵ₀ ≤ k)
    (hLate : ∀ j : BadEntry κ k, ordinaryHostNumber (entryScale j.val) = Order.succ (entryScale j.val)) :
    CofinalAt (fun (X Y : OrdinaryWrhoTuple κ k) => X ≤ Y) q ↔
    CofinalAt (fun (X Y : BadTuple κ k) => X ≤ Y) q := by
  classical
  choose f g hf hg hfg hcof using fun (j : BadEntry κ k) =>
    chain_readout_pair (entryScale j.val) (hk.trans j.val.property.1) (hLate j)
  let read (X : OrdinaryWrhoTuple κ k) (j : BadEntry κ k) :
      SuccessorOrdinal (entryScale j.val) := g j (X j.val)
  let lift (A : BadTuple κ k) (j : SuccessorEntry κ k) : GraphCode (entryScale j) :=
    if hj : 1 < ordinaryHostNumber (entryScale j) then f ⟨j,hj⟩ (A ⟨j,hj⟩)
    else Classical.choose (Order.cof_eq_one_iff.mp
      (le_antisymm (not_lt.mp hj) (one_le_ordinaryHostNumber (entryScale j))))
  have liftBad (A : BadTuple κ k) (j : BadEntry κ k) : lift A j.val = f j (A j) :=
    dite_eq_left j.property
  have liftGood (A : BadTuple κ k) (j : SuccessorEntry κ k)
      (hj : ¬1 < ordinaryHostNumber (entryScale j)) : IsTop (lift A j) := by
    unfold lift
    rw [dite_eq_right hj]
    exact Classical.choose_spec (Order.cof_eq_one_iff.mp
      (le_antisymm (not_lt.mp hj) (one_le_ordinaryHostNumber (entryScale j))))
  constructor
  · intro h
    let ask (A : BadTuple κ k) (j : SuccessorEntry κ k) : GraphCode (entryScale j) :=
      if hj : 1 < ordinaryHostNumber (entryScale j) then
        Classical.choose (hcof ⟨j,hj⟩ (A ⟨j,hj⟩))
      else ⟨∅,⊥⟩
    refine cofinalAt_of_coding ask read ?_ q h
    intro A X hAX j
    have he : ask A j.val = Classical.choose (hcof j (A j)) := dite_eq_left j.property
    exact (Classical.choose_spec (hcof j (A j))).trans
      ((hg j) (he ▸ hAX j.val))
  · intro h
    refine cofinalAt_of_coding read lift ?_ q h
    intro X A hXA j
    by_cases hj : 1 < ordinaryHostNumber (entryScale j)
    · let i : BadEntry κ k := ⟨j,hj⟩
      change X i.val ≤ lift A i.val
      rw [liftBad]
      exact (hfg i (X i.val)).trans ((hf i) (hXA i))
    · exact liftGood A j hj (X j)

theorem graph_bad_tail_minimum {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    {t : Cardinal.{u}} (ht : t < κ) (hInf : ℵ₀ ≤ t)
    (hLate : ∀ j : BadEntry κ t, ordinaryHostNumber (entryScale j.val) = Order.succ (entryScale j.val)) :
    ordinaryWrhoTailMinimum κ = cardinalTailMinimum κ := by
  have hLocal (k : Set.Iio κ) (h : t ≤ k.val) : ∀ q,
      CofinalAt (fun (X Y : OrdinaryWrhoTuple κ k.val) => X ≤ Y) q ↔
      CofinalAt (fun (X Y : BadTuple κ k.val) => X ≤ Y) q :=
    fun q => graph_bad_tail_cover_iff (hInf.trans h) (fun j =>
      hLate ⟨⟨j.val.val,h.trans j.val.property.1,j.val.property.2⟩,j.property⟩)
  have hLeft (k : Set.Iio κ) : ordinaryWrhoTailMinimum κ ≤
      Order.cof (OrdinaryWrhoTuple κ k.val) := ciInf_le' _ k
  have hRight (k : Set.Iio κ) : cardinalTailMinimum κ ≤
      Order.cof (BadTuple κ k.val) := ciInf_le' _ k
  let _ : Nonempty (Set.Iio κ) := ⟨⟨0,hκ.pos⟩⟩
  obtain ⟨a,ha⟩ := ordinaryWrhoTailMinimum_attained κ hκ.pos
  obtain ⟨b,hb⟩ : ∃ b : Set.Iio κ, Order.cof (BadTuple κ b.val) =
      cardinalTailMinimum κ := ciInf_mem _
  apply le_antisymm
  · let k : Set.Iio κ := ⟨max t b.val,max_lt ht b.property⟩
    apply (hLeft k).trans
    apply (cofinal_iff _).mp
    apply (hLocal k (le_max_left _ _) _).mpr
    exact bad_coordinate_cover_restrict (le_max_right _ _)
      ((cofinal_iff _).mpr hb.le)
  · let k : Set.Iio κ := ⟨max t a.val,max_lt ht a.property⟩
    apply (hRight k).trans
    apply (cofinal_iff _).mp
    apply (hLocal k (le_max_left _ _) _).mp
    exact ordinaryWrhoTail_cover_restrict (le_max_right _ _)
      ((cofinal_iff _).mpr ha.le)

/-- The book's exact product of successor cardinals, ordered coordinatewise.
The all-budget formulation identifies the attained least graph host count. -/
theorem uni_val_cardprod (α : Ordinal.{u}) (θ : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (hPow : EventualPower (ℵ_ α) θ)
    (_hUnbounded : ∀ d < ℵ_ α, ∃ j : BadEntry (ℵ_ α) d, d ≤ entryScale j.val)
    (hLate : ∃ t < ℵ_ α, ∀ j : BadEntry (ℵ_ α) t,
      ordinaryHostNumber (entryScale j.val) = Order.succ (entryScale j.val)) :
    ∀ q, OneCut.AllInternalCover (ℵ_ α) q ↔ cardinalTailMinimum (ℵ_ α) ≤ q := by
  obtain ⟨t,ht,h⟩ := hLate
  let k := max ℵ₀ t
  have he : ordinaryWrhoTailMinimum (ℵ_ α) = cardinalTailMinimum (ℵ_ α) :=
    graph_bad_tail_minimum hκ (t := k) (max_lt (((le_self_add : ℵ₀ ≤ ℵ₀ + α.card).trans hθ).trans_lt hθκ) ht) (le_max_left _ _)
      (fun j => h ⟨⟨j.val.val,(le_max_right _ _).trans j.val.property.1,j.val.property.2⟩,
        j.property⟩)
  intro q
  rw [← he]
  exact (eventual_power_graph_equivalence α θ q hκ hθ hθκ hPow).1

/-- Literal equality of cardinal numbers; in addition the left minimum is attained. -/
theorem uni_val_cardprod_number (α : Ordinal.{u}) (θ : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (hPow : EventualPower (ℵ_ α) θ)
    (hUnbounded : ∀ d < ℵ_ α, ∃ j : BadEntry (ℵ_ α) d, d ≤ entryScale j.val)
    (hLate : ∃ t < ℵ_ α, ∀ j : BadEntry (ℵ_ α) t,
      ordinaryHostNumber (entryScale j.val) = Order.succ (entryScale j.val)) :
    IsLeast {q | OneCut.AllInternalCover (ℵ_ α) q} (cardinalTailMinimum (ℵ_ α)) ∧
    sInf {q | OneCut.AllInternalCover (ℵ_ α) q} = cardinalTailMinimum (ℵ_ α) := by
  let h := uni_val_cardprod α θ hκ hθ hθκ hPow hUnbounded hLate
  have hl : IsLeast {q | OneCut.AllInternalCover (ℵ_ α) q} (cardinalTailMinimum (ℵ_ α)) :=
    ⟨(h _).mpr le_rfl,fun _ hq => (h _).mp hq⟩
  exact ⟨hl,hl.csInf_eq⟩

#print axioms chain_readout_pair
#print axioms graph_bad_tail_minimum
#print axioms uni_val_cardprod
#print axioms uni_val_cardprod_number

end
end IU.Root.CardinalProduct
