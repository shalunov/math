module
public import HolyUncountableProbeExact

@[expose] public section
open scoped Cardinal Classical
open Ordinal Order
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem holy_type_split {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (S : Set V) (a : V) (ha : a ∉ S) :
    typeLT S = typeLT (S ∩ Set.Iio a : Set V) + typeLT (S ∩ Set.Ioi a : Set V) := by
  let L := (S ∩ Set.Iio a : Set V)
  let U := (S ∩ Set.Ioi a : Set V)
  let m (z : L ⊕ₗ U) : S :=
    match ofLex z with
    | .inl x => ⟨x.val,x.property.1⟩
    | .inr x => ⟨x.val,x.property.1⟩
  have hm : StrictMono m := by
    rintro (x|x) (y|y) h
    · change x < y
      exact Sum.Lex.inl_lt_inl_iff.mp h
    · exact x.property.2.trans y.property.2
    · exact False.elim (Sum.Lex.not_inr_lt_inl h)
    · change x < y
      exact Sum.Lex.inr_lt_inr_iff.mp h
  have hs : Function.Surjective m := by
    intro y
    rcases lt_trichotomy y.val a with h|h|h
    · exact ⟨holyLeft (⟨y.val,y.property,h⟩ : L),rfl⟩
    · exact False.elim (ha (h ▸ y.property))
    · exact ⟨holyRight (⟨y.val,y.property,h⟩ : U),rfl⟩
  exact (Ordinal.type_eq.mpr ⟨(StrictMono.orderIsoOfSurjective m hm hs).symm.toRelIsoLT⟩).trans
    Ordinal.type_lt_sum_lex

theorem holy_loti_of_lotiStar {V W : Type u} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder W] [WellFoundedLT W] {G : SimpleGraph V} {f : V ≃ W} (h : HolyLotiStar G f) :
    HolyLoti G f := by
  intro v
  have hv : v ∉ G.neighborSet v := G.loopless.irrefl v
  have hv' : f v ∉ f '' G.neighborSet v := by
    rintro ⟨x,hx,he⟩
    exact hv (f.injective he ▸ hx)
  exact (holy_type_split _ _ hv').trans
    ((congrArg₂ (·+·) (h v).1 (h v).2).trans (holy_type_split _ _ hv).symm)

theorem holyUncountable_graph_splitting {I : Type u} [LinearOrder I] [WellFoundedLT I]
    {c : Cardinal.{u}} (hc : ℵ₀ < c) (hI : Cardinal.mk I ≤ c)
    (e : (I × Option I) ↪ c.ord.ToType) :
    HolyOrdinalSplitting c (holyUncountableGraph e) := by
  constructor
  · change Cardinal.mk ((I × HolyOmega.{u}) ⊕ c.ord.ToType) = c
    have hΩ : Cardinal.mk HolyOmega.{u} = ℵ₀ :=
      (Ordinal.card_type (fun (a b : HolyOmega.{u}) => a < b)).symm.trans
        (by rw [Ordinal.type_toType,Ordinal.card_omega0])
    simp only [Cardinal.mk_prod,Cardinal.mk_sum,Cardinal.lift_id,Cardinal.mk_ord_toType,hΩ]
    exact le_antisymm ((add_le_add ((mul_le_mul' hI hc.le).trans_eq (Cardinal.mul_eq_self hc.le))
      le_rfl).trans_eq (Cardinal.add_eq_self hc.le)) le_add_self
  · have hω : Ordinal.omega0.{u} < c.ord := Cardinal.lt_ord.mpr (Ordinal.card_omega0.symm ▸ hc)
    have hω' : Ordinal.omega0.{u}+1 < c.ord :=
      Order.succ_eq_add_one (Ordinal.omega0.{u}) ▸ (Cardinal.isSuccLimit_ord hc.le).succ_lt hω
    rintro (p|q)
    · exact (holy_neighbor_type_le_of_right (holyUncountableIncidence e) p).trans_eq (Ordinal.type_toType _)
    · by_cases h : q ∈ Set.range e
      · obtain ⟨⟨i,j⟩,hq⟩ := h
        change e (i,j) = q at hq
        subst q
        cases j with
        | none =>
          exact ((holy_type_set_congr (holyUncountable_neighborhood_none e i)).trans
            (holyPrincipalBlock_type i)).trans_le hω.le
        | some j =>
          by_cases h : i < j
          · exact (holyUncountable_neighborhood_some_type e h).trans_le hω'.le
          · exact ((holy_type_set_congr ((holyUncountable_neighborhood_some e i j).trans
                (ite_eq_right h))).trans (holyPrincipalBlock_type i)).trans_le hω.le
      · have hempty : (holyUncountableGraph e).neighborSet (holyRight q) = ∅ := by
          rw [holyUncountableGraph,holyBipartite_right_neighbors]
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro _ ⟨p,⟨i,j,hq',_⟩,_⟩
          exact h ⟨(i,j),hq'⟩
        exact (holy_type_set_congr hempty).trans_le (by simp)

def HolyUncountableWitness {c : Cardinal.{u}} (g : Ordinal.{u}) : Prop :=
  ∃ (V : Type u) (o : LinearOrder V), letI := o
    ∃ (w : WellFoundedLT V), letI := w
      ∃ G : SimpleGraph V, HolyOrdinalSplitting c G ∧
        ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W], ∀ f : V ≃ W,
          HolyLoti G f → g < typeLT W

theorem holy_uncountable_probe_witness {c : Cardinal.{u}} (hc : ℵ₀ < c) {g : Ordinal.{u}}
    (hg : g < (Order.succ c).ord) : HolyUncountableWitness (c:=c) g := by
  let η := Order.succ g
  have hη : η < (Order.succ c).ord :=
    (Cardinal.isSuccLimit_ord (hc.le.trans (Order.le_succ c))).succ_lt hg
  have hI : Cardinal.mk η.ToType ≤ c := by
    rw [← Ordinal.card_type (fun (a b : η.ToType) => a < b),Ordinal.type_toType]
    exact Order.lt_succ_iff.mp (Cardinal.lt_ord.mp hη)
  have hP : Cardinal.mk (η.ToType × Option η.ToType) ≤ c := by
    simp only [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_option]
    exact (mul_le_mul' hI
      ((add_le_add hI (Cardinal.one_le_aleph0.trans hc.le)).trans_eq (Cardinal.add_eq_self hc.le))).trans_eq
      (Cardinal.mul_eq_self hc.le)
  let e : (η.ToType × Option η.ToType) ↪ c.ord.ToType := Classical.choice
    ((Cardinal.le_def _ _).mp (hP.trans_eq (Cardinal.mk_ord_toType c).symm))
  refine ⟨HolyPrincipal η.ToType ⊕ₗ c.ord.ToType,inferInstance,inferInstance,holyUncountableGraph e,
    holyUncountable_graph_splitting hc hI e,?_⟩
  intro W _ _ f hf
  have he := (RelEmbedding.ofMonotone (r := (· < ·)) (s := (· < ·))
    (fun i : η.ToType => f (holyLeft (holyBlockAnchor i))) (holyUncountable_block_order e hf)).ordinal_type_le
  exact (Order.lt_succ g).trans_le ((Ordinal.type_toType _).symm.trans_le he)

#print axioms holy_loti_of_lotiStar
#print axioms holy_uncountable_probe_witness
end
end IU.Root.Ch17.JointGroups
