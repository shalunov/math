module
public import HolyCountableProbeReadbackExact

@[expose] public section
open scoped Classical Cardinal
open Ordinal Order
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def HolyStarWitness {c : Cardinal.{u}} (g : Ordinal.{u}) : Prop :=
  ∃ (V : Type u) (o : LinearOrder V), letI := o
    ∃ (w : WellFoundedLT V), letI := w
      ∃ G : SimpleGraph V, HolyOrdinalSplitting c G ∧
        ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W], ∀ f : V ≃ W,
          HolyLotiStar G f → g < typeLT W

theorem holy_starWitness_of_lotiWitness {c : Cardinal.{u}} {g : Ordinal.{u}}
    (h : HolyUncountableWitness (c:=c) g) : HolyStarWitness (c:=c) g := by
  obtain ⟨V,o,w,G,hG,h⟩ := h
  let := o
  let := w
  exact ⟨V,o,w,G,hG,fun W _ _ f hf => h W f (holy_loti_of_lotiStar hf)⟩

theorem holy_countable_probe_witness {g : Ordinal.{u}}
    (hg : g < (Order.succ (ℵ₀ : Cardinal.{u})).ord) :
    HolyStarWitness (c:=ℵ₀) g := by
  let η := Order.succ (Order.succ g)
  have hLimit := Cardinal.isSuccLimit_ord (Order.le_succ (ℵ₀ : Cardinal.{u}))
  have hη : η < (Order.succ (ℵ₀ : Cardinal.{u})).ord := hLimit.succ_lt (hLimit.succ_lt hg)
  let I := η.ToType
  have hI : Cardinal.mk I ≤ ℵ₀ := by
    have hcard : η.card ≤ ℵ₀ := Order.lt_succ_iff.mp (Cardinal.lt_ord.mp hη)
    exact ((Ordinal.card_type (fun (a b : I) => a < b)).symm.trans
      (congrArg Ordinal.card (Ordinal.type_toType η))).trans_le hcard
  let em (X : Type u) (hX : Cardinal.mk X ≤ ℵ₀) : X ↪ HolyOmega.{u} :=
    Classical.choice ((Cardinal.le_def _ _).mp (hX.trans_eq holy_omega_card.symm))
  let e := em (I × I) (by
    simp only [Cardinal.mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' hI hI).trans_eq (Cardinal.mul_eq_self le_rfl))
  let s := em (I × HolyOmega.{u}) (by
    simp only [Cardinal.mk_prod,Cardinal.lift_id,holy_omega_card]
    exact (mul_le_mul' hI le_rfl).trans_eq (Cardinal.mul_eq_self le_rfl))
  refine ⟨HolyCountVertex I,inferInstance,inferInstance,holyCountGraph e s,
    holyCount_graph_splitting hI e s,?_⟩
  intro W _ _ f hf
  have h := (Ordinal.type_toType η).symm.trans_le (holyCount_copy_type_lower e s hf)
  exact Order.succ_lt_succ_iff.mp ((Order.lt_succ (Order.succ g)).trans_le h)

theorem holy_two_blocks_under_succ {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) :
    c.ord * (2 : Ordinal.{u}) < (Order.succ c).ord := by
  apply Cardinal.lt_ord.mpr
  rw [Ordinal.card_mul,Cardinal.card_ord]
  have ht : (2 : Ordinal.{u}).card ≤ c := by
    have h₂ : (2 : Ordinal.{u}).card = 2 := by simp
    rw [h₂]
    exact (show (2 : Cardinal.{u}) ≤ ℵ₀ by simp).trans hc
  exact ((mul_le_mul' le_rfl ht).trans_eq (Cardinal.mul_eq_self hc)).trans_lt (Order.lt_succ c)

/-- Theorem 17.6.5 (uni:val:holy41), with weak copies read as the selected subgraphs.
    The bijective relabelling refers to that copy and imposes no order condition on the mapping. -/
theorem holy_question_four_one (c : Cardinal.{u}) (hc : ℵ₀ ≤ c) :
    (∀ g : Ordinal.{u}, g < (Order.succ c).ord → HolyStarWitness (c:=c) g) ∧
    HolyStarWitness (c:=c) (c.ord * (2 : Ordinal.{u})) ∧
    (ℵ₀ < c → (∀ g : Ordinal.{u}, g < (Order.succ c).ord → HolyUncountableWitness (c:=c) g) ∧
      HolyUncountableWitness (c:=c) (c.ord * (2 : Ordinal.{u}))) := by
  have h (g : Ordinal.{u}) (hg : g < (Order.succ c).ord) : HolyStarWitness (c:=c) g := by
    rcases eq_or_lt_of_le hc with h | h
    · subst c
      exact holy_countable_probe_witness hg
    · exact holy_starWitness_of_lotiWitness (holy_uncountable_probe_witness h hg)
  refine ⟨h,h _ (holy_two_blocks_under_succ hc),fun hUnc => ?_⟩
  exact ⟨fun _ hg => holy_uncountable_probe_witness hUnc hg,
    holy_uncountable_probe_witness hUnc (holy_two_blocks_under_succ hc)⟩

def holySelectedCopy {V W : Type u} (G : SimpleGraph V) (f : V ≃ W) : SimpleGraph W where
  Adj x y := G.Adj (f.symm x) (f.symm y)
  symm := ⟨fun _ _ h => SimpleGraph.Adj.symm h⟩
  loopless := ⟨fun x => G.loopless.irrefl (f.symm x)⟩

theorem holySelectedCopy_neighbors {V W : Type u} (G : SimpleGraph V) (f : V ≃ W) (v : V) :
    (holySelectedCopy G f).neighborSet (f v) = f '' G.neighborSet v := by
  ext x
  change G.Adj (f.symm (f v)) (f.symm x) ↔ _
  rw [Equiv.symm_apply_apply]
  constructor
  · intro h
    exact ⟨f.symm x,h,f.apply_symm_apply x⟩
  · rintro ⟨z,h,rfl⟩
    rw [Equiv.symm_apply_apply]
    exact h

theorem holySelectedCopy_is_weak_subgraph {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V ↪ W) (h : ∀ x y, G.Adj x y → H.Adj (f x) (f y)) (x y : Set.range f) :
    (holySelectedCopy G (Equiv.ofInjective f f.injective)).Adj x y → H.Adj x.val y.val := by
  let e := Equiv.ofInjective f f.injective
  intro h'
  have he (w : Set.range f) : f (e.symm w) = w.val :=
    congrArg Subtype.val (e.apply_symm_apply w)
  exact (he x) ▸ (he y) ▸ (h _ _ h')

#print axioms holy_question_four_one
#print axioms holySelectedCopy_is_weak_subgraph
end
end IU.Root.Ch17.JointGroups
