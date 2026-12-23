module
public import Ch17ExactMenuTheorem
public import WholeStarCatalogueExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar
open OrdinaryBlocks MenuNormalization ForestHost
noncomputable section
variable {κ : Cardinal.{u}}

def ComponentBounded (G : CappedGraph κ) : Prop :=
  ∀ i : G.val.graph.ConnectedComponent, ∃ m : Cardinal.{u}, ℵ₀ ≤ m ∧ m < κ ∧
    ∀ K, IsMaximalBlock i.toSimpleGraph K → Cardinal.mk K.support ≤ m

def SameClassUniversal (m κ : Cardinal.{u}) (hm : 2 ≤ m) : Prop :=
  ∃ H : Guest (sizePalette m hm) m κ, ∀ G : Guest (sizePalette m hm) m κ,
    MenuEmb G.val.val.graph H.val.val.graph m

theorem one_host_iff {m : Cardinal.{u}} (hm : 2 ≤ m) :
    MenuInternalCover (sizePalette m hm) m κ 1 ↔ SameClassUniversal m κ hm := by
  constructor
  · rintro ⟨s,hs,h⟩
    have hN : Nonempty (Guest (sizePalette m hm) m κ) := by
      let G : SimpleGraph (ULift.{u} Empty) := ⊥
      have hB : Cardinal.mk (ULift.{u} Empty) ≤ κ := by simp
      let e := GraphCode.normalIso G hB
      exact ⟨⟨⟨GraphCode.ofGraph G hB,fun x => (e.symm x).down.elim⟩,
        fun _ h => (e.symm h.2.1.hasEdge.choose).down.elim⟩⟩
    obtain ⟨H,hH,_⟩ := h hN.some
    refine ⟨H,fun G => ?_⟩
    obtain ⟨J,hJ,hE⟩ := h G
    have he : J = H := (Cardinal.mk_le_one_iff_set_subsingleton.mp hs) hJ hH
    exact he ▸ hE
  · rintro ⟨H,h⟩
    exact ⟨{H},(Cardinal.mk_singleton H).le,fun G => ⟨H,Set.mem_singleton _,h G⟩⟩

theorem pool_componentwise_above (hκ : ℵ₀ < κ) {m₀ : Cardinal.{u}} (h₀ : ℵ₀ ≤ m₀) (h₀κ : m₀ < κ)
    (HU : ∀ (m : Cardinal.{u}) (hm : ℵ₀ ≤ m), m₀ ≤ m → m < κ →
      SameClassUniversal m κ ((by simp : (2 : Cardinal.{u}) ≤ ℵ₀).trans hm)) :
    ∃ H : CappedGraph κ, ∀ G : CappedGraph κ, ComponentBounded G →
      ∃ f : G.val.graph ↪g H.val.graph, PreservesEDist G.val.graph H.val.graph f ∧
        PreservesValency G.val.graph H.val.graph f := by
  let I := {m : IU.ValencyUpper.DegreeCode κ // m₀ ≤ m.value}
  have hI : Cardinal.mk I ≤ κ := (Cardinal.mk_subtype_le _).trans
    ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType κ))
  let H (i : I) := (HU i.val.value (h₀.trans i.property) i.property i.val.value_lt).choose
  let X (j : I × κ.ord.ToType) := (H j.1).val.val.verts
  let B (j : I × κ.ord.ToType) := (H j.1).val.val.graph
  let K := sigmaGraph B
  have hJ : Cardinal.mk (I × κ.ord.ToType) ≤ κ := by
    simp only [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_ord_toType]
    exact (mul_le_mul' hI le_rfl).trans_eq (Cardinal.mul_eq_self hκ.le)
  have hS : Cardinal.mk (Σ j, X j) ≤ κ := PacketTheorem.sigma_card_le hκ.le hJ
    (fun j => (H j.1).val.val.cardVertsLe)
  let E := GraphCode.normalIso K hS
  have hCap (y : (GraphCode.ofGraph K hS).verts) :
      valency (GraphCode.ofGraph K hS).graph y < κ := by
    have he := valency_iso E.symm y
    generalize hh : E.symm y = z at he
    rcases z with ⟨j,x⟩
    exact he.trans_lt ((sigmaGraphIn_valency B j x).symm.trans_lt ((H j.1).val.property x))
  refine ⟨⟨GraphCode.ofGraph K hS,hCap⟩,?_⟩
  intro G hG
  let o := componentIso G.val.graph
  let J := G.val.graph.ConnectedComponent
  let A (j : J) := j.toSimpleGraph
  let m (j : J) := max m₀ (hG j).choose
  have hm (j : J) : m₀ ≤ m j ∧ m j < κ ∧
      ∀ K, IsMaximalBlock (A j) K → Cardinal.mk K.support ≤ m j :=
    ⟨le_max_left _ _,max_lt h₀κ (hG j).choose_spec.2.1,
      fun K hK => ((hG j).choose_spec.2.2 K hK).trans (le_max_right _ _)⟩
  let d (j : J) : IU.ValencyUpper.DegreeCode κ := IU.ValencyUpper.DegreeCode.encode κ (m j) (hm j).2.1
  have hd (j : J) : (d j).value = m j := IU.ValencyUpper.DegreeCode.value_encode κ (m j) (hm j).2.1
  let name (j : J) : I := ⟨d j,(hd j).symm ▸ (hm j).1⟩
  have hJ : Cardinal.mk J ≤ κ := (component_size G.val.graph).trans G.val.cardVertsLe
  let idJ : J ↪ κ.ord.ToType := Classical.choice
    ((Cardinal.le_def _ _).mp (hJ.trans_eq (Cardinal.mk_ord_toType κ).symm))
  let addr : J ↪ I × κ.ord.ToType := ⟨fun j => (name j,idJ j),fun _ _ h => idJ.injective (congrArg Prod.snd h)⟩
  have hSz (j : J) : Cardinal.mk j.supp ≤ κ := (Cardinal.mk_subtype_le _).trans G.val.cardVertsLe
  let iso (j : J) := GraphCode.normalIso (A j) (hSz j)
  let guest (j : J) : Guest (sizePalette (d j).value ((by simp : (2 : Cardinal.{u}) ≤ ℵ₀).trans
      (h₀.trans (name j).property))) (d j).value κ := by
    let e := iso j
    refine ⟨⟨GraphCode.ofGraph (A j) (hSz j),?_⟩,?_⟩
    · intro x
      exact (valency_iso e.symm x).trans_lt ((Cardinal.mk_le_of_injective
        ((Embedding.induce j.supp : A j ↪g G.val.graph).mapNeighborSet (e.symm x)).injective).trans_lt
        (G.property (e.symm x).val))
    · apply shape_of_blocks ((by simp : (2 : Cardinal.{u}) ≤ ℵ₀).trans (h₀.trans (name j).property))
      intro K hK
      have he := PacketTheorem.iso_map_max e.symm hK
      change Cardinal.mk K.support ≤ (d j).value
      exact (Cardinal.mk_congr (OpenReceiver.Bank.supportRename K e.symm.toEmbedding.toEmbedding).toEquiv).trans_le
        (((hm j).2.2 _ he).trans_eq (hd j).symm)
  have hChoice (j : J) : MenuEmb (guest j).val.val.graph (H (name j)).val.val.graph (d j).value :=
    (HU (d j).value (h₀.trans (name j).property) (name j).property (d j).value_lt).choose_spec (guest j)
  let f (j : J) : A j ↪g B (addr j) := (hChoice j).choose.comp (iso j).toEmbedding
  let emb := ForestHost.sigmaEmbedding addr f
  have hv (j : J) : PreservesValency (A j) (B (addr j)) (f j) :=
    fun x => (valency_iso (iso j) x).trans ((hChoice j).choose_spec.2.1 ((iso j) x))
  have hD (j : J) : PreservesEDist (A j) (B (addr j)) (f j) :=
    fun x y => ((hChoice j).choose_spec.1 ((iso j) x) ((iso j) y)).trans
      (preservesEDist_of_iso (iso j) _ _)
  exact ⟨E.toEmbedding.comp (emb.comp o.toEmbedding),
    fun x y => (preservesEDist_of_iso E _ _).trans
      ((ForestHost.sigmaEmbedding_isometry addr f hD _ _).trans (preservesEDist_of_iso o _ _)),
    fun x => (valency_iso o x).trans ((ForestHost.sigmaEmbedding_valency addr f hv _).trans
      (valency_iso E _))⟩

#print axioms pool_componentwise_above
end
end IU.Root.BlockIncidence.WholeStar
