module
public import MenuNormalizationExact
public import BlockUnfoldingExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.ForestMenus
open OrdinaryBlocks MenuNormalization CountablePackets
noncomputable section
variable {V W : Type u}

def bridgePalette : Palette.{u} where
  allowed V _ := Cardinal.mk V ≤ 2
  invariant e := (Cardinal.mk_congr e.toEquiv) ▸ Iff.rfl
  bridges := fun _ h => h

theorem pair_size {x y : V} (h : x ≠ y) : Cardinal.mk ({x,y} : Set V) = 2 := by
  rw [Cardinal.mk_insert (by simpa using h),Cardinal.mk_singleton,one_add_one_eq_two]

theorem support_pair {K : SimpleGraph V} {x y : V} (h : K.Adj x y)
    (hN : Cardinal.mk K.support ≤ 2) : K.support = {x,y} := by
  have hS : ({x,y} : Set V) ⊆ K.support := by
    rintro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact h.left_mem_support
    · exact (Set.mem_singleton_iff.mp hz).symm ▸ h.right_mem_support
  have hC : Cardinal.mk K.support = 2 :=
    hN.antisymm ((pair_size h.ne).symm.trans_le (Cardinal.mk_le_mk_of_subset hS))
  let x₀ : K.support := ⟨x,h.left_mem_support⟩
  let y₀ : K.support := ⟨y,h.right_mem_support⟩
  have hXY : y₀ ≠ x₀ := fun hh => h.ne ((congrArg Subtype.val hh).symm)
  obtain ⟨z,hz,hOnly⟩ := (Cardinal.mk_eq_two_iff' x₀).mp hC
  have hy := hOnly y₀ hXY
  apply le_antisymm ?_ hS
  intro w hw
  let w₀ : K.support := ⟨w,hw⟩
  by_cases he : w₀ = x₀
  · exact Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val he))
  · exact Set.mem_insert_iff.mpr (Or.inr ((Set.mem_singleton_iff).mpr
      (congrArg Subtype.val ((hOnly w₀ he).trans hy.symm))))

theorem edges_same {K : SimpleGraph V} {x y u v : V} (h : K.Adj x y) (h' : K.Adj u v)
    (hN : Cardinal.mk K.support ≤ 2) : s(u,v) = s(x,y) := by
  have hs := support_pair h hN
  have hu := Set.mem_insert_iff.mp (hs ▸ h'.left_mem_support)
  have hv := Set.mem_insert_iff.mp (hs ▸ h'.right_mem_support)
  rcases hu with rfl|hu
  · rcases hv with rfl|hv
    · exact (h'.ne rfl).elim
    · rw [Set.mem_singleton_iff.mp hv]
  · have he := Set.mem_singleton_iff.mp hu
    subst u
    rcases hv with rfl|hv
    · exact Sym2.eq_swap
    · exact (h'.ne ((Set.mem_singleton_iff.mp hv).symm)).elim

theorem forest_piece_small {G : SimpleGraph V} (hF : CycleFree G) (b : Tag G) :
    Cardinal.mk (piece G b).support ≤ 2 := by
  obtain ⟨e,rfl⟩ := tag_representative G b
  have hB : G.IsBridge e.val := (SimpleGraph.isBridge_iff_forall_cycle_notMem e.property).mpr
    (fun _ p hp => (hF p hp).elim)
  change Cardinal.mk ((system G).members (tag G e)) ≤ 2
  rw [bridge_members_eq_endpoints G e hB]
  generalize e.val = a
  induction a using Sym2.inductionOn with
  | hf u v =>
    have he : {x | x ∈ s(u,v)} = ({u,v} : Set V) := by ext x; simp [Sym2.mem_iff]
    rw [he]
    exact Cardinal.mk_insert_le.trans (by rw [Cardinal.mk_singleton,one_add_one_eq_two])

theorem forest_nonsep_small {G K : SimpleGraph V} (hF : CycleFree G) (hKG : K ≤ G)
    (hK : Nonseparable K) : Cardinal.mk K.support ≤ 2 := by
  obtain ⟨x,y,he⟩ := hK.hasEdge
  have hp := nonseparable_le_piece G hKG hK he
  exact (Cardinal.mk_le_mk_of_subset (support_mono hp)).trans (forest_piece_small hF _)

theorem forests_shape {G : SimpleGraph V} : Shape G bridgePalette 2 ↔ CycleFree G := by
  constructor
  · intro h
    have allBridge : ∀ x y, G.Adj x y → G.IsBridge s(x,y) := by
      intro x y he
      let e : G.edgeSet := ⟨s(x,y),he⟩
      let t := tag G e
      have hS : Cardinal.mk (piece G t).support ≤ 2 := (h _ (piece_maximal G t)).2.1 (by simp)
      apply (bridge_iff_singleton_tag G e).mpr
      intro f hf
      rcases f with ⟨p,hp⟩
      induction p using Sym2.inductionOn with
      | hf u v =>
        apply Subtype.ext
        have hE : (piece G t).Adj x y := ⟨he,rfl⟩
        have hF : (piece G t).Adj u v := ⟨G.mem_edgeSet.mp hp,hf.symm⟩
        exact edges_same hE hF hS
    intro x p hp
    obtain ⟨e,he⟩ := p.edges.exists_mem_of_ne_nil (by simp [hp.not_nil])
    have hIn := p.edges_subset_edgeSet he
    induction e using Sym2.inductionOn with
    | hf a b => exact (allBridge a b (G.mem_edgeSet.mp hIn)).notMem_edges_of_isCycle hp he
  · intro h K hK
    have hs := forest_nonsep_small h hK.1 hK.2.1
    refine ⟨hs,fun _ => hs,fun x _ => ⟨hs.trans (le_max_left _ _),?_⟩⟩
    have hv : valency K x ≤ 2 := (Cardinal.mk_le_mk_of_subset
      (fun _ (hy : K.Adj _ _) => hy.right_mem_support)).trans hs
    exact fun hd => hv.trans_lt hd

theorem maximal_in_forest {G K : SimpleGraph V} (hF : CycleFree G) (hKG : K ≤ G) (hK : Nonseparable K) :
    IsMaximalBlock G K := by
  refine ⟨hKG,hK,?_⟩
  intro L hLG hKL hL
  obtain ⟨x,y,hxy⟩ := hK.hasEdge
  have hs := support_pair (hKL hxy) (forest_nonsep_small hF hLG hL)
  intro u v huv
  have hu := Set.mem_insert_iff.mp (hs ▸ huv.left_mem_support)
  have hv := Set.mem_insert_iff.mp (hs ▸ huv.right_mem_support)
  rcases hu with rfl|hu
  · rcases hv with rfl|hv
    · exact (huv.ne rfl).elim
    · rw [Set.mem_singleton_iff.mp hv]
      exact hxy
  · have he := Set.mem_singleton_iff.mp hu
    subst u
    rcases hv with rfl|hv
    · exact hxy.symm
    · exact (huv.ne ((Set.mem_singleton_iff.mp hv).symm)).elim

theorem forests_embedding {G : SimpleGraph V} {H : SimpleGraph W} (hH : CycleFree H) :
    MenuEmb G H 2 ↔
      ∃ f : G ↪g H, PreservesValency G H f ∧ PreservesEDist G H f := by
  constructor
  · rintro ⟨f,hI,hD,_,_⟩
    exact ⟨f,hD,hI⟩
  · rintro ⟨f,hD,hI⟩
    refine ⟨f,hI,hD,?_,?_⟩
    · intro x hx
      let _ : Finite (G.neighborSet x) :=
        Cardinal.lt_aleph0_iff_finite.mp (hx.trans_lt (by simp))
      exact fillsStar_of_finite G H f.toHom f.injective hD x
    · intro K hK
      apply maximal_in_forest hH ?_ (InternalSparse.SplitCompletion.nonseparable_map _ hK.2.1)
      intro x y h
      obtain ⟨a,b,hh,rfl,rfl⟩ := (map_adj f.toEmbedding _ _ _).mp h
      exact f.toHom.map_adj (hK.1 hh)

theorem forest_menu_cover (κ q : Cardinal.{u}) :
    ForestHost.ForestCover κ q ↔ MenuInternalCover bridgePalette 2 κ q := by
  let g (F : ForestHost.ForestCode κ) : Guest bridgePalette 2 κ :=
    ⟨F.val,(forests_shape).mpr F.property⟩
  let f (G : Guest bridgePalette 2 κ) : ForestHost.ForestCode κ :=
    ⟨G.val,(forests_shape).mp G.property⟩
  constructor
  · intro h
    exact cofinalAt_of_coding f g (fun G F h => (forests_embedding F.property).mpr h) q h
  · intro h
    exact cofinalAt_of_coding g f (fun G F h => (forests_embedding (forests_shape.mp F.property)).mp h) q h

#print axioms forest_menu_cover
end
end IU.Root.BlockIncidence.ForestMenus
