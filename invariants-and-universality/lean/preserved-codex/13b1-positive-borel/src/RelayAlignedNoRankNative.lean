import RelayAlignedAnchorNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

/-- No ordinal ranking of the original positions in the receiving
model. Enumerations need not be available in V or in M for this step. -/
theorem actual_aligned_no_rank {L O J F U A I : V.obj} {π Q : M.obj}
    (e : Inclusion V M) (orig : OriginalTreeDiagram V L O J F)
    (trans : ∀ i j k, V.atPair O i j → V.atPair O j k → V.atPair O i k)
    (lm : V.Map L V.omega U) (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (root : Elementary M (e.j (V.app L V.empty)) Q π)
    (start : V.mem V.empty I) (sub : V.sub I V.omega)
    (play : NominalOldPlay e L O J I π Q) :
    ¬ CopyPositionRank M (e.j L) (e.j O) (e.j J) π Q := by
  have tree := actual_inclusion_original_tree e orig lm trans
  have tr i j k (ij : M.atPair (e.j O) i j) (jk : M.atPair (e.j O) j k) : M.atPair (e.j O) i k := by
    obtain ⟨a,b,rfl,rfl,ab⟩ := actual_inclusion_graph_entry e ij
    obtain ⟨b',c,be,rfl,bc⟩ := actual_inclusion_graph_entry e jk
    obtain rfl := e.inj _ _ be
    exact (e.graph _ _ _).mpr (trans _ _ _ ab bc)
  have ml : M.Map (e.j L) M.omega (e.j U) := e.natural ▸ lift_map e lm
  have bound i (iw : M.mem i M.omega) : M.sub (M.app (e.j L) i) (e.j A) := by
    obtain ⟨a,aw,rfl⟩ := actual_inclusion_nat e iw
    rw [lift_app e lm aw]
    exact sub_image e (bd _ aw)
  have rt : Elementary M (M.app (e.j L) M.empty) Q π := by
    rw [← e.zero,lift_app e lm V.laws.infinity.1.1]
    exact root
  obtain ⟨D,C,_,b⟩ := actual_elementary_copy_positions (π := π) (Q := Q) tree ml bound
  obtain ⟨W,prod⟩ := M.cartesian (e.j I) C
  apply actual_copy_stock_excludes_position_rank (W := W) tree rt tr
  constructor
  · exact (prod _).mpr ⟨_,_,e.zero ▸ (e.mem _ _).mpr start,b _ _ (actual_copy_start tree rt),rfl⟩
  intro i c ic pos
  obtain ⟨u,d,ui,_,eq⟩ := (prod _).mp ic
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  obtain ⟨i₀,ii,rfl⟩ := (e.members _ _).mp ui
  obtain ⟨j,f,ji,ij,ff,step⟩ := play _ ii _ pos
  have iw := sub _ ii
  have jw := sub _ ji
  have fe := orig.admissible _ _ _ iw jw (.inr ij) ff
  have cm := pos.2.2.1.1
  rw [lift_app e lm iw] at cm
  obtain ⟨k,ke,sq⟩ := actual_aligned_anchor e (orig.ranks _ iw) (orig.ranks _ jw) fe.1 cm step
  rw [← lift_app e lm jw] at ke
  rw [← lift_app e lm iw] at sq
  have jw' : M.mem (e.j j) M.omega := e.natural ▸ (e.mem _ _).mpr jw
  have ij' := (e.graph _ _ _).mpr ij
  have ff' : StageArrow M (e.j J) (e.j i₀) (e.j j) (e.j f) := by
    obtain ⟨w,rfl,g⟩ := ff
    exact ⟨_,e.ordered _ _,(e.graph _ _ _).mpr g⟩
  have pos' := actual_copy_next tree tr pos jw' ij' ff' ke sq
  exact ⟨_,_,_,(prod _).mpr ⟨_,_,(e.mem _ _).mpr ji,b _ _ pos',rfl⟩,jw',ij',ff',ke,sq⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
