import IU13BNativeRule5QuotientCodes

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Labels
variable {V : ZFCModel.{0}}

private def PrefixLabels (V : ZFCModel.{0}) (X τ W I : V.obj) :=
  ∀ i, V.mem i X → V.mem i τ → ∀ L, V.mem L X → DeriveEdge V X W i L →
    ∀ x, V.mem x X → V.mem x L → ∃ a, V.mem a X ∧ V.mem a τ ∧ DeriveEdge V X I x a ∧
      ∀ b, V.mem b X → V.mem b a → ∃ y, V.mem y X ∧ V.mem y L ∧ DeriveEdge V X I y b

private theorem prefix_adm (V : ZFCModel.{0}) :
    Emb.Adm V (fun X q => PrefixLabels V X (q 0) (q 1) (q 2)) := by
  have ib := derive_edge_adm V 2 8 7 (by decide) (by decide) (by decide)
  have earlier := ((Emb.member V 7 6).imp (((Emb.member V 8 4).and ib).some 8)).all 7
  have xa := derive_edge_adm V 2 5 6 (by decide) (by decide) (by decide)
  have point := ((Emb.member V 5 4).imp (((Emb.member V 6 0).and (xa.and earlier)).some 6)).all 5
  have atL := derive_edge_adm V 1 3 4 (by decide) (by decide) (by decide)
  exact ((Emb.member V 3 0).imp ((atL.imp point).all 4)).all 3

theorem transfer_labels {τ W I X Y j : V.obj}
    (w : levels V τ W)
    (labels : ∀ i, V.mem i τ → ∀ x, V.mem x (V.app W i) →
      ∃ a, V.mem a τ ∧ V.atPair I x a ∧
        ∀ b, V.mem b a → ∃ y, V.mem y (V.app W i) ∧ V.atPair I y b)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (kx : V.mem τ X) (wx : V.mem W X) (ix : V.mem I X) :
    ∀ i, V.mem i (V.app j τ) → ∀ L, V.atPair (V.app j W) i L →
      ∀ x, V.mem x L → ∃ a, V.mem a (V.app j τ) ∧ V.atPair (V.app j I) x a ∧
        ∀ b, V.mem b a → ∃ y, V.mem y L ∧ V.atPair (V.app j I) y b := by
  obtain ⟨_,wm⟩ := w.1
  have src : PrefixLabels V X τ W I := by
    intro i iX ik L lX il x xX xl
    have hit := (derive_edge_iff tx wx iX lX).mp il
    have row := labels _ ik
    rw [map_at wm hit] at row
    obtain ⟨a,ak,xa,earlier⟩ := row x xl
    have ax := tx _ kx _ ak
    refine ⟨a,ax,ak,(derive_edge_iff tx ix xX ax).mpr xa,?_⟩
    intro b bx ba
    obtain ⟨y,yl,yb⟩ := earlier _ ba
    have yx := tx _ lX _ yl
    exact ⟨y,yx,yl,(derive_edge_iff tx ix yx bx).mpr yb⟩
  have tgt := (e.transfer3 (prefix_adm V) kx wx ix).mp src
  intro i ik L il x xl
  have iy := ty _ (e.1.2 _ kx).1 _ ik
  have ly := Unary.edge_mem ty (e.1.2 _ wx).1 il
  have xy := ty _ ly _ xl
  obtain ⟨a,ay,ak,xa,earlier⟩ := tgt i iy ik L ly
    ((derive_edge_iff ty (e.1.2 _ wx).1 iy ly).mpr il) x xy xl
  refine ⟨_,ak,(derive_edge_iff ty (e.1.2 _ ix).1 xy ay).mp xa,?_⟩
  intro b ba
  have by' := ty _ ay _ ba
  obtain ⟨y,yy,yl,yb⟩ := earlier _ by' ba
  exact ⟨_,yl,(derive_edge_iff ty (e.1.2 _ ix).1 yy by').mp yb⟩

theorem transfer_reverse {I f X Y j : V.obj}
    (rev : ∀ x a, V.atPair I x a → V.atPair f a x)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (ix : V.mem I X) (fx : V.mem f X) :
    ∀ x a, V.mem x Y → V.mem a Y → V.atPair (V.app j I) x a → V.atPair (V.app j f) a x := by
  have p := derive_edge_adm V 0 3 4 (by decide) (by decide) (by decide)
  have q := derive_edge_adm V 1 4 3 (by decide) (by decide) (by decide)
  have adm : Emb.Adm V (fun S u => ∀ x, V.mem x S → ∀ a, V.mem a S →
      DeriveEdge V S (u 0) x a → DeriveEdge V S (u 1) a x) := (((p.imp q).all 4).all 3)
  have target := (e.transfer3 adm ix fx fx).mp (fun x xx a ax edge =>
    (derive_edge_iff tx fx ax xx).mpr (rev _ _ ((derive_edge_iff tx ix xx ax).mp edge)))
  intro x a xy ay edge
  exact (derive_edge_iff ty (e.1.2 _ fx).1 ay xy).mp
    (target x xy a ay ((derive_edge_iff ty (e.1.2 _ ix).1 xy ay).mpr edge))

/-- Only relative ordinal trichotomy and transitivity are needed.
This is the ordinal transfer argument of IU13BEmbOrdinals. -/
theorem image_ordinal {M : ZFCModel.{0}} {X N j δ : M.obj} (e : Elementary M X N j) (tn : M.isTrans N)
    (m : M.mem δ X) (o : M.Ordinal δ) : M.Ordinal (M.app j δ) := by
  have lift := tn _ (e.1.2 _ m).1
  refine ⟨e.map_trans tn m o.1,?_,?_⟩
  · have p := e.transfer3 (((((Emb.member M 1 0).and
      ((Emb.member M 2 1).and (Emb.member M 3 2))).imp
      (Emb.member M 3 1)).all 3 |>.all 2) |>.all 1) m m m
    have q : ∀ a, M.mem a N → ∀ b, M.mem b N → ∀ c, M.mem c N →
        M.mem a (M.app j δ) ∧ M.mem b a ∧ M.mem c b → M.mem c a :=
      p.mp (fun a _ b _ c _ h => o.2.1 _ h.1 _ h.2.1 _ h.2.2)
    intro a ha b hb c hc
    have ma := lift _ ha
    have mb := tn _ ma _ hb
    exact q _ ma _ mb _ (tn _ mb _ hc) ⟨ha,hb,hc⟩
  · have p := e.transfer3 ((((Emb.member M 1 0).and (Emb.member M 2 0)).imp
      ((Emb.equal M 1 2).or ((Emb.member M 1 2).or (Emb.member M 2 1)))).all 2 |>.all 1) m m m
    have q : ∀ a, M.mem a N → ∀ b, M.mem b N →
        M.mem a (M.app j δ) ∧ M.mem b (M.app j δ) → a = b ∨ M.mem a b ∨ M.mem b a :=
      p.mp (fun a _ b _ h => o.2.2 a b h.1 h.2)
    exact fun _ _ ha hb => q _ (lift _ ha) _ (lift _ hb) ⟨ha,hb⟩

/-- The labels used at any single stage below α cannot run past α,
since an internal injection of α into that stage would result. -/
theorem label_small {α W a i J S T : V.obj}
    (ha : Inaccessible V α) (wa : levels V α W) (ia : V.mem i α)
    (ot : V.Ordinal T) (at' : V.mem a T) (jump : V.mem α T)
    (jm : V.Map J S T)
    (earlier : ∀ b, V.mem b a → ∃ y, V.mem y (V.app W i) ∧ V.atPair J y b) :
    V.mem a α := by
  apply Classical.byContradiction
  intro no
  have sub : V.sub α a := by
    rcases ot.2.2 _ _ jump at' with eq|lt|gt
    · rw [eq]
      exact fun _ h => h
    · exact ot.2.1 _ at' _ lt
    · exact (no gt).elim
  obtain ⟨r,rel⟩ := V.relate α (V.app W i) (V.env J)
    (fun q => V.atPair (q 2) (q 1) (q 0)) (by sets16410)
  change V.Rel α (V.app W i) r (fun b y => V.atPair J y b) at rel
  have big := disjoint_codes rel (fun _ h => earlier _ (sub _ h))
    (fun _ _ _ _ _ _ p q => (map_at jm p).symm.trans (map_at jm q))
  obtain ⟨b,ba,small⟩ := inaccessible_rank_stages_small ha wa ia
  exact smaller ha.1 ba (trans big small)

end IU13B1.RankClock.Rule5.Labels
