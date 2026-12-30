import IU13BMountMarked
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

variable {φ α B : M.obj}

/-- Common rank histories can have different powersets. Transfer only
members which really are in the other transitive structure. -/
theorem History.common (s : History M X φ F) (t : History M P φ K)
    (a : M.atPair F φ A) (b : M.atPair K φ B) :
    ∀ x, M.mem x A → M.mem x P → M.mem x B := by
  obtain ⟨U,r⟩ := M.cut (M.succ φ) (push F (push K (M.env P)))
    (fun z => ∃ A B x, M.atPair (z 1) (z 0) A ∧ M.atPair (z 2) (z 0) B ∧
      M.mem x A ∧ M.mem x (z 3) ∧ ¬M.mem x B) (by sets16410)
  change ∀ i, M.mem i U ↔ M.mem i (M.succ φ) ∧
    ∃ A B x, M.atPair F i A ∧ M.atPair K i B ∧ M.mem x A ∧ M.mem x P ∧ ¬M.mem x B at r
  intro x xa xp
  by_contra no
  obtain ⟨i,iu,l⟩ := M.laws.foundation U
    (nonempty_set ((r _).mpr ⟨at_top _ _,_,_,_,a,b,xa,xp,no⟩))
  obtain ⟨hi,C,D,y,c,d,yc,yp,miss⟩ := (r _).mp iu
  obtain ⟨j,ji,L,f,w⟩ := (s.read hi c (s.trans _ (edge_mem s.trans s.book c) _ yc)).mp yc
  have hj := below_top (below_le s.ord hi ji)
  obtain ⟨S,g⟩ := t.exists_at hj
  apply miss
  refine (t.read hi d yp).mpr ⟨j,ji,S,g,fun z zy => ?_⟩
  by_contra bad
  exact l _ ji ((r _).mpr ⟨hj,L,S,z,f,g,w _ zy,t.trans _ yp _ zy,bad⟩)

theorem History.bounds (s : History M P α F) (a : M.atPair F α A)
    (lim : ∀ i, M.mem i α → M.mem (M.succ i) α) : Bounds M A := by
  intro x xa
  have xp := s.trans _ (edge_mem s.trans s.book a) _ xa
  obtain ⟨i,ia,L,l,xl⟩ := (s.read (at_top _ _) a xp).mp xa
  have hi := lim i ia
  obtain ⟨D,d⟩ := s.exists_at (below_top hi)
  exact ⟨D,(s.below (at_top _ _) a hi d).1,
    (s.read (below_top hi) d xp).mpr ⟨_,at_top _ _,L,l,xl⟩,s.transitive (below_top hi) d⟩
end IU13B1.Neeman
