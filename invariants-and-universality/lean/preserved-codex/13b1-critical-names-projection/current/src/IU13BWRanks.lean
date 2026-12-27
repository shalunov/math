import IU13BWTransfer

/-! Arbitrary ground parameters enter the cumulative hierarchy, by
internal Collection and Foundation, with no external rank induction. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.CohenRealization Emb.Hierarchy
variable {M : ZFCModel.{0}} {a b x θ H V : M.obj}

theorem ord_cases (u : M.Ordinal a) (v : M.Ordinal b) :
    a = b ∨ M.mem a b ∨ M.mem b a := by
  rcases ord_compare u v with l|l
  · rcases ord_compare v u with q|q
    · exact .inl (M.laws.ext a b fun z => ⟨q z,l z⟩)
    · exact .inr (.inr q)
  · exact .inr (.inl l)

theorem sup_ord (t : ∀ z, M.mem z x → M.Ordinal z) : M.Ordinal (M.sUnion x) := by
  have individual (y) (hy : M.mem y (M.sUnion x)) : M.Ordinal y := by
    obtain ⟨a,u,v⟩ := (M.laws.union_spec _ _).mp hy
    exact ord_mem (t _ u) v
  refine ⟨?_,fun y hy => (individual y hy).1,fun _ _ h k =>
    ord_cases (individual _ h) (individual _ k)⟩
  intro y hy z hz
  obtain ⟨a,u,v⟩ := (M.laws.union_spec _ _).mp hy
  exact (M.laws.union_spec _ _).mpr ⟨a,u,(t _ u).1 _ v _ hz⟩

def InRank (M : ZFCModel.{0}) (x a : M.obj) :=
  M.Ordinal a ∧ ∃ Y, Last M a Y ∧ M.mem x Y

theorem dInRank (M : ZFCModel.{0}) (i j : Nat) :
    M.D (fun s => InRank M (s i) (s j)) := by
  unfold InRank
  apply D.both (dRankOrdinal M j)
  apply D.some
  exact (dLast M (j+1) 0).both (D.atom M (i+1) 0)

theorem InRank.upper (l : InRank M x a) (o : M.Ordinal θ)
    (h : levels M θ H) (s : M.sub a θ) : M.mem x (M.app H θ) := by
  obtain ⟨q,_,y,m⟩ := l
  obtain ⟨V,v,rfl⟩ := (last_iff q).mp y
  obtain ⟨b,ba,t⟩ := (v.2 _ (at_top _ _) _).mp m
  refine (h.2 _ (at_top _ _) _).mpr ⟨_,s _ ba,?_⟩
  have l : M.mem a (M.succ θ) := by
    rcases ord_cases q o with z|z|z
    · exact z.symm ▸ at_top M _
    · exact below_top z
    · exact (not_self _ _ (s _ z)).elim
  rwa [h.agree v o l (below_top ba)]

theorem rank_step (hyp : ∀ y, M.mem y x → ∃ a, InRank M y a) : ∃ a, InRank M x a := by
  have d : InternallyCodedRelation M (fun _ => InRank M) := fun _ i j => dInRank M i j
  obtain ⟨W,p⟩ := ground_internal_witness_bound (ground_transitive_cover M) d (M.env x) x
  obtain ⟨D',r⟩ := M.cut W (M.env x) _ (dRankOrdinal M 0)
  change ∀ y, M.mem y D' ↔ M.mem y W ∧ M.Ordinal y at r
  have o := sup_ord (M := M) (x := D') (fun y m => ((r y).mp m).2)
  obtain ⟨H,h⟩ := levels.exists_of_ordinal o
  obtain ⟨K,k⟩ := levels.exists_of_ordinal (next_ordinal o)
  refine ⟨_,next_ordinal o,_,(last_iff (next_ordinal o)).mpr ⟨K,k,rfl⟩,
    (k.2 _ (at_top _ _) _).mpr ⟨_,at_top _ _,?_⟩⟩
  rw [k.agree h (next_ordinal o) (below_top (at_top _ _)) (at_top _ _)]
  intro y hy
  obtain ⟨a,ha,t⟩ := p _ hy (hyp _ hy)
  exact InRank.upper t o h (fun z hz =>
    (M.laws.union_spec _ _).mpr ⟨a,(r _).mpr ⟨ha,t.1⟩,hz⟩)

theorem rank_total (M : ZFCModel.{0}) (x : M.obj) : ∃ a, InRank M x a := by
  obtain ⟨T,t,m⟩ := ground_transitive_cover M x
  have d : M.D (fun s => ¬∃ a, InRank M (s 0) a) := by
    apply D.neg
    apply D.some
    exact dInRank M 1 0
  obtain ⟨Q,q⟩ := M.cut T (M.env x) _ d
  change ∀ y, M.mem y Q ↔ M.mem y T ∧ ¬∃ a, InRank M y a at q
  apply Classical.byContradiction
  intro n
  obtain ⟨y,r,w⟩ := M.laws.foundation Q (nonempty_set ((q _).mpr ⟨m,n⟩))
  obtain ⟨hy,u⟩ := (q _).mp r
  exact u (rank_step fun z hz => Classical.byContradiction fun b =>
    w z hz ((q _).mpr ⟨t _ hy _ hz,b⟩))

end IU13B1.Large
