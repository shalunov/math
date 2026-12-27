import IU13BRankOrbit

/-! The descending family meets each cover in the prescribed book.
All interpolation through the chain uses induction over internal ω. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace orbit
variable (r : orbit M E e u J A)
include r

theorem unique (h : PairAt M u i D s) (k : PairAt M u i C v) : D = C ∧ s = v := by
  obtain ⟨z,p,a⟩ := h
  obtain ⟨y,q,b⟩ := k
  have eq := (map_at r.graph p).symm.trans (map_at r.graph q)
  subst y
  exact (rows_unique a b).2

theorem info (h : PairAt M u i D s) :
    M.mem i M.omega ∧ M.sub D M.omegaOne ∧ M.Map s i M.omega ∧ rich M M.omegaOne E D s ∧
      ∀ α, M.mem α D → realizes M E s α := by
  obtain ⟨z,p,a⟩ := h
  obtain ⟨_,_,_,b,k⟩ := (r.rows z).mp (pair_domain r.graph p).2
  obtain ⟨rfl,rfl,rfl⟩ := rows_unique a b
  exact k

theorem advance_of (h : PairAt M u i D s) :
    ∃ B v C V, PairAt M u (M.succ i) B v ∧ M.sub B D ∧ M.sub s v ∧
      M.atPair e i C ∧ M.mem V C ∧ M.sub B V := by
  have hi := (r.info h).1
  obtain ⟨z,p,a⟩ := h
  obtain ⟨_,_,_,j,B,v,C,V,g,k,f,l,t,m,w,q⟩ := r.next _ hi
  rw [map_at r.graph p] at g
  obtain ⟨rfl,rfl,rfl⟩ := rows_unique a g
  subst j
  exact ⟨B,v,C,V,⟨_,(r.graph.2 _ (M.laws.infinity.1.2 _ hi)).2,k⟩,l,t,m,w,q⟩

theorem paths : ∀ i, M.mem i M.omega → ∃ D s, PairAt M u i D s := by
  refine M.induct (M.env u) (fun a => ∃ D s, PairAt M (a 1) (a 0) D s)
    (by apply ZFCModel.D.some; apply ZFCModel.D.some; apply def_pairAt)
    ⟨_,_,r.start⟩ ?_
  rintro i _ ⟨D,s,p⟩
  change PairAt M u i D s at p
  obtain ⟨B,v,_,_,h,_⟩ := r.advance_of p
  exact ⟨B,v,h⟩

theorem successive : ∀ j, M.mem j M.omega → ∀ i D s B v, M.mem i j →
    PairAt M u i D s → PairAt M u j B v → M.sub B D ∧ M.sub s v := by
  refine M.induct (M.env u) (fun a => ∀ i D s B v, M.mem i (a 0) →
    PairAt M (a 1) i D s → PairAt M (a 1) (a 0) B v → M.sub B D ∧ M.sub s v)
    (by repeat first | apply def_pairAt | apply ZFCModel.D.sub | apply ZFCModel.D.every |
          apply ZFCModel.D.atom | apply ZFCModel.D.imp | apply ZFCModel.D.both) ?_ ?_
  · exact fun i _ _ _ _ hi => (M.laws.empty_spec i hi).elim
  · intro j hj ih i D s B v h p q
    change PairAt M u i D s at p
    change PairAt M u (M.succ j) B v at q
    obtain ⟨C,g,m⟩ := r.paths _ hj
    obtain ⟨_,_,_,_,k,l,t,_⟩ := r.advance_of m
    obtain ⟨rfl,rfl⟩ := r.unique q k
    rcases (M.mem_succ _ _).mp h with z|rfl
    · obtain ⟨d,e⟩ := ih i D s C g z p m
      exact ⟨fun _ y => d _ (l _ y),fun _ y => t _ (e _ y)⟩
    · obtain ⟨rfl,rfl⟩ := r.unique p m
      exact ⟨l,t⟩

theorem ordered (p : PairAt M u i D s) (q : PairAt M u j B v) :
    (M.sub B D ∧ M.sub s v) ∨ (M.sub D B ∧ M.sub v s) := by
  have a := (r.info p).1
  have b := (r.info q).1
  rcases M.omega_ord.2.2 _ _ a b with h|h|h
  · subst i
    obtain ⟨rfl,rfl⟩ := r.unique p q
    exact .inl ⟨fun _ w => w,fun _ w => w⟩
  · exact .inl (r.successive _ b _ _ _ _ _ h p q)
  · exact .inr (r.successive _ a _ _ _ _ _ h q p)

theorem nonempty (p : PairAt M u i D s) : ∃ α, M.mem α D := by
  obtain ⟨α,h,_⟩ := (r.info p).2.2.2.1 _ M.laws.omegaOne_spec.2.1
  exact ⟨α,h⟩

theorem chain (m : M.Map e M.omega K) (o : M.Onto e M.omega K) :
    ∃ G, Linked M M.omegaOne G ∧ Hits M K G ∧ M.mem A G ∧
      ∀ D, M.mem D G ↔ ∃ i s, PairAt M u i D s := by
  obtain ⟨G,l⟩ := M.cut (M.power M.omegaOne) (M.env u)
    (fun a => ∃ i s, PairAt M (a 1) i (a 0) s)
    (by apply ZFCModel.D.some; apply ZFCModel.D.some; apply def_pairAt)
  have eq (D) : M.mem D G ↔ ∃ i s, PairAt M u i D s :=
    ⟨fun h => ((l D).mp h).2,fun ⟨i,s,h⟩ =>
      (l D).mpr ⟨(M.laws.power_spec _ _).mpr (r.info h).2.1,i,s,h⟩⟩
  have start := (eq _).mpr ⟨_,_,r.start⟩
  refine ⟨G,⟨⟨_,start⟩,fun _ h => (M.laws.power_spec _ _).mp ((l _).mp h).1,?_⟩,
    ?_,start,eq⟩
  · intro D B d b
    obtain ⟨_,_,p⟩ := (eq _).mp d
    obtain ⟨_,_,q⟩ := (eq _).mp b
    rcases r.ordered p q with h|h
    · obtain ⟨α,w⟩ := r.nonempty q
      exact ⟨α,h.1 _ w,w⟩
    · obtain ⟨α,w⟩ := r.nonempty p
      exact ⟨α,w,h.1 _ w⟩
  · intro C h
    obtain ⟨n,hn,rfl⟩ := o C h
    obtain ⟨D,s,p⟩ := r.paths _ hn
    obtain ⟨B,v,_,V,q,_,_,a,k,w⟩ := r.advance_of p
    rw [← map_at m a] at k
    exact ⟨B,V,(eq _).mpr ⟨_,_,q⟩,k,w⟩

end orbit
end IU13B.ModelBT.Wadge.Rank
