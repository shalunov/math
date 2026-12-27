import IU13BRankChain

/-! The union of the coherent finite words is one internal Baire
sequence. Each of its finite restrictions lies on the chosen side
of the ordinal-tree test. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
variable {G : M.obj}

theorem orbit.union (r : orbit M E e u J A) :
    ∃ f, M.Map f M.omega M.omega ∧ ∀ i D s, PairAt M u i D s → M.sub s f := by
  obtain ⟨f,t⟩ := M.relate M.omega M.omega (M.env u)
    (fun a => ∃ i D s, PairAt M (a 2) i D s ∧ M.atPair s (a 0) (a 1))
    (by repeat first | apply def_pairAt | apply ZFCModel.D.some | apply ZFCModel.D.both |
          apply ZFCModel.D.atPair)
  change M.Rel M.omega M.omega f (fun j k => ∃ i D s, PairAt M u i D s ∧ M.atPair s j k) at t
  have a (j) (hj : M.mem j M.omega) : ∃ k, M.mem k M.omega ∧
      (∃ i D s, PairAt M u i D s ∧ M.atPair s j k) ∧
      ∀ l, M.mem l M.omega → (∃ i D s, PairAt M u i D s ∧ M.atPair s j l) → l = k := by
    obtain ⟨D,s,p⟩ := r.paths _ (M.laws.infinity.1.2 _ hj)
    have m := (r.info p).2.2.1
    obtain ⟨hk,h⟩ := m.2 _ ((M.mem_succ j j).mpr (.inr rfl))
    refine ⟨_,hk,⟨_,D,s,p,h⟩,?_⟩
    rintro l _ ⟨i,B,v,q,w⟩
    have n := (r.info q).2.2.1
    rcases r.ordered p q with k|k
    · exact (map_at n w).symm.trans (map_at n (k.2 _ h))
    · exact (map_at m (k.2 _ w)).symm
  refine ⟨f,(t.map a).1,?_⟩
  intro i D s p z hz
  obtain ⟨hi,_,m,_⟩ := r.info p
  obtain ⟨j,hj,rfl⟩ := m.1 _ hz
  exact (t.2 _ _ (M.omega_ord.1 _ hi _ hj) (m.2 _ hj).1).mpr ⟨i,D,s,p,(m.2 _ hj).2⟩

theorem orbit.branch_at (r : orbit M E e u J A) (w : words M F) (m : M.Map d F M.omega)
    (c : family M d E H) (top : ∀ U, M.mem U t ↔ CantorOpen M U)
    (rows : ∀ D, M.mem D G ↔ ∃ i s, PairAt M u i D s) (hx : real M x)
    (cl : Cluster M t H G x) : branch M M.omega d x := by
  obtain ⟨f,hf,l⟩ := r.union
  obtain ⟨_,u⟩ := c.maps
  refine ⟨f,hf,?_⟩
  intro i hi
  obtain ⟨D,s,p⟩ := r.paths _ hi
  obtain ⟨_,sub,k,_,y⟩ := r.info p
  have hs := (w _).mpr ⟨_,hi,k⟩
  obtain ⟨hj,j⟩ := m.2 s hs
  refine ⟨s,_,k,l _ _ _ p,j,?_⟩
  obtain ⟨U,g,q⟩ := cylinder top (M.laws.infinity.1.2 _ hj) x
  obtain ⟨α,a,b⟩ := cl D U ((rows _).mpr ⟨_,_,p⟩) g ((q _).mpr ⟨hx,.self _ _ _⟩)
  have h := sub _ a
  obtain ⟨e,v,z⟩ := y α a
  rw [← map_at u v] at z
  have r' := ((q _).mp ((inv_iff c.reals h).mp b)).2
  exact (r' _ ((M.mem_succ _ _).mpr (.inr rfl))).mpr
    (((c.test α h) _).mpr ⟨s,j,z⟩)

end IU13B.ModelBT.Wadge.Rank
