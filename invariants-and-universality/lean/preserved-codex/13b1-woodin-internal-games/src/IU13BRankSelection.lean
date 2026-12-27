import IU13BRankLabels

/-! Order the representatives of distinct abscissas by their selected
ordinal ranks. Enumerate an initial segment of length omega-one in
this order, in M. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace Height
variable {G O Q r l p z : M.obj}

theorem initial_segment (w : M.WellOrder D R) (large : ¬M.AtMost D M.omega) :
    ∃ f, M.Map f M.omegaOne D ∧ M.InjOn f M.omegaOne ∧
      ∀ α β, M.mem β M.omegaOne → M.mem α β → M.atPair R (M.app f α) (M.app f β) := by
  obtain ⟨A,g,l,k⟩ := largest_labels w (first M).1.1
  obtain ⟨f,m,i,_,p⟩ := inverse l.2.1 (l.inj w) (full_labels w large l k)
  refine ⟨f,⟨m.1,fun β b => ⟨l.1 _ (m.2 _ b).1,(m.2 _ b).2⟩⟩,i,?_⟩
  intro α β hb ab
  obtain ⟨x,hx,rfl⟩ := full_labels w large l k _ hb
  obtain ⟨y,h,k⟩ := (l.2.2 _ _ (l.2.1.2 _ hx).2).2 _ ab
  rw [← map_at l.2.1 k,p _ (pair_domain l.2.1 k).1,p _ hx]
  exact h

theorem by_ordinal (m : M.Map j D M.omegaOne) (inj : M.InjOn j D) :
    ∃ R, M.WellOrder D R ∧ ∀ x y, M.atPair R x y → M.mem (M.app j x) (M.app j y) := by
  obtain ⟨R,q⟩ := M.relate D D (M.env j)
    (fun s => ∃ a b, M.atPair (s 2) (s 0) a ∧ M.atPair (s 2) (s 1) b ∧ M.mem a b)
    (by int16410)
  change M.Rel D D R (fun x y => ∃ a b, M.atPair j x a ∧ M.atPair j y b ∧ M.mem a b) at q
  have r (x y) (k : M.atPair R x y) : M.mem (M.app j x) (M.app j y) := by
    obtain ⟨_,_,u,v,e⟩ := q.1 _ k
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    obtain ⟨_,_,a,b,f⟩ := (q.2 _ _ u v).mp k
    rwa [map_at m a,map_at m b]
  refine ⟨R,⟨?_,fun _ _ h => not_self M _ (r _ _ h),?_⟩,r⟩
  · intro x y hx hy
    obtain ⟨a,b⟩ := m.2 _ hx
    obtain ⟨c,d⟩ := m.2 _ hy
    rcases (first M).1.1.2.2 _ _ a c with h|h|h
    · exact .inl (inj _ _ hx hy h)
    · exact .inr (.inl ((q.2 _ _ hx hy).mpr ⟨_,_,b,d,h⟩))
    · exact .inr (.inr ((q.2 _ _ hy hx).mpr ⟨_,_,d,b,h⟩))
  · rintro A sub ⟨x,hx⟩
    obtain ⟨T,t⟩ := M.cut M.omegaOne (push A (M.env j))
      (fun s => ∃ y, M.mem y (s 1) ∧ M.atPair (s 2) y (s 0)) (by int16410)
    change ∀ α, M.mem α T ↔ M.mem α M.omegaOne ∧ ∃ y, M.mem y A ∧ M.atPair j y α at t
    have i (y) (hy : M.mem y A) : M.mem (M.app j y) T :=
      (t _).mpr ⟨(m.2 _ (sub _ hy)).1,y,hy,(m.2 _ (sub _ hy)).2⟩
    obtain ⟨α,a,l⟩ := M.laws.foundation _ (nonempty_set (i _ hx))
    obtain ⟨_,y,b,u⟩ := (t _).mp a
    rw [← map_at m u] at l
    exact ⟨_,b,fun z hz e => l _ (r _ _ e) (i _ hz)⟩

def increasing (M : ZFCModel.{u}) (g : M.obj) :=
  M.Map g M.omegaOne M.omegaOne ∧
  ∀ α β, M.mem β M.omegaOne → M.mem α β → M.mem (M.app g α) (M.app g β)

theorem distinct_subsequence (m : M.Map f M.omegaOne X) (k : fibers M X f) :
    ∃ g, increasing M g ∧ ∀ α β, M.mem α M.omegaOne → M.mem β M.omegaOne →
      M.app f (M.app g α) = M.app f (M.app g β) → α = β := by
  obtain ⟨D,j,_,e,p,inj,q⟩ := range_size m k
  obtain ⟨R,r,h⟩ := by_ordinal p inj
  obtain ⟨z,w,u,v⟩ := initial_segment r (fun h => uncountable M (trans (sym_bound e) h))
  obtain ⟨g,b,y⟩ := compose_map w p
  refine ⟨g,⟨b,?_⟩,?_⟩
  · intro α β a t
    rw [y _ ((first M).1.1.1 _ a _ t),y _ a]
    exact h _ _ (v _ _ a t)
  · intro α β a b e
    rw [y _ a,y _ b,q _ (w.2 _ a).1,q _ (w.2 _ b).1] at e
    exact u _ _ a b e

theorem increasing.lower (k : increasing M g) (hα : M.mem α M.omegaOne) :
    α = M.app g α ∨ M.mem α (M.app g α) := by
  obtain ⟨D,p⟩ := M.cut M.omegaOne (M.env g)
    (fun u => ∃ j, M.atPair (u 1) (u 0) j ∧ M.mem j (u 0)) (by int16410)
  change ∀ i, M.mem i D ↔ M.mem i M.omegaOne ∧ ∃ j, M.atPair g i j ∧ M.mem j i at p
  rcases (first M).1.1.2.2 _ _ hα (k.1.2 _ hα).1 with t|t|t
  · exact .inl t
  · exact .inr t
  · have bad := (p _).mpr ⟨hα,_,(k.1.2 _ hα).2,t⟩
    obtain ⟨i,hi,l⟩ := M.laws.foundation _ (nonempty_set bad)
    obtain ⟨a,j,r,b⟩ := (p _).mp hi
    have u := k.2 _ _ a b
    rw [map_at k.1 r] at u
    have m := (pair_domain k.1 r).2
    exact (l _ b ((p _).mpr ⟨m,_,(k.1.2 _ m).2,u⟩)).elim

end Height
end IU13B.ModelBT.Wadge.Rank
