import IU13BRankQuota

/-! Calibration of the intrinsic height. If a node attains an ordinal,
every digit of that node decodes to at least that ordinal. Otherwise
a least violating digit in the model gives a smaller violation at its
immediate child. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace Height
variable {G O Q r l p z : M.obj}

theorem digits_bound (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (c : family M d E H) (a : M.mem α M.omegaOne)
    (h : high M M.omega d (M.app H α) s β)
    (p : M.atPair s i j) (q : M.atPair (M.app E α) γ j) :
    ¬ M.mem γ β := by
  intro bad
  obtain ⟨B,t⟩ := M.cut α (push M.omega (push d (push (M.app H α) (M.env (M.app E α)))))
    (fun u => ∃ s i j β, high M (u 1) (u 2) (u 3) s β ∧ M.mem (u 0) β ∧
      M.atPair s i j ∧ M.atPair (u 4) (u 0) j)
    (by repeat first | apply dHigh | apply ZFCModel.D.both | apply ZFCModel.D.some |
           apply ZFCModel.D.atom | apply ZFCModel.D.atPair)
  change ∀ γ, M.mem γ B ↔ M.mem γ α ∧ ∃ s i j β, high M M.omega d (M.app H α) s β ∧
    M.mem γ β ∧ M.atPair s i j ∧ M.atPair (M.app E α) γ j at t
  have dig := c.digits _ a
  have ne := (t _).mpr ⟨(pair_domain dig q).1,_,_,_,_,h,bad,p,q⟩
  obtain ⟨δ,k,l⟩ := M.laws.foundation _ (nonempty_set ne)
  obtain ⟨_,s,i,j,β,r,y,p,q⟩ := (t _).mp k
  obtain ⟨v,vchild,hv⟩ := r.next y
  obtain ⟨n,_,_,rfl,u,w,sub⟩ := vchild
  obtain ⟨_,f,g⟩ := hv.node
  have desc := (tree_at m inj (c.test _ a) f).mp g
  have last := (w.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2
  obtain ⟨ε,hε⟩ := desc.1 _ _ last
  have small := desc.2 i n _ _ _ _ (sub _ p) last (pair_domain u p).1 q hε
  exact l ε small ((t _).mpr ⟨(pair_domain dig hε).1,v,n,_,δ,hv,small,last,hε⟩)

theorem root_exact (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (c : family M d E H) (a : M.mem α M.omegaOne) :
    exactHeight M M.omega d (M.app H α) M.empty α := by
  have h : M.Map M.empty M.empty M.omega :=
    ⟨fun _ z => (M.laws.empty_spec _ z).elim,fun _ z => (M.laws.empty_spec _ z).elim⟩
  have f := (w _).mpr ⟨_,M.laws.infinity.1.1,h⟩
  constructor
  · refine quota.high_at w m c a f a ⟨.inl rfl,⟨?_,?_⟩,?_⟩
    · exact fun _ _ z => (M.laws.empty_spec _ z).elim
    · exact fun _ _ _ _ _ _ z => (M.laws.empty_spec _ z).elim
    · exact fun _ _ _ z => (M.laws.empty_spec _ z).elim
  · rintro ⟨v,p,g⟩
    obtain ⟨_,r,z⟩ := g.node
    have desc := (tree_at m inj (c.test _ a) r).mp z
    have last := ((p.info h).1.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2
    obtain ⟨ε,hε⟩ := desc.1 _ _ last
    exact digits_bound m inj c a g last hε (pair_domain (c.digits _ a) hε).1

theorem exactHeight.unique (a : M.mem α M.omegaOne) (b : M.mem β M.omegaOne)
    (h : exactHeight M M.omega d x s α) (k : exactHeight M M.omega d x s β) : α = β := by
  rcases (first M).1.1.2.2 _ _ a b with r|r|r
  · exact r
  · exact (h.2 (k.1.next r)).elim
  · exact (k.2 (h.1.next r)).elim

theorem rank_injective (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (c : family M d E H) : M.InjOn H M.omegaOne := by
  intro α β a b eq
  have h := root_exact w m inj c a
  rw [eq] at h
  exact h.unique a b (root_exact w m inj c b)

end Height
end IU13B.ModelBT.Wadge.Rank
