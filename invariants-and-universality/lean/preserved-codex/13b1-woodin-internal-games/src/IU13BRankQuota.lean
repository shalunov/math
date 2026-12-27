import IU13BRankRanks

/-! The ordinal last-digit bound on the actual decreasing tree. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace Height
variable {G O Q r l p z : M.obj}

def quota (M : ZFCModel.{u}) (e α s β : M.obj) :=
  (β = α ∨ M.mem β α) ∧ descending M e s ∧
    ∀ i j δ, M.atPair s i j → M.atPair e δ j → (β = δ ∨ M.mem β δ)

theorem quota.next (a : M.mem α M.omegaOne) (m : M.Map e α M.omega) (inj : M.InjOn e α)
    (r : quota M e α s β) (p : M.Map s n M.omega) (hn : M.mem n M.omega)
    (g : M.mem γ β) :
    ∃ v, child M M.omega s v ∧ quota M e α v γ := by
  have ord := ord_mem (first M).1.1 a
  have g' : M.mem γ α := r.1.elim (fun e => e ▸ g) (fun k => ord.1 _ k _ g)
  have t (i j δ) (hi : M.atPair s i j) (hδ : M.atPair e δ j) : M.mem γ δ := by
    rcases r.2.2 _ _ _ hi hδ with f|f
    · exact f ▸ g
    · exact ord.2.1 _ (pair_domain m hδ).1 _ f _ g
  obtain ⟨hj,b⟩ := m.2 _ g'
  obtain ⟨v,q,h⟩ := longer_word p hj
  have val (δ) (l : M.atPair e δ (M.app e γ)) : δ = γ :=
    inj _ _ (pair_domain m l).1 g' (map_at m l)
  refine ⟨v,⟨n,_,hn,rfl,p,q,?_⟩,.inr g',⟨?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := p.1 _ hz
    exact (h _ _).mpr (.inl hz)
  · intro i j y
    rcases (h _ _).mp y with u|⟨_,rfl⟩
    · exact r.2.1.1 _ _ u
    · exact ⟨_,b⟩
  · intro i k j l δ ε hi hk ik hd he
    rcases (h _ _).mp hi with u|⟨rfl,rfl⟩
    · rcases (h _ _).mp hk with z|⟨rfl,rfl⟩
      · exact r.2.1.2 _ _ _ _ _ _ u z ik hd he
      · rw [val _ he]
        exact t _ _ _ u hd
    · rcases (h _ _).mp hk with z|⟨rfl,rfl⟩
      · exact (not_self M _ (M.omega_ord.2.1 _ hn _ (pair_domain p z).1 _ ik)).elim
      · exact (not_self M _ ik).elim
  · intro i j δ y z
    rcases (h _ _).mp y with u|⟨rfl,rfl⟩
    · exact .inr (t _ _ _ u z)
    · exact .inl (val _ z).symm

theorem quota.high_at (w : words M F) (m : M.Map d F M.omega) (c : family M d E H)
    (a : M.mem α M.omegaOne) (hs : M.mem s F) (hβ : M.mem β M.omegaOne)
    (u : quota M (M.app E α) α s β) :
    high M M.omega d (M.app H α) s β := by
  obtain ⟨R,q⟩ := M.relate F M.omegaOne (push (M.app E α) (M.env α))
    (fun z => quota M (z 2) (z 3) (z 0) (z 1)) (by unfold quota descending; int16410)
  change M.Rel F M.omegaOne R (quota M (M.app E α) α) at q
  refine ⟨R,?_,(q.2 _ _ hs hβ).mpr u⟩
  intro s β h
  obtain ⟨_,_,g,k,e⟩ := q.1 _ h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  have l := (q.2 _ _ g k).mp h
  have r := (m.2 _ g).2
  refine ⟨⟨_,r,(c.test _ a _).mpr ⟨s,r,l.2.1⟩⟩,?_⟩
  intro γ y
  obtain ⟨n,hn,p⟩ := (w _).mp g
  obtain ⟨v,dv,z⟩ := l.next a (c.digits _ a) (c.unique _ a) p hn y
  have hv := (w _).mpr ⟨_,M.laws.infinity.1.2 _ hn,(dv.info p).1⟩
  exact ⟨v,dv,(q.2 _ _ hv ((first M).1.1.1 _ k _ y)).mpr z⟩

end Height
end IU13B.ModelBT.Wadge.Rank
