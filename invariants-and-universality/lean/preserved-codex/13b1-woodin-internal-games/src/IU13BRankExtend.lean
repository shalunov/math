import IU13BRankFamily

/-! A finite descending word leaves room for every ordinal below its
last entry. A specified ordinal in that room can be appended by one
more natural digit, preserving the exact comparison rule. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}

def room (M : ZFCModel.{u}) (E α s β : M.obj) :=
  ∃ e, M.atPair E α e ∧ descending M e s ∧ M.mem β α ∧
    ∀ i j δ, M.atPair s i j → M.atPair e δ j → M.mem β δ

def rich (M : ZFCModel.{u}) (O E D s : M.obj) :=
  ∀ β, M.mem β O → ∃ α, M.mem α D ∧ room M E α s β

theorem dRoom (M : ZFCModel.{u}) (E α s β : Nat) :
    M.D (fun u => room M (u E) (u α) (u s) (u β)) := by
  unfold room descending
  int16410

theorem dRich (M : ZFCModel.{u}) (O E D' s : Nat) :
    M.D (fun u => rich M (u O) (u E) (u D') (u s)) := by
  unfold rich
  repeat first | apply dRoom | apply D.atom | apply D.imp | apply D.every | apply D.some |
    apply D.both

def extendsWord (M : ZFCModel.{u}) (s n j u : M.obj) :=
  ∀ i k, M.atPair u i k ↔ M.atPair s i k ∨ (i = n ∧ k = j)

theorem longer_word (p : M.Map s n M.omega) (hj : M.mem j M.omega) :
    ∃ u, M.Map u (M.succ n) M.omega ∧ extendsWord M s n j u := by
  obtain ⟨u,r⟩ := M.relate (M.succ n) M.omega (push s (push n (M.env j)))
    (fun z => M.atPair (z 2) (z 0) (z 1) ∨ (z 0 = z 3 ∧ z 1 = z 4)) (by int16410)
  change M.Rel (M.succ n) M.omega u (fun i k => M.atPair s i k ∨ (i = n ∧ k = j)) at r
  have t : extendsWord M s n j u := by
    intro i k
    constructor
    · intro h
      obtain ⟨_,_,a,b,e⟩ := r.1 _ h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      exact (r.2 _ _ a b).mp h
    · rintro (h|⟨rfl,rfl⟩)
      · obtain ⟨a,b⟩ := pair_domain p h
        exact (r.2 _ _ ((M.mem_succ _ _).mpr (.inl a)) b).mpr (.inl h)
      · exact (r.2 _ _ ((M.mem_succ _ _).mpr (.inr rfl)) hj).mpr (.inr ⟨rfl,rfl⟩)
  refine ⟨u,(r.map ?_).1,t⟩
  intro i hi
  rcases (M.mem_succ _ _).mp hi with m|rfl
  · refine ⟨_,(p.2 _ m).1,.inl (p.2 _ m).2,?_⟩
    rintro _ _ (h|⟨rfl,_⟩)
    · exact (map_at p h).symm
    · exact (not_self M _ m).elim
  · refine ⟨j,hj,.inr ⟨rfl,rfl⟩,?_⟩
    rintro _ _ (h|⟨_,h⟩)
    · exact (not_self M _ (pair_domain p h).1).elim
    · exact h

theorem room.extend (c : family M d E H) (hα : M.mem α M.omegaOne)
    (h : room M E α s γ) (p : M.Map s n M.omega) (hn : M.mem n M.omega)
    (a : extendsWord M s n j u) (b : M.atPair (M.app E α) γ j) (q : M.mem β γ) :
    room M E α u β := by
  obtain ⟨e,v,l,g,t⟩ := h
  obtain ⟨_,r⟩ := c.maps
  have eq := map_at r v
  subst e
  have w := c.digits _ hα
  have inj := c.unique _ hα
  have val (δ) (m : M.atPair (M.app E α) δ j) : δ = γ :=
    inj _ _ (pair_domain w m).1 g ((map_at w m).trans (map_at w b).symm)
  have ord := ord_mem (first M).1.1 hα
  refine ⟨_,v,⟨?_,?_⟩,ord.1 _ g _ q,?_⟩
  · intro i k m
    rcases (a _ _).mp m with u|⟨_,rfl⟩
    · exact l.1 i k u
    · exact ⟨γ,b⟩
  · intro i k z y δ ε m l' ik z' y'
    rcases (a _ _).mp m with m|⟨rfl,rfl⟩
    · rcases (a _ _).mp l' with y|⟨rfl,rfl⟩
      · exact l.2 _ _ _ _ _ _ m y ik z' y'
      · rw [val _ y']
        exact t _ _ _ m z'
    · rcases (a _ _).mp l' with y|⟨rfl,rfl⟩
      · exact (not_self M _ (M.omega_ord.2.1 _ hn _ (pair_domain p y).1 _ ik)).elim
      · exact (not_self M _ ik).elim
  · intro i k δ m y
    rcases (a _ _).mp m with x|⟨rfl,rfl⟩
    · exact ord.2.1 _ (pair_domain w y).1 _ (t _ _ _ x y) _ q
    · rw [val _ y]
      exact q

end IU13B.ModelBT.Wadge.Rank
