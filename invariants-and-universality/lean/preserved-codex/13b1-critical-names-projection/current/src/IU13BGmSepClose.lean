import IU13BGmSepLimit

/-! Every start relation closed on the product contains its limiting
point. The two limiting Baire sequences need not coincide. -/
namespace IU13B.ModelBT.Wadge.Sep
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {X P Y J Z A B C D R S T U V W F G K b t x y f i n m q : M.obj}

theorem window (p : ∀ W, M.mem W t ↔ CantorOpen M W)
    (o : OpenSquare M P t U) (h : M.atPair U x y) :
    ∃ n, M.mem n M.omega ∧ ∀ a b, real M a → real M b →
      same M n x a → same M n y b → M.atPair U a b := by
  obtain ⟨L,R,u,v,a,d,k⟩ := o.2 x y h
  obtain ⟨i,hi,s⟩ := ((p _).mp u).2 _ a
  obtain ⟨j,hj,w⟩ := ((p _).mp v).2 _ d
  obtain ⟨n,hn,r,l⟩ := two_lengths hi hj
  exact ⟨n,hn,fun _ _ e g α β => k _ _ (s _ e (α.restrict r)) (w _ g (β.restrict l))⟩

theorem closed_limit (p : Space M P Y X) (top : ∀ W, M.mem W t ↔ CantorOpen M W)
    (o : closed_graph M P t Y R) (l : Linked M X F) (d : M.mem R F)
    (hx : real M x) (hy : real M y) (hf : M.mem f Y) (c : convergence M F x y f) :
    entry M R x y f := by
  apply Classical.byContradiction
  intro h
  obtain ⟨U,i,u,j,hi,k⟩ := o _ _ ((p.sq _).mpr ⟨x,y,hx,hy,rfl⟩) hf h
  obtain ⟨m,hm,r⟩ := window top u j
  obtain ⟨n,hn,v,w⟩ := two_lengths hi hm
  obtain ⟨D,e,g⟩ := c n hn
  obtain ⟨a,b,z,s,q⟩ := meet_point p l d e
  obtain ⟨ha,hb,hz⟩ := p.members (l.2.1 _ e _ q)
  obtain ⟨α,β,γ⟩ := g _ _ _ q
  exact k _ _ (r _ _ ha hb (α.restrict w) (β.restrict w))
    ((p.seq _).mpr hz) (fun _ h' => γ _ (v _ h')) s

theorem closed_side (p : Space M P Y X) (top : ∀ W, M.mem W t ↔ CantorOpen M W)
    (o : closed_graph M P t Y R) (s : Side M X R K F) (h : stabilizes M F) :
    ∃ x y f, real M x ∧ real M y ∧ M.mem f Y ∧ entry M R x y f ∧ convergence M F x y f := by
  obtain ⟨x,y,f,hx,hy,hf,c⟩ := point p s.link h
  exact ⟨x,y,f,hx,hy,hf,closed_limit p top o s.link s.start hx hy hf c,c⟩

theorem square_cylinder (p : Space M P Y X) (top : ∀ W, M.mem W t ↔ CantorOpen M W)
    (hn : M.mem n M.omega) (x y : M.obj) :
    ∃ U, OpenSquare M P t U ∧ ∀ a b, real M a → real M b →
      (M.atPair U a b ↔ same M n x a ∧ same M n y b) := by
  obtain ⟨V,v,j⟩ := cylinder top hn x
  obtain ⟨W,w,k⟩ := cylinder top hn y
  obtain ⟨U,u,l⟩ := Wadge.rectangle p.sq top v w
  refine ⟨U,u,?_⟩
  intro a b ha hb
  rw [l,j,k]
  exact ⟨fun q => ⟨q.1.2,q.2.2⟩,fun q => ⟨⟨ha,q.1⟩,hb,q.2⟩⟩

theorem common_bits {x' y' f' : M.obj}
    (p : Space M P Y X) (top : ∀ W, M.mem W t ↔ CantorOpen M W)
    (op : ∀ U, OpenSquare M P t U → M.mem U b) (lift : lifted M X P Y b B)
    (l : Linked M X F) (r : Linked M X G)
    (c : convergence M F x y f) (d : convergence M G x' y' f')
    (bad : ∀ D E, M.mem D F → M.mem E G → ¬Apart M B D E)
    (hn : M.mem n M.omega) : same M n x x' ∧ same M n y y' := by
  obtain ⟨U,u,k⟩ := square_cylinder p top hn x y
  obtain ⟨V,v,w⟩ := pull_lift p.carrier lift (op _ u)
  obtain ⟨D,g,s⟩ := c n hn
  obtain ⟨E,h,j⟩ := d n hn
  apply Classical.byContradiction
  intro no
  apply bad D E g h
  refine ⟨V,v,?_,?_⟩
  · intro z hz
    obtain ⟨a,e,b,ha,he,hb,t⟩ := p.exists_entry (l.2.1 _ g _ hz)
    obtain ⟨α,β,_⟩ := s a e b (entry_iff.mpr ⟨z,t,hz⟩)
    rw [triple_eq t]
    exact (w _ _ ((p.sq _).mpr ⟨a,e,ha,he,rfl⟩) ((p.seq _).mpr hb)).mpr
      ((k a e ha he).mpr ⟨α,β⟩)
  · intro z hz m
    obtain ⟨a,e,b,ha,he,hb,t⟩ := p.exists_entry (r.2.1 _ h _ hz)
    obtain ⟨α,β,_⟩ := j a e b (entry_iff.mpr ⟨z,t,hz⟩)
    rw [triple_eq t] at m
    obtain ⟨α',β'⟩ := (k a e ha he).mp
      ((w _ _ ((p.sq _).mpr ⟨a,e,ha,he,rfl⟩) ((p.seq _).mpr hb)).mp m)
    exact no ⟨fun i e => (α' i e).trans (α i e).symm,
      fun i e => (β' i e).trans (β i e).symm⟩

theorem common_point {x' y' f' : M.obj}
    (p : Space M P Y X) (top : ∀ W, M.mem W t ↔ CantorOpen M W)
    (op : ∀ U, OpenSquare M P t U → M.mem U b) (lift : lifted M X P Y b B)
    (l : Linked M X F) (r : Linked M X G)
    (hx : real M x) (hy : real M y) (hx' : real M x') (hy' : real M y')
    (c : convergence M F x y f) (d : convergence M G x' y' f')
    (bad : ∀ D E, M.mem D F → M.mem E G → ¬Apart M B D E) :
    x = x' ∧ y = y' := by
  have u (i) (hi : M.mem i M.omega) :=
    common_bits p top op lift l r c d bad (M.laws.infinity.1.2 _ hi)
  have w (i) := (M.mem_succ i i).mpr (.inr rfl)
  exact ⟨real_ext hx hx' (fun _ m => (u _ m).1 _ (w _)),
    real_ext hy hy' (fun _ m => (u _ m).2 _ (w _))⟩

end IU13B.ModelBT.Wadge.Sep
