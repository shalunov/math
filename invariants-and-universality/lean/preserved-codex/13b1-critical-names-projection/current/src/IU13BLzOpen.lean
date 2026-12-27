import IU13BLzField

/-! Open predicates are detected by a single countable cover. -/
namespace IU13B.ModelBT.Line.Lz
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {L : Line M} {X Y t g A R r a b x y q : M.obj}

theorem good_of_cores {P : M.obj → M.obj → Prop}
    (h : M.Rel R X r P) (hr : M.AtMost R M.omega) (ha : M.mem A t)
    (cover : ∀ x, M.mem x X → InverseAt M g x A → ∃ q, M.mem q R ∧ P q x)
    (insideA : ∀ q, M.mem q R → ∀ x, M.mem x X → P q x → InverseAt M g x A)
    (avoid : ∀ p, M.mem p Y → ¬M.mem p A → ∀ q, M.mem q R →
      ∃ V, M.mem V t ∧ M.mem p V ∧
        ∀ x, M.mem x X → P q x → ¬InverseAt M g x V) :
    Good M M.omega X Y t g A := by
  obtain ⟨s,w⟩ := M.relate R (M.power X) (push X (M.env r))
    (fun a => ∀ x, M.mem x (a 1) ↔ M.mem x (a 2) ∧ M.atPair (a 3) (a 0) x) (by int16410)
  change M.Rel R (M.power X) s (fun q U =>
    ∀ x, M.mem x U ↔ M.mem x X ∧ M.atPair r q x) at w
  obtain ⟨E,k,j⟩ := small_image w hr (fun _ _ _ _ _ _ a b =>
    M.laws.ext _ _ fun z => (a z).trans (b z).symm)
  obtain ⟨B,_,p⟩ := inverse_set (M := M) g X A
  obtain ⟨Z,v⟩ := difference (M := M) X B
  obtain ⟨c,n,d⟩ := small_add k Z
  have hc : Cover M M.omega X c := by
    refine ⟨n,?_,?_⟩
    · intro U m
      rcases (d _).mp m with f|rfl
      · exact (M.laws.power_spec _ _).mp ((j _).mp f).1
      · exact fun _ f => ((v _).mp f).1
    · intro z hz
      by_cases m : M.mem z B
      · obtain ⟨l,hl,zl⟩ := cover z hz ((p z hz).mp m)
        obtain ⟨U,H⟩ := M.cut X (push r (M.env l))
          (fun a => M.atPair (a 1) (a 2) (a 0)) (by int16410)
        exact ⟨U,(d _).mpr (.inl ((j U).mpr ⟨(M.laws.power_spec _ _).mpr
          (fun _ a => ((H _).mp a).1),l,hl,H⟩)),(H z).mpr ⟨hz,(h.2 _ _ hl hz).mpr zl⟩⟩
      · exact ⟨Z,(d Z).mpr (.inr rfl),(v z).mpr ⟨hz,m⟩⟩
  refine ⟨M.singleton c,one_book hc,fun F z f hit hz cl => ?_⟩
  obtain ⟨D,U,m,i,o⟩ := hits_one hit
  rcases (d U).mp i with a|rfl
  · obtain ⟨_,l,hl,u⟩ := (j _).mp a
    have inside (z' : M.obj) (a' : M.mem z' D) : P l z' :=
      (h.2 _ _ hl (f.2.1 D m _ a')).mp ((u _).mp (o _ a')).2
    refine ⟨D,m,fun x hx => ⟨fun _ => ?_,fun _ => ?_⟩⟩
    · apply Classical.byContradiction
      intro bad
      obtain ⟨V,y,j',w'⟩ := avoid z hz bad l hl
      obtain ⟨x',m',e'⟩ := cl D V m y j'
      exact w' x' (f.2.1 _ m _ m') (inside _ m') e'
    · exact insideA _ hl x (f.2.1 _ m _ hx) (inside _ hx)
  · refine ⟨D,m,fun x hx => ⟨fun a => (((v _).mp (o _ hx)).2 ((p _ (f.2.1 _ m _ hx)).mpr a)).elim,
      fun a => ?_⟩⟩
    obtain ⟨y,hy,g'⟩ := cl D _ m ha a
    exact (((v _).mp (o _ hy)).2 ((p y (f.2.1 _ m _ hy)).mpr g')).elim

def Near (M : ZFCModel.{u}) (plus order q x y : M.obj) : Prop :=
  ∃ i j a b, i = M.ordered x q ∧ j = M.ordered y q ∧
    M.atPair plus i a ∧ M.atPair plus j b ∧ M.atPair order y a ∧ M.atPair order x b

theorem def_near (M : ZFCModel.{u}) (plus order q x y : Nat) :
    M.D (fun s => Near M (s plus) (s order) (s q) (s x) (s y)) := by
  unfold Near
  int16410

theorem near_iff (l : L.Valid) (hx : M.mem x L.X) (hy : M.mem y L.X) (hq : M.mem q L.X) :
    Near M L.plus L.order q x y ↔ L.lt y (L.add x q) ∧ L.lt x (L.add y q) := by
  obtain ⟨P,p,m,_⟩ := l.tables
  constructor
  · rintro ⟨_,_,u,v,rfl,rfl,a,b,c,d⟩
    have e : L.add x q = u := map_at m a
    have f : L.add y q = v := map_at m b
    rw [e,f]
    exact ⟨c,d⟩
  · exact fun h => ⟨_,_,_,_,rfl,rfl,(m.2 _ ((p _).mpr ⟨_,_,hx,hq,rfl⟩)).2,
      (m.2 _ ((p _).mpr ⟨_,_,hy,hq,rfl⟩)).2,h⟩

theorem int_open (_l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (ha : M.mem a L.X) (hb : M.mem b L.X) :
    ∃ V, M.mem V t ∧ ∀ y, M.mem y V ↔ M.mem y L.X ∧ L.lt a y ∧ L.lt y b := by
  obtain ⟨V,h⟩ := M.cut L.X (push L.order (push a (M.env b)))
    (fun s => M.atPair (s 1) (s 2) (s 0) ∧ M.atPair (s 1) (s 0) (s 3)) (by int16410)
  refine ⟨V,(top V).mpr ⟨fun _ m => ((h _).mp m).1,?_⟩,h⟩
  intro z hz
  exact ⟨a,b,ha,hb,((h z).mp hz).2.1,((h z).mp hz).2.2,fun _ u v w => (h _).mpr ⟨u,v,w⟩⟩

theorem around (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (hx : M.mem x L.X) (hq : L.lt L.z q) :
    ∃ V, M.mem V t ∧ M.mem x V ∧ ∀ y, M.mem y V → Near M L.plus L.order q y x := by
  have m := (less l hq).2
  obtain ⟨n,hn,e⟩ := l.neg _ m
  have hn' : L.add (L.add x n) q = x := by
    rw [l.add_assoc _ _ _ hx hn m,l.add_comm _ _ hn m,e,l.add_zero _ hx]
  have lo : L.lt (L.add x n) x := unshift l (add_in l hx hn) hx m
    (by rw [hn']; exact lt_add l hx hq)
  obtain ⟨V,hv,w⟩ := int_open l top (add_in l hx hn) (add_in l hx m)
  refine ⟨V,hv,(w _).mpr ⟨hx,lo,lt_add l hx hq⟩,?_⟩
  intro y hy
  obtain ⟨a,b,c⟩ := (w _).mp hy
  have h := add_shift l b m
  rw [hn'] at h
  exact (near_iff l a hx m).mpr ⟨h,c⟩

theorem shrink (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (ha : M.mem A t) (hx : M.mem x A) :
    ∃ d, L.lt L.z d ∧ ∀ q, L.lt L.z q → L.lt q d →
      ∀ y, M.mem y L.X → Near M L.plus L.order q x y → M.mem y A := by
  obtain ⟨s,v⟩ := (top _).mp ha
  obtain ⟨a,b,m,n,u,w,k⟩ := v _ hx
  obtain ⟨e,he,E⟩ := gap l u
  obtain ⟨f,hf,H⟩ := gap l w
  obtain ⟨d,p,h,j⟩ := min_two l he hf
  refine ⟨d,p,fun q hq lq y hy near => ?_⟩
  have q' := (less l hq).2
  have x' := s _ hx
  obtain ⟨b1,b2⟩ := (near_iff l x' hy q').mp near
  have sub (z) (hz : L.le d z) : L.lt q z := hz.elim (fun r => r ▸ lq) (chain_lt l lq)
  have r := add_shift l (sub _ h) m
  rw [l.add_comm _ _ q' m,l.add_comm _ _ (less l he).2 m,E] at r
  have r' := add_shift l (sub _ j) x'
  rw [l.add_comm _ _ q' x',l.add_comm _ _ (less l hf).2 x',H] at r'
  exact k _ hy (unshift l m hy q' (chain_lt l r b2)) (chain_lt l b1 r')

end IU13B.ModelBT.Line.Lz
