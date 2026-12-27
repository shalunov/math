import IU13BLzGenerate

/-! Small positive radii inside the coded ordered field. -/
namespace IU13B.ModelBT.Line.Lz
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {L : Line M} {x y z u v q : M.obj}

theorem less (l : L.Valid) (a : L.lt x y) : M.mem x L.X ∧ M.mem y L.X := by
  obtain ⟨P,h,_,_,s⟩ := l.tables
  obtain ⟨r,t,hr,ht,e⟩ := (h _).mp (s _ a)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  exact ⟨hr,ht⟩

theorem chain_lt (l : L.Valid) (a : L.lt x y) (b : L.lt y z) : L.lt x z :=
  l.trans _ _ _ (less l a).1 (less l a).2 (less l b).2 a b

theorem not_back (l : L.Valid) (a : L.lt x y) : ¬ L.le y x := by
  rintro (rfl|b)
  · exact l.irrefl _ (less l a).1 a
  · exact l.irrefl _ (less l a).1 (chain_lt l a b)

theorem upto (l : L.Valid) (a : L.le x y) (b : L.le y z) : L.le x z := by
  rcases a with rfl|a
  · exact b
  rcases b with rfl|b
  · exact .inr a
  exact .inr (chain_lt l a b)

theorem add_in (l : L.Valid) (a : M.mem x L.X) (b : M.mem y L.X) : M.mem (L.add x y) L.X := by
  obtain ⟨P,h,p,_⟩ := l.tables
  exact (p.2 _ ((h _).mpr ⟨_,_,a,b,rfl⟩)).1

theorem mul_in (l : L.Valid) (a : M.mem x L.X) (b : M.mem y L.X) : M.mem (L.mul x y) L.X := by
  obtain ⟨P,h,_,p,_⟩ := l.tables
  exact (p.2 _ ((h _).mpr ⟨_,_,a,b,rfl⟩)).1

theorem add_shift (l : L.Valid) (a : L.lt x y) (b : M.mem z L.X) : L.lt (L.add x z) (L.add y z) :=
  l.shift _ _ _ (less l a).1 (less l a).2 b a

theorem zero_add (l : L.Valid) (a : M.mem x L.X) : L.add L.z x = x :=
  (l.add_comm _ _ l.zero a).trans (l.add_zero _ a)

theorem zero_mul (l : L.Valid) (a : M.mem x L.X) : L.mul x L.z = L.z := by
  have e := l.distrib x _ _ a l.zero l.zero
  rw [zero_add l l.zero] at e
  have h := mul_in l a l.zero
  obtain ⟨n,hn,f⟩ := l.neg _ h
  have p := congrArg (fun y => L.add y n) e
  change L.add (L.mul x L.z) n = L.add (L.add (L.mul x L.z) (L.mul x L.z)) n at p
  rw [l.add_assoc _ _ _ h h hn,f,l.add_zero _ h] at p
  exact p.symm

theorem lt_add (l : L.Valid) (a : M.mem x L.X) (p : L.lt L.z y) : L.lt x (L.add x y) := by
  have h := add_shift l p a
  rw [zero_add l a,l.add_comm _ _ (less l p).2 a] at h
  exact h

theorem unshift (l : L.Valid) (a : M.mem x L.X) (b : M.mem y L.X) (c : M.mem z L.X)
    (h : L.lt (L.add x z) (L.add y z)) : L.lt x y := by
  rcases l.total _ _ a b with rfl|m|m
  · exact (not_back l h (.inl rfl)).elim
  · exact m
  · exact (not_back l h (.inr (add_shift l m c))).elim

theorem gap (l : L.Valid) (a : L.lt x y) : ∃ d, L.lt L.z d ∧ L.add x d = y := by
  obtain ⟨hx,hy⟩ := less l a
  obtain ⟨n,hn,e⟩ := l.neg _ hx
  refine ⟨L.add n y,?_,?_⟩
  · have b := add_shift l a hn
    rw [e,l.add_comm _ _ hy hn] at b
    exact b
  · rw [←l.add_assoc _ _ _ hx hn hy,e,zero_add l hy]

theorem scale (l : L.Valid) (a : L.lt x y) (p : L.lt L.z z) : L.lt (L.mul z x) (L.mul z y) := by
  obtain ⟨d,h,e⟩ := gap l a
  have hz := (less l p).2
  have hx := (less l a).1
  have hd := (less l h).2
  have r := lt_add l (mul_in l hz hx) (l.positive _ _ hz hd p h)
  rw [← l.distrib _ _ _ hz hx hd,e] at r
  exact r

theorem pos_inv (l : L.Valid) (p : L.lt L.z x) : ∃ r, L.lt L.z r ∧ L.mul x r = L.o := by
  have hx := (less l p).2
  obtain ⟨r,hr,e⟩ := l.inv _ hx (fun m => not_back l p (.inl m))
  refine ⟨r,?_,e⟩
  rcases l.total _ _ l.zero hr with m|m|m
  · rw [←m,zero_mul l hx] at e
    exact (not_back l l.pos (.inl e.symm)).elim
  · exact m
  · have u := scale l m p
    rw [e,zero_mul l hx] at u
    exact (not_back l l.pos (.inr u)).elim

theorem inverse_unique (l : L.Valid) (a : M.mem x L.X) (b : M.mem y L.X) (c : M.mem z L.X)
    (h : L.mul x y = L.o) (r : L.mul x z = L.o) : y = z := by
  have u := l.mul_assoc _ _ _ b a c
  rw [l.mul_comm _ _ b a,h,r,l.mul_comm _ _ l.one c,l.mul_one _ c,l.mul_one _ b] at u
  exact u.symm

theorem min_two (l : L.Valid) (a : L.lt L.z x) (b : L.lt L.z y) :
    ∃ z, L.lt L.z z ∧ L.le z x ∧ L.le z y := by
  rcases l.total _ _ (less l a).2 (less l b).2 with e|e|e
  · exact ⟨_,a,.inl rfl,.inl e⟩
  · exact ⟨_,a,.inl rfl,.inr e⟩
  · exact ⟨_,b,.inr e,.inl rfl⟩

theorem arch_radii (l : L.Valid) :
    ∃ R, M.AtMost R M.omega ∧ (∀ q, M.mem q R → L.lt L.z q) ∧
      ∀ d, L.lt L.z d → ∃ q, M.mem q R ∧ L.lt q d := by
  obtain ⟨N,hn,_,_,big⟩ := l.archimedean
  obtain ⟨r,h⟩ := M.relate M.omega L.X
    (push N (push L.times (push L.order (push L.z (M.env L.o)))))
    (fun a => M.atPair (a 4) (a 5) (a 1) ∧ ∃ n w, M.atPair (a 2) (a 0) n ∧
      w = M.ordered n (a 1) ∧ M.atPair (a 3) w (a 6)) (by int16410)
  change M.Rel M.omega L.X r (fun i q => L.lt L.z q ∧ ∃ n w, M.atPair N i n ∧
      w = M.ordered n q ∧ M.atPair L.times w L.o) at h
  obtain ⟨P,hP,_,f,_⟩ := l.tables
  obtain ⟨R,k,H⟩ := small_image h (M.refl_bound _) (by
    rintro i hi x y hx hy ⟨_,n,_,p,rfl,a⟩ ⟨_,m,_,q,rfl,b⟩
    have eq := (map_at hn p).symm.trans (map_at hn q)
    subst m
    exact inverse_unique l (pair_domain hn p).2 hx hy (map_at f a) (map_at f b))
  refine ⟨R,k,fun _ m => by obtain ⟨_,_,_,a,_⟩ := (H _).mp m; exact a,?_⟩
  intro d hd
  obtain ⟨v,hv,e⟩ := pos_inv l hd
  obtain ⟨i,hi,a⟩ := big _ (less l hv).2
  have hn' := (hn.2 _ hi).1
  have q := chain_lt l hv a
  obtain ⟨u,hu,b⟩ := pos_inv l q
  have m := (less l hu).2
  have hd' := (less l hd).2
  have dom := (hP _).mpr ⟨_,_,hn',m,rfl⟩
  refine ⟨u,(H _).mpr ⟨m,i,hi,hu,_,_,(hn.2 _ hi).2,rfl,?_⟩,?_⟩
  · have k' : M.app L.times (M.ordered (M.app N i) u) = L.o := b
    exact k' ▸ (f.2 _ dom).2
  · have w := scale l a hd
    rw [e,l.mul_comm _ _ hd' hn',← b] at w
    rcases l.total _ _ m hd' with rfl|g|g
    · exact (not_back l w (.inl rfl)).elim
    · exact g
    · exact (not_back l w (.inr (scale l g q))).elim

end IU13B.ModelBT.Line.Lz
