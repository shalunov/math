import IU845Category
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w X z a i j k l : M}

theorem ZF.noCycle (Z : ZF M) (e : i ∈ₘ j) (h : j ∈ₘ i) : False := by
  obtain ⟨p,hp⟩ := Z.pair i j
  have ip := (hp i).mpr (.inl rfl)
  have jp := (hp j).mpr (.inr rfl)
  obtain ⟨t,ht,m⟩ := Z.regular p ⟨i,ip⟩
  rcases (hp t).mp ht with rfl|rfl
  · exact m j h jp
  · exact m i e ip

theorem ZF.succInj (Z : ZF M) (h : Succ i l) (e : Succ j l) : i = j := by
  by_contra ne
  exact Z.noCycle (((e i).mp ((h i).mpr (.inr rfl))).resolve_right ne)
    (((h j).mp ((e j).mpr (.inr rfl))).resolve_right (Ne.symm ne))

theorem ZF.natTrans (Z : ZF M) (hw : Omega w) :
    ∀ i, i ∈ₘ w → ∀ j, j ∈ₘ i → Sub j i := by
  apply Z.omegaInd hw (fun i => ∀ j, j ∈ₘ i → Sub j i)
  · unfold Sub
    by_formula
  · exact fun _ e x hx => (e x hx).elim
  · intro t _ ih r h i hi j hj
    apply (h j).mpr
    rcases (h i).mp hi with it|rfl
    · exact .inl (ih i it j hj)
    · exact .inl hj

def ClosedRun (w z a : M) (R : M → M → M → Prop) (T : M) :=
  At T z a ∧ ∀ i x j y, i ∈ₘ w → At T i x → Succ i j → R i x y → At T j y

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
/-- Internal recursion. Reachability is intersection of closed
relations, defined by Separation without any external recursion on w. -/
theorem ZF.run (Z : ZF M) (hw : Omega w) (hz : EmptySet z) (zw : z ∈ₘ w)
    (ax : a ∈ₘ X) (R : M → M → M → Prop)
    (dr : D (fun v : Fin 3 → M => R (v 0) (v 1) (v 2)))
    (un : ∀ i, i ∈ₘ w → ∀ x, x ∈ₘ X → ∃! y, y ∈ₘ X ∧ R i x y) :
    ∃ f, MapOn w X f ∧ At f z a ∧
      ∀ i j x y, Succ i j → At f i x → At f j y → R i x y := by
  let Q (i x : M) := ∀ T, ClosedRun w z a (fun k b y => y ∈ₘ X ∧ R k b y) T → At T i x
  have d : D (fun v : Fin 2 → M => Q (v 0) (v 1)) := by
    unfold Q ClosedRun Succ
    apply dAll
    apply dImp
    · apply dAnd
      · by_formula
      apply dAll
      apply dAll
      apply dAll
      apply dAll
      apply dImp
      · by_formula
      apply dImp
      · by_formula
      apply dImp
      · by_formula
      apply dImp
      · apply dAnd
        · by_formula
        exact Set.Definable.preimage_comp
          (![Sum.inl (Sum.inl (Sum.inl (Sum.inr 0))), Sum.inl (Sum.inl (Sum.inr 0)),
            Sum.inr 0] : Fin 3 → ((((Fin 2 ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) dr
      · by_formula
    · by_formula
  obtain ⟨f,hf,ef⟩ := Z.relation w X Q d
  have pair {t m} (h : At f t m) : t ∈ₘ w ∧ m ∈ₘ X := by
    obtain ⟨p,hp,op⟩ := h
    obtain ⟨u,v,uw,vx,op'⟩ := hf p hp
    obtain ⟨rfl,rfl⟩ := opInj op op'
    exact ⟨uw,vx⟩
  have base := (ef z a zw ax).mpr (fun _ ht => ht.1)
  have step {t m j y} (h : At f t m) (s : Succ t j) (jw : j ∈ₘ w)
      (yx : y ∈ₘ X) (r : R t m y) : At f j y := by
    obtain ⟨tw,mx⟩ := pair h
    exact (ef j y jw yx).mpr fun T ht =>
      ht.2 _ _ _ _ tw ((ef t m tw mx).mp h T ht) s ⟨yx,r⟩
  let P (j y : M) := (j = z ∧ y = a) ∨
    ∃ i x, At f i x ∧ Succ i j ∧ R i x y
  have dp : D (fun v : Fin 2 → M => P (v 0) (v 1)) := by
    unfold P Succ
    apply dOr
    · by_formula
    apply dEx
    apply dEx
    apply dAnd
    · by_formula
    apply dAnd
    · by_formula
    exact Set.Definable.preimage_comp
      (![Sum.inl (Sum.inr 0),Sum.inr 0,Sum.inl (Sum.inl 1)] :
        Fin 3 → (Fin 2 ⊕ Fin 1) ⊕ Fin 1) dr
  obtain ⟨g,hg,eg⟩ := Z.relation w X P dp
  have gp {t m} (h : At g t m) : t ∈ₘ w ∧ m ∈ₘ X ∧ P t m := by
    obtain ⟨p,hp,op⟩ := h
    obtain ⟨u,v,uw,vx,op'⟩ := hg p hp
    obtain ⟨rfl,rfl⟩ := opInj op op'
    exact ⟨uw,vx,(eg _ _ uw vx).mp ⟨p,hp,op⟩⟩
  have sub {t m} (h : At g t m) : At f t m := by
    obtain ⟨tw,mx,e⟩ := gp h
    rcases e with ⟨rfl,rfl⟩|⟨i,x,ix,s,r⟩
    · exact base
    · exact step ix s tw mx r
  have closed : ClosedRun w z a (fun i x y => y ∈ₘ X ∧ R i x y) g := by
    refine ⟨(eg z a zw ax).mpr (.inl ⟨rfl,rfl⟩),?_⟩
    rintro i x j y iw h s ⟨yx,r⟩
    obtain ⟨j',s',jw⟩ := hw.1.2 i iw
    have e := Z.ext j' j (fun t => (s' t).trans (s t).symm)
    exact (eg j y (e ▸ jw) yx).mpr (.inr ⟨i,x,sub h,s,r⟩)
  have unravel {t m} (h : At f t m) : P t m := by
    obtain ⟨tw,mx⟩ := pair h
    exact (gp ((ef t m tw mx).mp h g closed)).2.2
  have all : ∀ t, t ∈ₘ w → ∃! m, At f t m := by
    apply Z.omegaInd hw (fun t => ∃! m, At f t m)
    · change D (fun v : Fin 1 → M => ∃ x, At f (v 0) x ∧ ∀ y, At f (v 0) y → y = x)
      by_formula
    · intro t ht
      have et := Z.emptyEq ht hz
      subst t
      refine ⟨a,base,?_⟩
      intro m h
      rcases unravel h with ⟨_,e⟩|⟨i,_,_,s,_⟩
      · exact e
      · exact (hz i ((s i).mpr (.inr rfl))).elim
    · rintro i iw ⟨x,ix,uniq⟩ j s
      obtain ⟨j',s',jw⟩ := hw.1.2 i iw
      have e := Z.ext j' j (fun t => (s' t).trans (s t).symm)
      obtain ⟨y,⟨yx,r⟩,hy⟩ := un i iw x (pair ix).2
      refine ⟨y,step ix s (e ▸ jw) yx r,?_⟩
      intro m jm
      rcases unravel jm with ⟨rfl,_⟩|⟨k,t,kt,sk,rt⟩
      · exact (hz i ((s i).mpr (.inr rfl))).elim
      have ek := Z.succInj sk s
      subst k
      have et := uniq t kt
      subst t
      exact hy m ⟨(pair jm).2,rt⟩
  refine ⟨f,⟨hf,all⟩,base,?_⟩
  intro i j x y s ix jy
  obtain ⟨m,⟨mx,r⟩,_⟩ := un i (pair ix).1 x (pair ix).2
  exact (all j (pair jy).1).unique (step ix s (pair jy).1 mx r) jy ▸ r

end IU845
