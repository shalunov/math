import IU13BNativeRule5RankOps

/-! Isolated semantic part of IU13BNativeStretchInsideRank,
IU13BNativeStretchRankWitness and IU13BNativeScopedDeltaGuard.
This proves the truth conditions of the scoped predicates. Compilation
to formulas is a separate obligation. -/
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

def ScopedNext (V : ZFCModel.{0}) (U a b : V.obj) :=
  ∀ x, V.mem x U → (V.mem x b ↔ V.mem x a ∨ x = a)

def ScopedLevels (V : ZFCModel.{0}) (U a H : V.obj) :=
  ∃ b, V.mem b U ∧ ∃ Y, V.mem Y U ∧ ScopedNext V U a b ∧ V.Map H b Y ∧
    ∀ i, V.mem i b → ∀ L, V.mem L U → V.atPair H i L →
      ∀ x, V.mem x U → (V.mem x L ↔
        ∃ j, V.mem j i ∧ ∃ P, V.mem P U ∧ V.atPair H j P ∧ V.sub x P)

theorem native_scoped_levels_realizes {U a H Y : V.obj}
    (tr : V.isTrans U) (su : V.mem (V.succ a) U)
    (yo : V.mem Y U)
    (hm : V.Map H (V.succ a) Y) (oa : V.Ordinal a) (h : levels V a H) :
    ScopedLevels V U a H := by
  refine ⟨V.succ a,su,Y,yo,fun x _ => V.mem_succ _ _,hm,?_⟩
  intro i ib L lu il x _
  rw [←map_at hm il,h.2 i ib]
  constructor
  · rintro ⟨j,ji,xj⟩
    have jb : V.mem j (V.succ a) := below_top (below_le oa ib ji)
    have e := hm.2 _ jb
    exact ⟨j,ji,_,tr _ yo _ e.1,e.2,xj⟩
  · rintro ⟨j,ji,P,_,edge,sub⟩
    exact ⟨j,ji,(map_at hm edge).symm ▸ sub⟩

theorem native_scoped_levels_identifies {U a H H₀ Y : V.obj}
    (tr : V.isTrans U) (au : V.mem a U) (oa : V.Ordinal a)
    (actual : levels V a H₀) (h₀ : V.Map H₀ (V.succ a) Y) (yu : V.mem Y U)
    (test : ScopedLevels V U a H) :
    ∀ i, V.mem i (V.succ a) → V.app H i = V.app H₀ i := by
  obtain ⟨b,bu,A,au',next,m,read⟩ := test
  have eq : b = V.succ a := V.laws.ext _ _ fun x => by
    constructor
    · intro xb
      exact (V.mem_succ _ _).mpr ((next _ (tr _ bu _ xb)).mp xb)
    · intro xb
      have h := (V.mem_succ _ _).mp xb
      exact (next _ (h.elim (fun e => tr _ au _ e) (fun e => e.symm ▸ au))).mpr h
  subst b
  obtain ⟨D,d⟩ := V.cut (V.succ a) (push H (V.env H₀))
    (fun s => ∃ x y, V.atPair (s 1) (s 0) x ∧ V.atPair (s 2) (s 0) y ∧ x ≠ y)
    (by int16410)
  change ∀ i, V.mem i D ↔ V.mem i (V.succ a) ∧ ∃ x y, V.atPair H i x ∧
    V.atPair H₀ i y ∧ x ≠ y at d
  intro i ia
  apply Classical.byContradiction
  intro no
  have bad i (ia : V.mem i (V.succ a)) (no : V.app H i ≠ V.app H₀ i) :
      V.mem i D := (d _).mpr ⟨ia,_,_,(m.2 _ ia).2,(h₀.2 _ ia).2,no⟩
  obtain ⟨j,jd,min⟩ := V.laws.foundation D (nonempty_set (bad _ ia no))
  obtain ⟨ja,L,L₀,jl,jl₀,jneq⟩ := (d _).mp jd
  rw [←map_at m jl,←map_at h₀ jl₀] at jneq
  apply jneq
  apply V.laws.ext
  intro x
  have lu := tr _ au' _ (m.2 _ ja).1
  have lu₀ := tr _ yu _ (h₀.2 _ ja).1
  have earlier {k : V.obj} (kj : V.mem k j) :
      V.app H k = V.app H₀ k := by
    apply Classical.byContradiction
    intro contra
    exact min _ kj (bad _ (below_top (below_le oa ja kj)) contra)
  constructor
  · intro xl
    obtain ⟨k,kj,P,_,pk,s⟩ := (read _ ja _ lu (m.2 _ ja).2 _ (tr _ lu _ xl)).mp xl
    exact (actual.2 _ ja _).mpr ⟨k,kj,(earlier kj) ▸ ((map_at m pk).symm ▸ s)⟩
  · intro xl
    obtain ⟨k,kj,s⟩ := (actual.2 _ ja _).mp xl
    have ka := below_top (below_le oa ja kj)
    have e := m.2 _ ka
    exact (read _ ja _ lu (m.2 _ ja).2 _ (tr _ lu₀ _ xl)).mpr
      ⟨k,kj,_,tr _ au' _ e.1,e.2,(earlier kj).symm ▸ s⟩

def ScopedRankInside (V : ZFCModel.{0}) (U a E : V.obj) :=
  ∃ H, V.mem H U ∧ ScopedLevels V U a H ∧
    ∃ L, V.mem L U ∧ V.atPair H a L ∧ V.mem E L

theorem native_scoped_rank_inside_iff {U a E H Y : V.obj}
    (tr : V.isTrans U) (au : V.mem a U) (su : V.mem (V.succ a) U)
    (hu : V.mem H U) (yu : V.mem Y U)
    (hm : V.Map H (V.succ a) Y) (oa : V.Ordinal a) (h : levels V a H) :
    ScopedRankInside V U a E ↔ V.mem E (V.app H a) := by
  constructor
  · rintro ⟨H',_,tests,L,_,edge,el⟩
    have saved := tests
    obtain ⟨_,_,_,_,_,hb,_⟩ := tests
    have eq := native_scoped_levels_identifies tr au oa h hm yu saved _ (at_top _ _)
    exact eq ▸ ((map_at hb edge).symm ▸ el)
  · intro el
    have d := hm.2 _ (at_top V a)
    exact ⟨H,hu,native_scoped_levels_realizes tr su yu hm oa h,_,tr _ yu _ d.1,d.2,el⟩

def nativeRankFour (V : ZFCModel.{0}) (a : V.obj) := V.succ (V.succ (V.succ (V.succ a)))

/-- Locate the actual cumulative hierarchy of δ itself strictly inside
the ambient ranked language, using only four extra original ranks.
All this clause's witnesses, including the whole hierarchy graph, are
actual model objects present there. -/
theorem native_small_actual_rank_witness {θ W δ U : V.obj}
    (o : V.Ordinal θ) (w : levels V θ W)
    (bound : V.mem (nativeRankFour V δ) (V.succ θ))
    (inc : V.sub (V.app W (nativeRankFour V δ)) U) :
    ∃ H, levels V δ H ∧ V.mem H U ∧
      V.mem δ U ∧ V.mem (V.succ δ) U ∧ V.mem (V.app W (V.succ δ)) U ∧
      V.Map H (V.succ δ) (V.app W (V.succ δ)) ∧
      V.app H δ = V.app W δ := by
  let a := V.succ δ
  let b := V.succ a
  let c := V.succ b
  let d := V.succ c
  have dd : V.mem d (V.succ θ) := bound
  have cc : V.mem c θ := below_le o dd (at_top _ _)
  have bb : V.mem b θ := o.1 _ cc _ (at_top _ _)
  have aa : V.mem a θ := o.1 _ bb _ (at_top _ _)
  have δθ : V.mem δ θ := o.1 _ aa _ (at_top _ _)
  obtain ⟨H,h⟩ := w.restrict o δθ
  obtain ⟨_,hm⟩ := h.1
  have read (i : V.obj) (ia : V.mem i a) : V.app H i = V.app W i :=
    (w.agree h o (below_top δθ) ia).symm
  have rm : V.Map H a (V.app W a) := by
    refine ⟨hm.1,fun i ii => ⟨?_,(hm.2 _ ii).2⟩⟩
    rw [read _ ii]
    exact (w.2 _ (below_top aa) _).mpr ⟨i,ii,fun _ x => x⟩
  have pair {u v : V.obj} (uu : V.mem u (V.app W a)) (vv : V.mem v (V.app W a)) :
      V.mem (V.ordered u v) (V.app W c) := by
    have pb (x y : V.obj) (hx : V.mem x (V.app W a)) (hy : V.mem y (V.app W a)) :
        V.mem (V.pair x y) (V.app W b) :=
      (w.2 _ (below_top bb) _).mpr ⟨a,at_top _ _,fun z zz =>
        ((V.laws.pair_spec _ _ _).mp zz).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)⟩
    change V.mem (V.pair (V.pair u u) (V.pair u v)) (V.app W c)
    exact (w.2 _ (below_top cc) _).mpr ⟨b,at_top _ _,fun z zz =>
      ((V.laws.pair_spec _ _ _).mp zz).elim
        (fun e => e.symm ▸ pb u u uu uu) (fun e => e.symm ▸ pb u v uu vv)⟩
  have hD : V.mem H (V.app W d) := (w.2 _ dd _).mpr ⟨c,at_top _ _,fun p pp => by
    obtain ⟨i,ia,rfl⟩ := rm.1 _ pp
    exact pair (w.ordinals o (below_top aa) _ ia) (rm.2 _ ia).1⟩
  have δC : V.mem δ c := (ord_mem o cc).1 _ (at_top _ _) _
    ((ord_mem o bb).1 _ (at_top _ _) _ (at_top V δ))
  have δD := w.ordinals o dd _ ((V.mem_succ _ _).mpr (.inl δC))
  have aD := w.ordinals o dd _ ((V.mem_succ _ _).mpr
    (.inl ((ord_mem o cc).1 _ (at_top _ _) _ (at_top V a))))
  have aC : V.mem a c := (ord_mem o cc).1 _ (at_top _ _) _ (at_top V a)
  have rD : V.mem (V.app W a) (V.app W d) :=
    (w.2 _ dd _).mpr ⟨a,(V.mem_succ _ _).mpr (.inl aC),fun _ t => t⟩
  exact ⟨H,h,inc _ hD,inc _ δD,inc _ aD,inc _ rD,rm,read _ (at_top _ _)⟩

/-- The extender must belong to Vδ. At a moving β > δ the ambient
rank V_(β+1) need not contain the hierarchy graph through δ. Test
membership using a shorter hierarchy strictly below δ instead. -/
def ScopedDeltaInside (V : ZFCModel.{0}) (U δ E : V.obj) : Prop :=
  ∃ b, V.mem b δ ∧ ScopedRankInside V U b E

/-- Each bounded rank test has room for its own witnesses by closure
of δ. No closure of the moving rank or of the outer scope is used. -/
theorem native_scoped_delta_inside_iff
    {δ H U E : V.obj} (dh : Inaccessible V δ) (h : levels V δ H)
    (tr : V.isTrans U) (inc : V.sub (V.app H δ) U) :
    ScopedDeltaInside V U δ E ↔ V.mem E (V.app H δ) := by
  have o := dh.1.1
  have lim := inaccessible_no_last_rank dh
  have bounded (b : V.obj) (bd : V.mem b δ) :
      ScopedRankInside V U b E ↔ V.mem E (V.app H b) := by
    have fd : V.mem (nativeRankFour V b) δ := lim _ (lim _ (lim _ (lim _ bd)))
    have small : V.sub (V.app H (nativeRankFour V b)) U :=
      fun x hx => inc _ (h.mono o (at_top _ _) fd x hx)
    obtain ⟨R,r,ru,bu,su,yu,rm,eq⟩ :=
      native_small_actual_rank_witness o h (below_top fd) small
    rw [← eq]
    exact native_scoped_rank_inside_iff tr bu su ru yu rm (ord_mem o bd) r
  constructor
  · rintro ⟨b,bd,hb⟩
    exact h.mono o (at_top _ _) bd _ ((bounded b bd).mp hb)
  · intro he
    obtain ⟨b,bd,sub⟩ := (h.2 _ (at_top _ _) _).mp he
    exact ⟨V.succ b,lim _ bd,(bounded _ (lim _ bd)).mpr
      ((h.2 _ (below_top (lim _ bd)) _).mpr ⟨b,at_top _ _,sub⟩)⟩

/-- The actual scope may be just one level above a successor β.
The same test is exact for every object and all such β. -/
theorem native_scoped_delta_inside_moving_rank
    {θ W β δ H E : V.obj} (o : V.Ordinal θ) (w : levels V θ W)
    (bθ : V.mem (V.succ β) (V.succ θ)) (db : V.mem δ β)
    (dh : Inaccessible V δ) (h : levels V δ H) :
    ScopedDeltaInside V (V.app W (V.succ β)) δ E ↔ V.mem E (V.app H δ) := by
  have dθ := below_le o bθ (below_top db)
  apply native_scoped_delta_inside_iff dh h (w.trans o bθ)
  rw [← w.agree h o (below_top dθ) (at_top _ _)]
  exact w.mono o bθ (below_top db)

end IU13B1.RankClock.Rule5
