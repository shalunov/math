import IUActualSurvivalFrame

/-! A single formula for all internally witnessed blocks. Its only
parameters are the free variables of the supplied class test. -/

noncomputable section
namespace IU.CardinalFoundation.Survival.Frame
open FirstOrder FirstOrder.Language Relative ZFSet
universe u

variable {I : Type} {C : ∀ W : World.{u}, Val I W → ZFSet.{u} → Prop}
  {a d t r q : Fn.{u} I}

/-- The function test checks the support as well as existence and
uniqueness. Thus any value in a candidate graph is in its proposed range. -/
theorem DP.isFunc (hd : DF d) (hr : DF r) (hq : DF q) :
    DP (I := I) (fun W v => ZFSet.IsFunc (d W v) (r W v) (q W v)) := by
  have z := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have x := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have support : DP (I := I) (fun W v => ∀ b ∈ q W v,
      ∃ i ∈ d W v, ∃ j ∈ r W v, b = pair i j) := by
    apply DP.ball hq
    apply DP.bex hd.up
    apply DP.bex hr.up.up
    exact z.up.up.eq (x.up.pair y)
  have rows : DP (I := I) (fun W v => ∀ i ∈ d W v, ∃ j ∈ r W v,
      pair i j ∈ q W v ∧ ∀ k ∈ r W v, pair i k ∈ q W v → k = j) := by
    apply DP.ball hd
    apply DP.bex hr.up
    refine ((z.up.pair x).mem hq.up.up).and ?_
    apply DP.ball hr.up.up
    exact ((z.up.up.pair y).mem hq.up.up.up).imp (y.eq x.up)
  apply (support.and rows).congr
  intro W v
  constructor
  · rintro ⟨s,f⟩
    have sub : q W v ⊆ ZFSet.prod (d W v) (r W v) := fun b hb => mem_prod.mpr (s b hb)
    refine ⟨sub,fun i hi => ?_⟩
    obtain ⟨j,_,hj,u⟩ := f i hi
    exact ⟨j,hj,fun k hk => u k (pair_mem_prod.mp (sub hk)).2 hk⟩
  · rintro ⟨s,f⟩
    refine ⟨fun _ hb => mem_prod.mp (s hb),fun i hi => ?_⟩
    obtain ⟨j,hj,u⟩ := f i hi
    exact ⟨j,(pair_mem_prod.mp (s hj)).2,hj,fun k _ => u k⟩

def blockTest (A D T R Q : ZFSet.{u}) (K : ZFSet.{u} → Prop) : Prop :=
  T.IsOrdinal ∧ ZFSet.IsFunc D R Q ∧
    (∀ z ∈ R, A ∈ z ∧ z ∈ T ∧ K z ∧ ∃ i ∈ D, pair i z ∈ Q) ∧
    (∀ i ∈ D, ∀ j ∈ D, i ∈ j → ∀ x ∈ R, ∀ y ∈ R,
      pair i x ∈ Q → pair j y ∈ Q → x ∈ y)

theorem DP.blockTest (ha : DF a) (hd : DF d) (ht : DF t) (hr : DF r) (hq : DF q)
    (h : ClassTest C) : DP (I := I) (fun W v =>
    Frame.blockTest (a W v) (d W v) (t W v) (r W v) (q W v) (C W v)) := by
  have i := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have j := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have x := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  unfold Frame.blockTest
  refine ht.ordinal.and ((DP.isFunc hd hr hq).and (DP.and ?_ ?_))
  · apply DP.ball hr
    refine (ha.up.mem i).and ((i.mem ht.up).and ((h Sum.inl (.inr 0)).and ?_))
    apply DP.bex hd.up
    exact (j.pair i.up).mem hq.up.up
  · apply DP.ball hd
    apply DP.ball hd.up
    refine (i.up.mem j).imp ?_
    apply DP.ball hr.up.up
    apply DP.ball hr.up.up.up
    exact ((i.up.up.up.pair x.up).mem hq.up.up.up.up).imp
      (((j.up.up.pair y).mem hq.up.up.up.up).imp (x.up.mem y))

/-- An arbitrary passing graph and its named range are literally the graph
and image of an increasing ordinal sequence. This also covers the empty
domain, where support and the range clause force both sets to be empty. -/
theorem blockTest_iff (b δ t : Ordinal.{u}) (R Q : ZFSet.{u}) (K : ZFSet.{u} → Prop) :
    blockTest b.toZFSet δ.toZFSet t.toZFSet R Q K ↔
      ∃ f : Set.Iio δ → Ordinal.{u}, StrictMono f ∧ blockGraph f = Q ∧ blockImage f = R ∧
        ∀ i, b < f i ∧ f i < t ∧ K (f i).toZFSet := by
  have dom (i : Set.Iio δ) := Ordinal.toZFSet_mem_toZFSet_iff.mpr i.prop
  constructor
  · rintro ⟨_,F,h,u⟩
    have vals (i : Set.Iio δ) : ∃ o : Ordinal.{u},
        pair i.val.toZFSet o.toZFSet ∈ Q ∧ o.toZFSet ∈ R ∧ b < o ∧ o < t ∧ K o.toZFSet := by
      obtain ⟨z,hz,_⟩ := F.2 _ (dom i)
      have hr := (pair_mem_prod.mp (F.1 hz)).2
      obtain ⟨lo,hi,hk,_⟩ := h z hr
      obtain ⟨o,ho,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
      exact ⟨o,hz,hr,Ordinal.toZFSet_mem_toZFSet_iff.mp lo,ho,hk⟩
    choose f hf using vals
    have same (i : Set.Iio δ) {z} (hz : pair i.val.toZFSet z ∈ Q) : (f i).toZFSet = z :=
      (F.2 _ (dom i)).unique (hf i).1 hz
    refine ⟨f,?_,?_,?_,fun i => (hf i).2.2⟩
    · intro i j ij
      exact Ordinal.toZFSet_mem_toZFSet_iff.mp
        (u _ (dom i) _ (dom j) (Ordinal.toZFSet_mem_toZFSet_iff.mpr ij)
          _ (hf i).2.1 _ (hf j).2.1 (hf i).1 (hf j).1)
    · apply ZFSet.ext
      intro e
      constructor
      · intro he
        obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp ((blockGraph_func f).1 he)
        obtain ⟨i,rfl,rfl⟩ := (blockGraph_iff f x y).mp he
        exact (hf i).1
      · intro he
        obtain ⟨x,hx,y,_,rfl⟩ := mem_prod.mp (F.1 he)
        obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        exact (blockGraph_iff _ _ _).mpr ⟨⟨i,hi⟩,rfl,same ⟨i,hi⟩ he⟩
    · apply ZFSet.ext
      intro z
      rw [blockImage_iff]
      constructor
      · rintro ⟨i,rfl⟩
        exact (hf i).2.1
      · intro hz
        obtain ⟨x,hx,k⟩ := (h z hz).2.2.2
        obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        exact ⟨⟨i,hi⟩,same ⟨i,hi⟩ k⟩
  · rintro ⟨f,inc,rfl,rfl,h⟩
    refine ⟨ZFSet.isOrdinal_toZFSet _,blockGraph_func f,?_,?_⟩
    · intro z hz
      obtain ⟨i,rfl⟩ := (blockImage_iff f z).mp hz
      exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (h i).1,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (h i).2.1,(h i).2.2,
        _,dom i,(blockGraph_iff _ _ _).mpr ⟨i,rfl,rfl⟩⟩
    · intro x _ y _ xy z _ w _ p q
      obtain ⟨i,rfl,rfl⟩ := (blockGraph_iff f x z).mp p
      obtain ⟨j,rfl,rfl⟩ := (blockGraph_iff f y w).mp q
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (inc (Ordinal.toZFSet_mem_toZFSet_iff.mp xy))

theorem World.blocks_iff (W : World.{u}) (K : ZFSet.{u} → Prop) :
    (∀ a d : W.X, a.val.IsOrdinal → d.val.IsOrdinal →
      ∃ t r q : W.X, blockTest a.val d.val t.val r.val q.val K) ↔
      Blocks W.X W.θ K := by
  constructor
  · intro h b hb δ hδ
    obtain ⟨t,r,q,e⟩ := h ⟨_,(W.ord b).mpr hb⟩ ⟨_,(W.ord δ).mpr hδ⟩
      (ZFSet.isOrdinal_toZFSet _) (ZFSet.isOrdinal_toZFSet _)
    have ht := e.1
    have test := (blockTest_iff b δ t.val.rank r.val q.val K).mp
      (by rw [ht.toZFSet_rank_eq]; exact e)
    obtain ⟨f,hf,g,m,v⟩ := test
    exact ⟨f,hf,g.symm ▸ q.prop,m.symm ▸ r.prop,_,W.rank_lt t ht,v⟩
  · intro h a d ha hd
    obtain ⟨f,hf,hq,hr,t,ht,v⟩ := h _ (W.rank_lt a ha) _ (W.rank_lt d hd)
    refine ⟨⟨_,(W.ord t).mpr ht⟩,⟨_,hr⟩,⟨_,hq⟩,?_⟩
    have test := (blockTest_iff a.val.rank d.val.rank t (blockImage f) (blockGraph f) K).mpr
      ⟨f,hf,rfl,rfl,v⟩
    rw [ha.toZFSet_rank_eq,hd.toZFSet_rank_eq] at test
    exact test

theorem DP.blocks (h : ClassTest C) :
    DP (I := I) (fun W v => Blocks W.X W.θ (C W v)) := by
  have b := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have d := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have t := DF.var.{u} (I := ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have r := DF.var.{u} (I := (((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have q := DF.var.{u} (I := ((((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  let ι : I → ((((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1 :=
    fun i => .inl (.inl (.inl (.inl (.inl i))))
  have test : ClassTest (I := ((((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1)
      (fun W v => C W (v ∘ ι)) := fun ρ i => h (ρ ∘ ι) i
  have u := DP.blockTest (C := fun W v => C W (v ∘ ι)) b.up.up.up.up d.up.up.up t.up.up r.up q @test
  exact ((b.up.ordinal.imp (d.ordinal.imp u.ex.ex.ex)).all.all).congr
    fun W v => W.blocks_iff (C W v)

end IU.CardinalFoundation.Survival.Frame
