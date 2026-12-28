import IU13BNativeMSTowerWitness

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def DefRankTest (M : ZFCModel.{0}) (R t : M.obj) :=
  ∀ a b i j, M.atPair R a b → M.atPair t a i → M.atPair t b j → M.mem i j

theorem stage_rank_test_positive {κ J i A B X Y p ν D : M.obj}
    (st : SortedLabelStage M κ J i A B X Y p ν)
    (fil : PowerFilter M X (M.app J i)) (scope : PowerScope M i κ (M.app J i))
    (inc : LargePred M (M.app J i) (IncreasingWord M i))
    (dom : ∀ a b, M.atPair B a b → M.mem a A ∧ M.mem b A)
    (test : ∀ t, M.mem t D ↔ M.mem t Y ∧ DefRankTest M B t) : M.mem D ν := by
  obtain ⟨C,hC⟩ := M.cut X (push p (M.env D))
    (fun q => ∃ b, M.atPair (q 1) (q 0) b ∧ M.mem b (q 2)) (by sets16410)
  change ∀ a, M.mem a C ↔ M.mem a X ∧ ∃ b, M.atPair p a b ∧ M.mem b D at hC
  apply (st.mass _ _ (fun a ad => ((test a).mp ad).1) hC).mp
  obtain ⟨Z,hm,q⟩ := inc
  apply fil.2.2 _ _ hm ?_ (fun a ac => ((hC a).mp ac).1)
  intro t tz
  have tx := (st.words _).mpr (scope _ _ hm tz)
  have py := (st.labelMap.2 _ tx).1
  have m := (st.labels _).mp py
  obtain ⟨f,fm,_,_,ord,read⟩ := st.sort
  refine (hC _).mpr ⟨tx,_,(st.labelMap.2 _ tx).2,(test _).mpr ⟨py,?_⟩⟩
  intro a b i j ab pa pb
  obtain ⟨aA,bA⟩ := dom _ _ ab
  rw [←map_at m pa,←map_at m pb,read _ tx _ aA,read _ tx _ bA]
  exact q _ tz _ _ (fm.2 _ bA).1 ((ord _ _ aA bA).mpr ab)

def CountableLabelComplete (M : ZFCModel.{0}) (κ Q Y N : M.obj) :=
  ∀ V D, M.Map D M.omega V →
    (∀ i, M.mem i M.omega → M.mem (M.app D i) (M.app N i) ∧
      M.sub (M.app D i) (M.app Y i)) →
    ∃ G, M.Map G Q κ ∧ ∀ i, M.mem i M.omega →
      ∃ a, M.mem a (M.app D i) ∧ M.sub a G

theorem rank_of_label_tower_complete {κ J Q R V VO L S O X Y P N : M.obj}
    (om : M.Map O M.omega VO) (ym : M.Map Y M.omega V)
    (stage : ∀ i, M.mem i M.omega → SortedLabelStage M κ J
      (M.app L i) (M.app S i) (M.app O i) (M.app X i) (M.app Y i) (M.app P i) (M.app N i))
    (power : ∀ i, M.mem i M.omega →
      PowerFilter M (M.app X i) (M.app J (M.app L i)) ∧ PowerScope M (M.app L i) κ (M.app J (M.app L i)) ∧
      LargePred M (M.app J (M.app L i)) (IncreasingWord M (M.app L i)))
    (dom : ∀ i a b, M.mem i M.omega → M.atPair (M.app O i) a b →
      M.mem a (M.app S i) ∧ M.mem b (M.app S i))
    (cover : ∀ a b, M.mem a Q → M.mem b Q → M.atPair R a b →
      ∃ i, M.mem i M.omega ∧ M.atPair (M.app O i) a b)
    (complete : CountableLabelComplete M κ Q Y N) :
    ∃ g, M.Map g Q κ ∧ ∀ a b, M.mem a Q → M.mem b Q → M.atPair R a b →
      M.mem (M.app g a) (M.app g b) := by
  let B := M.power (M.sUnion V)
  obtain ⟨E,e⟩ := M.relate M.omega B (push Y (M.env O))
    (fun q => ∃ Y O, M.atPair (q 2) (q 0) Y ∧ M.atPair (q 3) (q 0) O ∧
      ∀ t, M.mem t (q 1) ↔ M.mem t Y ∧ DefRankTest M O t)
    (by unfold DefRankTest; sets16410)
  change M.Rel M.omega B E (fun i D => ∃ Y' O', M.atPair Y i Y' ∧
    M.atPair O i O' ∧ ∀ t, M.mem t D ↔ M.mem t Y' ∧ DefRankTest M O' t) at e
  obtain ⟨D,dm,read⟩ := select e (by
    intro i iw
    obtain ⟨D,h⟩ := M.cut (M.app Y i) (M.env (M.app O i))
      (fun q => DefRankTest M (q 1) (q 0)) (by unfold DefRankTest; sets16410)
    change ∀ t, M.mem t D ↔ M.mem t (M.app Y i) ∧ DefRankTest M (M.app O i) t at h
    refine ⟨D,(M.laws.power_spec _ _).mpr ?_,_,_,(ym.2 _ iw).2,(om.2 _ iw).2,h⟩
    exact fun t td => (M.laws.union_spec _ _).mpr
      ⟨_,(ym.2 _ iw).1,((h _).mp td).1⟩)
  have exactTest i (iw : M.mem i M.omega) t :
      M.mem t (M.app D i) ↔ M.mem t (M.app Y i) ∧ DefRankTest M (M.app O i) t := by
    obtain ⟨a,b,p,q,h⟩ := read _ iw
    rw [←map_at ym p,←map_at om q] at h
    exact h _
  have tests i (iw : M.mem i M.omega) : M.mem (M.app D i) (M.app N i) ∧
      M.sub (M.app D i) (M.app Y i) := by
    obtain ⟨fil,scope,inc⟩ := power _ iw
    exact ⟨stage_rank_test_positive (stage _ iw) fil scope inc (fun a b => dom _ a b iw) (exactTest _ iw),
      fun t td => ((exactTest _ iw t).mp td).1⟩
  obtain ⟨g,gm,read⟩ := complete _ _ dm tests
  refine ⟨g,gm,fun a b aq bq ab => ?_⟩
  obtain ⟨i,iw,e'⟩ := cover _ _ aq bq ab
  obtain ⟨t,td,tg⟩ := read _ iw
  obtain ⟨ty,rank⟩ := (exactTest _ iw t).mp td
  have tm := ((stage _ iw).labels _).mp ty
  obtain ⟨ai,bi⟩ := dom _ _ _ iw e'
  have xa := (tm.2 _ ai).2
  have xb := (tm.2 _ bi).2
  have h := rank _ _ _ _ e' xa xb
  rw [←map_at gm (tg _ xa),←map_at gm (tg _ xb)] at h
  exact h

end IU13B1.Large
