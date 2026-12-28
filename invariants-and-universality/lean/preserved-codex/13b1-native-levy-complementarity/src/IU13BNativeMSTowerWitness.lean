import IU13BNativeMSGlobalRank

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def StageSubset (M : ZFCModel.{0}) (Q R A B : M.obj) :=
  M.sub A Q ∧ ∀ a b, M.mem a A → M.mem b A → M.atPair B a b → M.atPair R a b

structure SortedLabelStage (M : ZFCModel.{0}) (κ J i A B X Y p ν : M.obj) : Prop where
  sort : ∃ f, M.Map f A i ∧ M.InjOn f A ∧ M.Onto f A i ∧
    (∀ a b, M.mem a A → M.mem b A → (M.mem (M.app f a) (M.app f b) ↔ M.atPair B a b)) ∧
    ∀ t, M.mem t X → WordReindex M A f t (M.app p t)
  words : ∀ t, M.mem t X ↔ M.Map t i κ
  labels : ∀ t, M.mem t Y ↔ M.Map t A κ
  labelMap : M.Map p X Y
  mass : MeasuresBy M X Y (M.app J i) ν p

theorem countable_label_tower_of_rank {κ U J Q R g VX VP VD L S O X Y P N D : M.obj}
    (hU : Ultra M κ U) (hk : M.Ordinal κ) (hω : M.mem M.omega κ)
    (lm : M.Map L M.omega M.omega)
    (xm : M.Map X M.omega VX)
    (pm : M.Map P M.omega VP)
    (dm : M.Map D M.omega VD)
    (gm : M.Map g Q κ)
    (rk : ∀ a b, M.mem a Q → M.mem b Q → M.atPair R a b → M.mem (M.app g a) (M.app g b))
    (ramsey : ∀ n, M.mem n M.omega → WordRamsey M κ U n (M.app J n))
    (stage : ∀ i, M.mem i M.omega → SortedLabelStage M κ J
      (M.app L i) (M.app S i) (M.app O i) (M.app X i) (M.app Y i) (M.app P i) (M.app N i))
    (sub : ∀ i, M.mem i M.omega → StageSubset M Q R (M.app S i) (M.app O i))
    (pD : ∀ i, M.mem i M.omega →
      M.mem (M.app D i) (M.app N i) ∧ M.sub (M.app D i) (M.app Y i)) :
    ∃ G, M.Map G Q κ ∧ ∀ i, M.mem i M.omega →
      ∃ a, M.mem a (M.app D i) ∧ M.sub a G := by
  obtain ⟨C,hC⟩ := M.cartesian M.omega κ
  let B := M.power (M.power C)
  obtain ⟨E,e⟩ := M.relate M.omega B (push X (push P (M.env D)))
    (fun q => ∃ X P D, M.atPair (q 2) (q 0) X ∧ M.atPair (q 3) (q 0) P ∧
      M.atPair (q 4) (q 0) D ∧ ∀ a, M.mem a (q 1) ↔
        M.mem a X ∧ ∃ b, M.atPair P a b ∧ M.mem b D) (by sets16410)
  change M.Rel M.omega B E (fun i E => ∃ X' P' D', M.atPair X i X' ∧ M.atPair P i P' ∧
    M.atPair D i D' ∧ ∀ a, M.mem a E ↔ M.mem a X' ∧ ∃ b, M.atPair P' a b ∧ M.mem b D') at e
  obtain ⟨W,wm,read⟩ := select e (by
    intro i iw
    obtain ⟨K,hK⟩ := M.cut (M.app X i) (push (M.app P i) (M.env (M.app D i)))
      (fun q => ∃ b, M.atPair (q 1) (q 0) b ∧ M.mem b (q 2)) (by sets16410)
    change ∀ a, M.mem a K ↔ M.mem a (M.app X i) ∧ ∃ b,
      M.atPair (M.app P i) a b ∧ M.mem b (M.app D i) at hK
    refine ⟨K,?_,_,_,_,(xm.2 _ iw).2,(pm.2 _ iw).2,(dm.2 _ iw).2,hK⟩
    apply (M.laws.power_spec _ _).mpr
    intro a ha
    have t := ((stage _ iw).words _).mp ((hK _).mp ha).1
    apply (M.laws.power_spec _ _).mpr
    intro z hz
    obtain ⟨x',y',xi,yk,rfl⟩ := (supportMap_iff.mpr t).1 _ hz
    exact (hC _).mpr ⟨_,_,M.omega_ord.1 _ (lm.2 _ iw).1 _ xi,yk,rfl⟩)
  have back i (iw : M.mem i M.omega) a : M.mem a (M.app W i) ↔
      M.mem a (M.app X i) ∧ ∃ b, M.atPair (M.app P i) a b ∧ M.mem b (M.app D i) := by
    obtain ⟨X',P',D',x,p,d,h⟩ := read _ iw
    rw [←map_at xm x,←map_at pm p,←map_at dm d] at h
    exact h _
  have pos i (iw : M.mem i M.omega) : M.mem (M.app W i) (M.app J (M.app L i)) :=
    ((stage _ iw).mass _ _ (pD _ iw).2 (back _ iw)).mpr (pD _ iw).1
  obtain ⟨H,hH,good⟩ := simultaneous_word_ramsey hU hω lm wm ramsey pos
  obtain ⟨G,mG,rank⟩ := rank_in_positive_set hU hk hH gm rk
  refine ⟨G,⟨mG.1,fun a aq => ⟨hU.sets _ hH _ (mG.2 _ aq).1,(mG.2 _ aq).2⟩⟩,fun i iw => ?_⟩
  have li := (lm.2 _ iw).1
  obtain ⟨f,fm,fi,fo,order,pr⟩ := (stage _ iw).sort
  obtain ⟨t,tm,ti,th,tr⟩ := sorted_word_from_rank mG (hU.sets _ hH) rank
    (M.omega_ord.2.1 _ li) (sub _ iw).1 fm fi fo order (sub _ iw).2
  obtain ⟨tx,a,pa,pD'⟩ := (back _ iw t).mp (good _ iw _ tm ti th)
  refine ⟨a,pD',fun z hz => ?_⟩
  have st := stage _ iw
  have ay := (pair_domain st.labelMap pa).2
  have am := (st.labels _).mp ay
  obtain ⟨b,bq,rfl⟩ := am.1 _ hz
  have e := (map_at st.labelMap pa).symm
  rw [e,pr _ tx _ bq,tr _ bq]
  exact (mG.2 _ ((sub _ iw).1 _ bq)).2

end IU13B1.Large
