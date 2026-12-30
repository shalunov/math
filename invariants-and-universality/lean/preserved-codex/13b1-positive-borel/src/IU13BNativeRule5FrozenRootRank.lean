import IU13BNativeRule5FrozenGraphs

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

open _root_.IU13B1.RankClock.Rule5.Frame

private theorem child_tags (V : ZFCModel.{0}) :
    V.mem (tag V 5) (child V) ∧ V.mem (tag V 6) (child V) ∧ V.mem (tag V 7) (child V) :=
  ⟨(V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
      (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,
    (V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
      (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
    (V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
      (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩⟩


/-- Read the rank of a raw root from the actual certificate in its
syntax record. Each of the three decoder edges strictly decreases it. -/
theorem frozen_root_rank {P Raw EL ER ML MR Mk Fl Fr Bdy : V.obj}
    (sy : Syntax V P Raw) (rd : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy) :
    ∃ K, V.Map K Raw V.omega ∧
      ∀ c d, V.mem c Raw → V.mem d Raw →
        (V.atPair Fl c d ∨ V.atPair Fr c d ∨ V.atPair Bdy c d) →
        V.mem (V.app K d) (V.app K c) := by
  obtain ⟨K,rel⟩ := V.relate Raw V.omega (V.env V.empty)
    (fun s => ∃ e k i p, p = V.ordered e k ∧ s 0 = V.ordered p i ∧ V.atPair k i (s 1))
    (by sets16410)
  change V.Rel Raw V.omega K (fun c n => ∃ e k i p,
    p = V.ordered e k ∧ c = V.ordered p i ∧ V.atPair k i n) at rel
  have km := (rel.map (by
    intro c cr
    obtain ⟨e,k,i,_,m,iw,rfl,_⟩ := (sy.2 _).mp cr
    refine ⟨_,(m.2 _ iw).1,⟨e,k,i,_,rfl,rfl,(m.2 _ iw).2⟩,?_⟩
    rintro n _ ⟨e',k',i',_,rfl,eq,read⟩
    obtain ⟨eq',rfl⟩ := ordered_inj (M:=V) eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq'
    exact (map_at m read).symm)).1
  have rootRank {e k i} (cr : V.mem (raw V e k i) Raw) :
      V.atPair k i (V.app K (raw V e k i)) := by
    obtain ⟨e',k',i',_,rfl,eq,read⟩ :=
      (rel.2 _ _ cr (km.2 _ cr).1).mp (km.2 _ cr).2
    obtain ⟨eq',rfl⟩ := ordered_inj (M:=V) eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq'
    exact read
  refine ⟨K,km,?_⟩
  intro c d cr dr h
  obtain ⟨e,k,i,_,_,_,rfl,rk,_⟩ := (sy.2 _).mp cr
  have step {t} (tch : V.mem t (child V)) (childAt : rootChild V (raw V e k i) t d) :
      V.mem (V.app K d) (V.app K (raw V e k i)) := by
    obtain ⟨j,rfl,p⟩ := root_child_iff.mp childAt
    exact rk _ _ _ _ _ tch p (rootRank cr) (rootRank dr)
  obtain ⟨_,_,_,_,_,fl,fr,bd⟩ := rd
  rcases h with l|r|b
  · exact step (child_tags V).1 ((fl.2 _ _ cr dr).mp l)
  · exact step (child_tags V).2.1 ((fr.2 _ _ cr dr).mp r)
  · exact step (child_tags V).2.2 ((bd.2 _ _ cr dr).mp b)

end IU13B1.RankClock.Rule5.Scope
