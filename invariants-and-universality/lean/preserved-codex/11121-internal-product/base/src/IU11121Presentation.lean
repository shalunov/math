import GroundTransitiveCover16410
import IU11121Ground

/-! The ground carrier and the graph of the *actual* order are sets of
the given model. No property of the generic extension enters here. -/
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing
namespace IU11121.Extension
variable {V : ZFCModel.{0}} {R : Forcing.Order V.toSets}

structure Presentation {V : ZFCModel.{0}} (R : Forcing.Order V.toSets) where
  carrier : V.obj
  edges : V.obj
  valid : ∀ p, V.mem p carrier ↔ R.valid p
  edge : ∀ p q, V.atPair edges p q ↔ Refines R p q

theorem null_iff {x b ν p : V.obj} (pr : Probability V.toSets x b ν) (hp : V.mem p b) :
    V.atPair ν p V.empty ↔ V.app ν p = V.empty := by
  obtain ⟨_,h⟩ := pr.2.1
  exact ⟨map_at h,fun e => e ▸ (h.2 _ hp).2⟩

def modOrder (V : ZFCModel.{0}) (b ν z p q : V.obj) :=
  V.mem p b ∧ ¬ V.atPair ν p z ∧ V.mem q b ∧ ¬ V.atPair ν q z ∧
  ∃ t, (∀ y, V.mem y t ↔ V.mem y p ∧ ¬ V.mem y q) ∧ V.atPair ν t z

theorem mod_iff {x b ν : V.obj} (pr : Probability V.toSets x b ν) (p q : V.obj) :
    modOrder V b ν V.empty p q ↔ Refines (randomOrder V.laws pr) p q := by
  constructor
  · rintro ⟨hp,zp,hq,zq,t,ht,zt⟩
    exact ⟨⟨hp,mt (null_iff pr hp).mpr zp⟩,⟨hq,mt (null_iff pr hq).mpr zq⟩,t,ht,
      (null_iff pr (pr.1.2.2.1 _ _ _ hp hq ht)).mp zt⟩
  · rintro ⟨⟨hp,zp⟩,⟨hq,zq⟩,t,ht,zt⟩
    exact ⟨hp,mt (null_iff pr hp).mp zp,hq,mt (null_iff pr hq).mp zq,t,ht,
      (null_iff pr (pr.1.2.2.1 _ _ _ hp hq ht)).mpr zt⟩

theorem random_code {x b ν : V.obj} (pr : Probability V.toSets x b ν) :
    Nonempty (Presentation (randomOrder V.laws pr)) := by
  obtain ⟨C,hC⟩ := V.cut b (push ν (V.env V.empty)) _ (D.atPair V 1 0 2).neg
  have valid (p : V.obj) : V.mem p C ↔ Positive V.toSets b ν p :=
    (hC p).trans (and_congr_right fun h => not_congr (null_iff pr h))
  have d : V.D (fun s => modOrder V (s 5) (s 6) (s 7) (s 0) (s 1)) := by
    unfold modOrder
    int16410
  obtain ⟨E,hE⟩ := V.relate b b (push b (push ν (V.env V.empty)))
    (fun s => modOrder V (s 2) (s 3) (s 4) (s 0) (s 1)) d
  refine ⟨C,E,valid,?_⟩
  intro p q
  constructor
  · intro e
    obtain ⟨u,v,hu,hv,eq⟩ := hE.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact (mod_iff pr _ _).mp ((hE.2 _ _ hu hv).mp e)
  · intro h
    exact (hE.2 _ _ h.1.1 h.2.1.1).mpr ((mod_iff pr _ _).mpr h)

theorem trans_child {D a x p : V.obj} (t : V.isTrans D) (ha : V.mem a D)
    (e : Entry R p x a) : V.mem x D := by
  obtain ⟨u,_,entry⟩ := e
  have h := t _ ha _ entry
  have s := t _ h _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  exact t _ s _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))

theorem two_in {a b : V.obj} : ∃ D, V.isTrans D ∧ V.mem a D ∧ V.mem b D := by
  obtain ⟨D,h,m⟩ := ground_transitive_cover V (V.pair a b)
  exact ⟨D,h,h _ m _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    h _ m _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

end IU11121.Extension

