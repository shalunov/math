import IU11122CoverUnions

set_option maxHeartbeats 8000000
set_option maxRecDepth 3200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j x b μ d S c F ν e t y u v w z p q r s l i n : V.obj}
variable {A B C U K H E G T : V.obj}

/-- Only the part of e outside u is newly covered. The existing
measure_mono proves the comparison for the difference by additivity
and the additive identity for the empty cut. -/
theorem cover_step_cost (pr : Probability V.toSets S c ν)
    (mu : V.mem u c) (me : V.mem e c) (mv : V.mem v c)
    (un : UnionOf V.toSets u e v) (cs : Cut V.toSets s) (ct : Cut V.toSets t)
    (ad : Add V.toSets s (V.app ν e) t) (prev : V.sub (V.app ν u) s) :
    V.sub (V.app ν v) t := by
  obtain ⟨w,dif⟩ := difference V.laws e u
  have mw := pr.1.2.2.1 _ _ _ me mu dif
  have dis : Disjoint V.toSets u w := fun y m h => ((dif y).mp h).2 m
  have split : UnionOf V.toSets u w v := by
    intro y
    rw [un y,dif y]
    tauto
  have add := pr.2.2.2.2.2.1 _ _ _ mu mw dis split
  have small := measure_mono pr mw me (fun y h => ((dif y).mp h).1)
  have cut := pr.2.2.1
  exact add_mono (cut _ mu) (cut _ mw) (cut _ mv) cs (cut _ me) ct add ad prev small

/-- A guarded statement for induction on the model's entire omega. -/
def PrefixChargeBound (V : ZFCModel.{0}) (ν f s n : V.obj) :=
  ∃ u a t, V.atPair f n u ∧ V.atPair ν u a ∧ V.atPair s n t ∧ V.sub a t

theorem dPrefixChargeBound (V : ZFCModel.{0}) (ν f s n : Nat) :
    V.D (fun z => PrefixChargeBound V (z ν) (z f) (z s) (z n)) := by
  unfold PrefixChargeBound
  int16410

theorem prefix_charge_bound {f : V.obj} (pr : Probability V.toSets S c ν)
    (mE : V.Map E V.omega c) (pref : Prefixes V c E f) (tot : Totals V ν E s) :
    ∀ n, V.mem n V.omega → V.sub (V.app ν (V.app f n)) (V.app s n) := by
  obtain ⟨_,mν⟩ := pr.2.1
  obtain ⟨_,ms⟩ := tot.1
  have test (n) (mn : V.mem n V.omega) : PrefixChargeBound V ν f s n ↔
      V.sub (V.app ν (V.app f n)) (V.app s n) := by
    constructor
    · rintro ⟨u,a,t,fu,ua,st,le⟩
      rw [map_at pref.1 fu,map_at mν ua,map_at ms st]
      exact le
    intro le
    have row := pref.1.2 _ mn
    exact ⟨_,_,_,row.2,(mν.2 _ row.1).2,(ms.2 _ mn).2,le⟩
  have ind := V.induct (push ν (push f (V.env s)))
    (fun z => PrefixChargeBound V (z 1) (z 2) (z 3) (z 0)) (dPrefixChargeBound V 1 2 3 0)
  have alln : ∀ n, V.mem n V.omega → PrefixChargeBound V ν f s n := by
    apply ind
    · apply (test _ V.laws.infinity.1.1).mpr
      rw [pref.2.1,pr.2.2.2.1,tot.2.1]
      exact fun _ h => h
    intro n mn ih
    have sn := V.laws.infinity.1.2 _ mn
    apply (test _ sn).mpr
    exact cover_step_cost pr (pref.1.2 _ mn).1 (mE.2 _ mn).1 (pref.1.2 _ sn).1
      (pref.2.2 _ mn) (tot.2.2 _ mn).1 (tot.2.2 _ sn).1 (tot.2.2 _ mn).2
      ((test n mn).mp ih)
  exact fun n mn => (test n mn).mp (alln n mn)

/-- Increasing continuity is applied to the running unions, without
requiring the given decoded events themselves to increase. -/
theorem open_cover_reaches (pr : Probability V.toSets S c ν)
    (hA : V.mem A c) (cov : OpenCover V K H c A p E) (tot : Totals V ν E s)
    (mr : V.mem r (V.app ν A)) : ∃ n, V.mem n V.omega ∧ V.mem r (V.app s n) := by
  have mE := cov.1.2.1
  obtain ⟨B,mB,un,sub⟩ := open_cover_union pr.1 cov
  obtain ⟨f,pref,_⟩ := measurable_prefixes pr.1 mE
  have mb := measure_mono pr hA mB sub _ mr
  have cont := pr.2.2.2.2.2.2 f B pref.1 pref.increasing (pref.union mE un) r
  obtain ⟨n,mn,mem⟩ := cont.mp mb
  exact ⟨n,mn,prefix_charge_bound pr mE pref tot n mn r mem⟩

/-- Select one larger rational in the probability cut before considering
any cover. Only the witnessing prefix can depend on the cover. -/
theorem probability_le_open_cover_cost
    (P : BinaryPushforward V j x b μ d S c F ν)
    (prices : RationalOpenPrices V x b μ S c F ν U K H T G)
    (hA : V.mem A c) (hU : V.sub A U) : V.sub (V.app ν A) (V.app G A) := by
  intro q mq
  have cut := P.prob.2.2.1 A hA
  obtain ⟨pq,r,mr,qr⟩ := cut.2.1 q mq
  have cost := (prices.price A hU).2.2.2
  exact (cost q).mpr ⟨pq,r,(cut.2.1 r mr).1,qr,fun _ _ _ cov tot =>
    open_cover_reaches P.prob hA cov tot mr⟩

end
end IU11122
