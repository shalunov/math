import IU11122AtomTierWeights

set_option maxHeartbeats 8500000
set_option maxRecDepth 3200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S c η T I f E U W C n e q : V.obj} {m : N V}

/-- The index n is a prefix of the roster domain I. Use only
graph witnesses in the consequent, including the measured event. -/
def TierPrefix (V : ZFCModel.{0}) (I W U η n : V.obj) :=
  V.sub n I → ∃ w a b, V.atPair W n w ∧ V.atPair U n a ∧ V.atPair η a b ∧ V.sub w b

theorem dTierPrefix (V : ZFCModel.{0}) (I W U η n : Nat) :
    V.D (fun s => TierPrefix V (s I) (s W) (s U) (s η) (s n)) := by
  unfold TierPrefix
  int16410

/-- The mass bound holds at every internal prefix contained in I.
The inductive formula has no external sequence or cardinality test. -/
theorem tier_prefix_mass (pr : Probability V.toSets S c η) (hm : 0 < m)
    (mw : V.Map W V.omega C) (wt : ∀ k : N V, Weight k m (V.app W k.val))
    (me : V.Map E V.omega c) (ap : Apart V E) (pref : Prefixes V c E U)
    (heavy : ∀ i, V.mem i V.omega → V.mem i I → V.mem (frac 1 m) (V.app η (V.app E i))) :
    ∀ n, V.mem n V.omega → V.sub n I → V.sub (V.app W n) (V.app η (V.app U n)) := by
  obtain ⟨_,map⟩ := pr.2.1
  have test (n) (mn : V.mem n V.omega) : TierPrefix V I W U η n ↔
      (V.sub n I → V.sub (V.app W n) (V.app η (V.app U n))) := by
    constructor
    · intro h sub
      obtain ⟨w,a,b,nw,na,ab,le⟩ := h sub
      rw [map_at mw nw,map_at pref.1 na,map_at map ab]
      exact le
    intro h sub
    have row := pref.1.2 _ mn
    exact ⟨_,_,_,(mw.2 _ mn).2,row.2,(map.2 _ row.1).2,h sub⟩
  have ind := V.induct (push I (push W (push U (V.env η))))
    (fun s => TierPrefix V (s 1) (s 2) (s 3) (s 4) (s 0)) (dTierPrefix V 1 2 3 4 0)
  have all : ∀ n, V.mem n V.omega → TierPrefix V I W U η n := by
    apply ind
    · apply (test _ V.laws.infinity.1.1).mpr
      intro _
      have wz : V.app W V.empty = V.empty := weight_zero hm (wt 0)
      rw [wz,pref.2.1,pr.2.2.2.1]
      exact fun _ h => h
    intro n mn ih
    apply (test _ (V.laws.infinity.1.2 _ mn)).mpr
    intro sub
    have ni := sub _ ((V.mem_succ n n).mpr (.inr rfl))
    have small : V.sub n I := fun i hi => sub _ ((V.mem_succ _ _).mpr (.inl hi))
    exact tier_mass_step pr hm wt me ap pref ⟨n,mn⟩ (heavy n mn ni) ((test n mn).mp ih small)
  exact fun n mn => (test n mn).mp (all n mn)

/-- At length m+1, the weight cut contains the rational 1. The
probability of any measurable event is bounded by the unit cut. -/
theorem no_heavy_list (pr : Probability V.toSets S c η) (m : N V) (hm : 0 < m)
    (me : V.Map E V.omega c) (ap : Apart V E)
    (heavy : ∀ i, V.mem i V.omega → V.mem i (V.succ m.val) →
      V.mem (frac 1 m) (V.app η (V.app E i))) : False := by
  obtain ⟨_,W,mw,wt⟩ := tier_weight_graph m hm
  obtain ⟨U,pref,_⟩ := measurable_prefixes pr.1 me
  have sn := V.laws.infinity.1.2 _ m.num
  have bound := tier_prefix_mass pr hm mw wt me ap pref heavy _ sn (fun _ h => h)
  have ma := (pref.1.2 _ sn).1
  have mono := measure_mono pr ma pr.1.2.1 ((V.laws.power_spec _ _).mp (pr.1.1 _ ma))
  have one : V.mem (frac 1 1) (V.app W (V.succ m.val)) := by
    rw [← next_val]
    apply (wt (m+1) _).mpr
    refine ⟨positive N.one_pos N.one_pos,(frac_lt (A := 1) (C := m+1) N.one_pos hm).mpr ?_⟩
    rw [one_mul,mul_one]
    exact plus_incr _ N.one_pos
  have full := mono _ (bound _ one)
  have lt : RatLT V.toSets (frac 1 1) (frac 1 1) := ((pr.2.2.2.2.1 _).mp full).2
  exact lt_irrefl _ ((frac_lt N.one_pos N.one_pos).mp lt)

end
end IU11122
