import IU11122Dyadic
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

def Segment (V : ZFCModel.{0}) (f i k a : V.obj) : Prop :=
  ∀ z, V.mem z a ↔ ∃ n w, V.mem n k ∧ ¬ V.mem n i ∧ V.atPair f n w ∧ V.mem z w

theorem segment_iff (mf : V.Map f V.omega b) (sk : V.sub k V.omega) :
    Segment V f i k a ↔
      ∀ z, V.mem z a ↔ ∃ n, V.mem n k ∧ ¬ V.mem n i ∧ V.mem z (V.app f n) := by
  refine forall_congr' fun z => iff_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨n,w,hn,ni,fw,zw⟩
    exact ⟨n,hn,ni,(map_at mf fw).symm ▸ zw⟩
  · rintro ⟨n,hn,ni,zw⟩
    exact ⟨n,_,hn,ni,(mf.2 _ (sk _ hn)).2,zw⟩

theorem masked (sig : Sigma V.toSets x b) (mf : V.Map f V.omega b) (i k : V.obj) :
    ∃ g, V.Map g V.omega b ∧ ∀ n, V.mem n V.omega → ∀ z,
      V.mem z (V.app g n) ↔ V.mem n k ∧ ¬ V.mem n i ∧ V.mem z (V.app f n) := by
  obtain ⟨R,hR⟩ := V.relate V.omega b (push i (push k (push f (V.env V.empty))))
    (fun s => ((V.mem (s 0) (s 3) ∧ ¬ V.mem (s 0) (s 2)) ∧ V.atPair (s 4) (s 0) (s 1)) ∨
      (¬ (V.mem (s 0) (s 3) ∧ ¬ V.mem (s 0) (s 2)) ∧ s 1 = s 5)) (by int16410)
  have em : V.mem V.empty b := sig.2.2.1 _ _ _ sig.2.1 sig.2.1
    (fun z => ⟨fun h => (V.laws.empty_spec _ h).elim,fun h => (h.2 h.1).elim⟩)
  obtain ⟨g,mg,sel⟩ := select hR (by
    intro n hn
    by_cases h : V.mem n k ∧ ¬ V.mem n i
    · exact ⟨_,(mf.2 _ hn).1,.inl ⟨h,(mf.2 _ hn).2⟩⟩
    · exact ⟨_,em,.inr ⟨h,rfl⟩⟩)
  refine ⟨g,mg,?_⟩
  intro n hn z
  rcases sel n hn with ⟨⟨m,l⟩,fg⟩|⟨no,eq⟩
  · have e : V.app f n = V.app g n := map_at mf fg
    rw [e]
    exact ⟨fun h => ⟨m,l,h⟩,fun h => h.2.2⟩
  · change V.app g n = V.empty at eq
    rw [eq]
    exact iff_of_false (V.laws.empty_spec _) (fun h => no ⟨h.1,h.2.1⟩)

theorem segment_event (sig : Sigma V.toSets x b) (mf : V.Map f V.omega b)
    (i : V.obj) (sk : V.sub k V.omega) : ∃ a, V.mem a b ∧ Segment V f i k a := by
  obtain ⟨g,mg,h⟩ := masked sig mf i k
  obtain ⟨a,ma,un⟩ := union_event (V := V) sig mg
  refine ⟨a,ma,(segment_iff mf sk).mpr ?_⟩
  intro z
  rw [un z]
  exact ⟨fun ⟨n,hn,l⟩ => ⟨n,(h n hn z).mp l⟩,
    fun ⟨n,m,l⟩ => ⟨n,sk _ m,(h n (sk _ m) z).mpr ⟨m,l⟩⟩⟩

def Budgeted (V : ZFCModel.{0}) (μ d f : V.obj) :=
  ∀ n, V.mem n V.omega → Small V μ (V.app f n) (V.app d (V.succ n))

theorem finite_budget (pr : Probability V.toSets x b μ)
    (mf : V.Map f V.omega b) (dy : Dyadic V d) (budget : Budgeted V μ d f)
    (hi : V.mem i V.omega) (hk : V.mem k V.omega)
    (ma : V.mem a b) (seg : Segment V f i k a) : Small V μ a (V.app d i) := by
  have sk := V.omega_ord.1 k hk
  have outside (l t) (hl : V.mem l V.omega) (notin : ¬ V.mem l k) (sg : Segment V f l k t) :
      Small V μ t (V.app d l) := by
    let K : N V := ⟨k,hk⟩
    let L : N V := ⟨l,hl⟩
    have sub := N.sub.mp (show K ≤ L from
      le_of_not_gt fun lt => notin (N.lt.mp lt))
    have em : t = V.empty := empty_bound (V := V) (by
      intro z hz
      obtain ⟨n,hn,nn,_⟩ := ((segment_iff mf sk).mp sg z).mp hz
      exact (nn (sub _ hn)).elim)
    unfold Small
    rw [em,pr.2.2.2.1]
    exact V.laws.empty_spec _
  by_contra bad
  obtain ⟨_,mu⟩ := pr.2.1
  obtain ⟨S,hS⟩ := V.cut k (push b (push f (push d (push μ (push k (V.env V.one))))))
    (fun z => ∃ t m v q, V.mem t (z 1) ∧ Segment V (z 2) (z 0) (z 5) t ∧
      V.atPair (z 3) (z 0) m ∧ V.atPair (z 4) t v ∧ q = V.ordered (z 6) m ∧ V.mem q v)
    (by unfold Segment; int16410)
  have fail (l t) (hl : V.mem l k) (mt : V.mem t b) (sg : Segment V f l k t)
      (no : ¬ Small V μ t (V.app d l)) : V.mem l S :=
    (hS _).mpr ⟨hl,t,_,_,_,mt,sg,(dy.map.2 _ (sk _ hl)).2,(mu.2 _ mt).2,rfl,
      Classical.byContradiction no⟩
  have ik : V.mem i k := Classical.byContradiction fun no => bad (outside i a hi no seg)
  obtain ⟨l,hl,ls,top⟩ := bounded_last V S hk ⟨i,ik,fail i a ik ma seg bad⟩
  obtain ⟨_,t,m,v,q,_,sg,lm,tv,eq,qv⟩ := (hS _).mp ls
  have ln := sk _ hl
  have sn := V.laws.infinity.1.2 _ ln
  obtain ⟨w,mw,sw⟩ := segment_event pr.1 mf (V.succ l) sk
  have bound : Small V μ w (V.app d (V.succ l)) := by
    by_cases p : V.mem (V.succ l) k
    · exact Classical.byContradiction fun no => top _ p (fail _ w p mw sw no)
        ((V.mem_succ _ _).mpr (.inr rfl))
    exact outside _ _ sn p sw
  have un : UnionOf V.toSets (V.app f l) w t := by
    intro z
    rw [(segment_iff mf sk).mp sg z,(segment_iff mf sk).mp sw z]
    constructor
    · rintro ⟨n,hn,nn,hz⟩
      by_cases e : n = l
      · exact .inl (e ▸ hz)
      exact .inr ⟨n,hn,fun h => ((V.mem_succ _ _).mp h).elim nn e,hz⟩
    · rintro (h|⟨n,hn,nn,hz⟩)
      · exact ⟨l,hl,not_self V _,h⟩
      exact ⟨n,hn,fun h => nn ((V.mem_succ _ _).mpr (.inl h)),hz⟩
  let L : N V := ⟨l,ln⟩
  have step : (dy.width L + dy.width L).val = V.app d (V.succ l) := by
    rw [← dy.step]
    change V.app d (L+1).val = _
    rw [next_val]
    rfl
  have sm := small_cup pr (mf.2 _ ln).1 mw un (dy.pos L)
    (step.symm ▸ budget _ ln) (step.symm ▸ bound)
  have dm : V.app d l = m := map_at dy.map lm
  have vt : V.app μ t = v := map_at mu tv
  change q = V.ordered V.one m at eq
  subst q m v
  exact sm qv

end
end IU11122
