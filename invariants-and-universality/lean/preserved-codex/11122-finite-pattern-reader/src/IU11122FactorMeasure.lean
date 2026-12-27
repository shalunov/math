import IU11122CutBank

/-! The factor probability is constructed on the chosen projection. -/
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

def PushLaw (V : ZFCModel.{0}) (x b μ c r ν : V.obj) :=
  ∀ a u, V.mem a c → V.mem u b → Pre V.toSets x r a u → V.app ν a = V.app μ u

theorem push_map (pr : Probability V.toSets x b μ) (mr : Meas V.toSets x b y c r) :
    ∃ ν, (∃ o, V.Map ν c o) ∧ PushLaw V x b μ c r ν := by
  obtain ⟨o,mo⟩ := pr.2.1
  obtain ⟨R,hR⟩ := V.relate c o (push b (push μ (push x (V.env r))))
    (fun z => ∃ w, V.mem w (z 2) ∧ Pull V (z 4) (z 5) (z 0) w ∧ V.atPair (z 3) w (z 1))
    (by apply D.some; exact (D.atom V 0 6).both ((dPull V 8 9 1 0).both (D.atPair V 7 0 2)))
  obtain ⟨ν,mν,sel⟩ := select hR (by
    intro a ha
    obtain ⟨w,hw,pw⟩ := mr.2 _ ha
    exact ⟨_,(mo.2 w hw).1,w,hw,(pull_iff mr.1).mpr pw,(mo.2 w hw).2⟩)
  refine ⟨ν,⟨o,mν⟩,?_⟩
  intro a u ha _ pu
  obtain ⟨w,_,pw,h⟩ := sel _ ha
  have pre : Pre V.toSets x r a w := (pull_iff mr.1).mp pw
  have eq := V.laws.ext w u fun i => (pre i).trans (pu i).symm
  rw [← eq]
  exact (map_at mo h).symm

theorem push_probability (pr : Probability V.toSets x b μ) (sig : Sigma V.toSets y c)
    (mr : Meas V.toSets x b y c r) :
    ∃ ν, Probability V.toSets y c ν ∧ PushLaw V x b μ c r ν := by
  obtain ⟨ν,mν,pushν⟩ := push_map pr mr
  have em {u v : V.obj} (sy : Sigma V.toSets u v) : V.mem V.empty v :=
    sy.2.2.1 u u _ sy.2.1 sy.2.1
      (fun i => ⟨fun h => (V.laws.empty_spec _ h).elim,fun h => (h.2 h.1).elim⟩)
  refine ⟨ν,⟨sig,mν,?_,?_,?_,?_,?_⟩,pushν⟩
  · intro a ma
    obtain ⟨u,mu,pu⟩ := mr.2 _ ma
    rw [pushν _ _ ma mu pu]
    exact pr.2.2.1 _ mu
  · rw [pushν _ _ (em sig) (em pr.1) (fun i =>
      ⟨fun h => (V.laws.empty_spec _ h).elim,fun h => (V.laws.empty_spec _ h.2).elim⟩)]
    exact pr.2.2.2.1
  · rw [pushν _ _ sig.2.1 pr.1.2.1 (fun i =>
      ⟨fun h => ⟨h,(mr.1.2 _ h).1⟩,And.left⟩)]
    exact pr.2.2.2.2.1
  · intro a d t ma md dis un
    have mt : V.mem t c := by
      obtain ⟨h,dh⟩ := difference V.laws y a
      obtain ⟨w,dw⟩ := difference V.laws h d
      have ss := fun z mz => (V.laws.power_spec _ _).mp (sig.1 z mz)
      refine sig.2.2.1 _ _ _ sig.2.1
        (sig.2.2.1 _ _ _ (sig.2.2.1 _ _ _ sig.2.1 ma dh) md dw) ?_
      intro i
      rw [un i,dw i,dh i]
      have := ss _ ma i
      have := ss _ md i
      tauto
    obtain ⟨u,mu,pu⟩ := mr.2 _ ma
    obtain ⟨v,mv,pv⟩ := mr.2 _ md
    obtain ⟨w,mw,pw⟩ := mr.2 _ mt
    rw [pushν _ _ ma mu pu,pushν _ _ md mv pv,pushν _ _ mt mw pw]
    refine pr.2.2.2.2.2.1 _ _ _ mu mv
      (fun i h l => dis _ ((pu i).mp h).2 ((pv i).mp l).2) ?_
    intro i
    rw [pw i,pu i,pv i,un]
    tauto
  · intro f a mf inc un
    have ma := sig.2.2.2 _ _ mf un
    obtain ⟨u,mu,pu⟩ := mr.2 _ ma
    obtain ⟨g,mg,pg⟩ := gather mr.1 mf (fun z hz => mr.2 _ (mf.2 _ hz).1)
    have ig : Inc V.toSets g := by
      intro n hn i hi
      obtain ⟨m,l⟩ := (pg _ hn _).mp hi
      exact (pg _ (V.laws.infinity.1.2 _ hn) _).mpr ⟨m,inc _ hn _ l⟩
    have ug : UnionSeq V.toSets g u := by
      intro i
      rw [pu i,un]
      exact ⟨fun ⟨m,n,hn,h⟩ => ⟨n,hn,(pg _ hn i).mpr ⟨m,h⟩⟩,
        fun ⟨n,hn,h⟩ => let t := (pg _ hn i).mp h; ⟨t.1,n,hn,t.2⟩⟩
    intro z
    rw [pushν _ _ ma mu pu,pr.2.2.2.2.2.2 _ _ mg ig ug]
    exact exists_congr fun n => and_congr_right fun hn => by
      rw [pushν _ _ (mf.2 n hn).1 (mg.2 n hn).1 (pg n hn)]

end
end IU11122
