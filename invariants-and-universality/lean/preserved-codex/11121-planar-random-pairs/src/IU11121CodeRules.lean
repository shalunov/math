import IU11121BlockSigma
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {b' c' f' g' : V.obj}
variable (P : Data V j x b c f g) (Q : Data V i y b' c' f' g') (L' : Lens V j x i y h p)

variable {W : ZFCModel.{0}} (R : RandomOver V W k) (G : Data V R.bits R.space R.events c f R.ν)

variable {F' : W.obj}

def ArrayBit {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k) (a : W.obj) :=
  W.Map a (R.old R.bits) W.two ∧ ∀ j v, V.mem j R.bits → V.mem v V.two →
    (W.app a (R.old j) = R.old v ↔ ∃ D, W.mem (R.old D) R.G ∧ Forcing.BitEvent V.toSets R.space j v D)

variable (ls : Lens V R.bits R.space i y h p)
include G Q ls

theorem read_negative (hd : V.mem d b') (df : Diff V.toSets y d a) :
    ReadsEvent R i h a ↔ ¬ ReadsEvent R i h d := by
  obtain ⟨t,ht,pre,_⟩ := ls.law_readout G Q hd
  obtain ⟨s,ds⟩ := difference V.laws R.space t
  have pr : Pre V.toSets R.space p a s := by
    intro z
    rw [ds,pre,df]
    exact ⟨fun m => ⟨m.1,(ls.mp.2 _ m.1).1,fun e => m.2 ⟨m.1,e⟩⟩,
      fun m => ⟨m.1,fun e => m.2.2 e.2⟩⟩
  rw [read_iff_filter Q R G (Q.diff Q.alg.2.1.2.1 hd df) ls pr,
    read_iff_filter Q R G hd ls pre,test_compl R G ht ds]

theorem read_union (mf : V.Map l V.omega b') (un : UnionSeq V.toSets l a) :
    ReadsEvent R i h a ↔ ∃ n, V.mem n V.omega ∧ ReadsEvent R i h (V.app l n) := by
  obtain ⟨r,mr,val⟩ := gather (V := V) (c := R.events) ls.mp mf
    (fun n hn => (ls.meas G Q).2 _ (mf.2 _ hn).1)
  obtain ⟨t,_,join⟩ := union_event (V := V) G.alg.2.1 mr
  have pre : Pre V.toSets R.space p a t := by
    intro z
    rw [join,un]
    constructor
    · rintro ⟨n,hn,m⟩
      have s := (val n hn z).mp m
      exact ⟨s.1,n,hn,s.2⟩
    · rintro ⟨m,n,hn,t⟩
      exact ⟨n,hn,(val n hn z).mpr ⟨m,t⟩⟩
  rw [read_iff_filter Q R G (Q.alg.2.1.2.2.2 _ _ mf un) ls pre,test_union R G mr join]
  exact exists_congr fun n => and_congr_right fun hn =>
    (read_iff_filter Q R G (mf.2 _ hn).1 ls (val _ hn)).symm

include G Q in
theorem read_bit (arr : ArrayBit R F') (hz : V.mem z i) (hv : V.mem v V.two)
    (hd : V.mem d b') (bit : Forcing.BitEvent V.toSets y z v d) :
    ReadsEvent R i h d ↔ W.app F' (R.old (V.app h z)) = R.old v := by
  have hj := (ls.mh.2 _ hz).1
  obtain ⟨t,_,bt⟩ := Forcing.bit_event V.laws R.product hj hv
  have pr : Pre V.toSets R.space p d t := by
    intro r
    rw [bt,bit]
    exact and_congr_right fun hr => by rw [ls.view _ hr _ hz,and_iff_right (ls.mp.2 _ hr).1]
  rw [read_iff_filter Q R G hd ls pr,arr.2 _ _ hj hv]
  exact ⟨fun g => ⟨t,g,bt⟩,fun ⟨a,g,ba⟩ =>
    (V.laws.ext a t (fun r => (ba r).trans (bt r).symm)) ▸ g⟩

omit G Q ls in
theorem bit_meas (alg : Algebra V i y b') (hz : V.mem z i) (hv : V.mem v V.two) :
    ∃ d, V.mem d b' ∧ Forcing.BitEvent V.toSets y z v d := by
  obtain ⟨m,e⟩ := Forcing.singleton_map V.laws z hv
  obtain ⟨d,hd,c,_⟩ := cylinder alg (Forcing.finite_singleton V.laws hz) m
  refine ⟨d,hd,fun r => (c _).trans (and_congr_right fun _ => ?_)⟩
  exact ⟨fun q => (q z ((Forcing.singleton_iff V.laws _ _).mpr rfl)).trans e,
    fun q t ht => by rw [(Forcing.singleton_iff V.laws _ _).mp ht,q,e]⟩

theorem read_basic_forward (arr : ArrayBit R F') (fin : FiniteSubset V.toSets u i)
    (ma : V.Map a u V.two) (cy : Cylinder V.toSets y u a d) (hit : ReadsEvent R i h d) :
    ∀ z, V.mem z u → W.app F' (R.old (V.app h z)) = R.old (V.app a z) := by
  intro z hz
  obtain ⟨e,he,bit⟩ := bit_meas Q.alg (fin.1 _ hz) (ma.2 _ hz).1
  apply (read_bit Q R G ls arr (fin.1 _ hz) (ma.2 _ hz).1 he bit).mp
  obtain ⟨q,m,dr⟩ := hit
  refine ⟨q,m,fun r hr => ?_⟩
  obtain ⟨t,td,cp⟩ := dr r hr
  obtain ⟨ty,v⟩ := (cy t).mp td
  exact ⟨t,(bit _).mpr ⟨ty,v z hz⟩,cp⟩

end
end IU11121.ProductSpace
