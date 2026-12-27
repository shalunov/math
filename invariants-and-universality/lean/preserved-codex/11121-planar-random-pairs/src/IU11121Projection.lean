import IU11121ExactProduct
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

def Copies (V : ZFCModel.{0}) (h r v t : V.obj) :=
  ∀ i, V.mem i v → ∃ z y, V.atPair h i z ∧ V.atPair r z y ∧ V.atPair t i y

theorem dCopies (V : ZFCModel.{0}) (h r v t : Nat) :
    V.D (fun w => Copies V (w h) (w r) (w v) (w t)) := by unfold Copies; sets16410

theorem copies_iff (mh : V.Map h i j) (mr : V.Map r w V.two) (mt : V.Map t v V.two)
    (vi : V.sub v i) (hv : ∀ z, V.mem z v → V.mem (V.app h z) w) :
    Copies V h r v t ↔ ∀ z, V.mem z v → V.app t z = V.app r (V.app h z) := by
  constructor
  · intro c z hz
    obtain ⟨a,d,ha,rd,td⟩ := c z hz
    rw [map_at mh ha,map_at mr rd,map_at mt td]
  intro e z hz
  exact ⟨_,_,(mh.2 _ (vi _ hz)).2,(mr.2 _ (hv _ hz)).2,e z hz ▸ (mt.2 _ hz).2⟩

theorem copy_map (mh : V.Map h i j) (mr : V.Map r w V.two)
    (vi : V.sub v i) (hv : ∀ z, V.mem z v → V.mem (V.app h z) w) :
    ∃ t, V.Map t v V.two ∧ Copies V h r v t := by
  obtain ⟨R,hR⟩ := V.relate v V.two (push h (V.env r))
    (fun b => ∃ z, V.atPair (b 2) (b 0) z ∧ V.atPair (b 3) z (b 1)) (by sets16410)
  obtain ⟨t,mt,val⟩ := select hR (by
    intro z hz
    exact ⟨_,(mr.2 _ (hv _ hz)).1,_,(mh.2 _ (vi _ hz)).2,(mr.2 _ (hv _ hz)).2⟩)
  refine ⟨t,mt,fun z hz => ?_⟩
  obtain ⟨a,l,k⟩ := val z hz
  exact ⟨_,_,l,k,(mt.2 _ hz).2⟩

def View (V : ZFCModel.{0}) (x i h p : V.obj) :=
  ∀ r, V.mem r x → ∀ z, V.mem z i → V.app (V.app p r) z = V.app r (V.app h z)

theorem project_map (sx : Space V j x) (sy : Space V i y) (mh : V.Map h i j) :
    ∃ p, V.Map p x y ∧ View V x i h p := by
  obtain ⟨R,hR⟩ := V.relate x y (push h (V.env i))
    (fun w => Copies V (w 2) (w 0) (w 3) (w 1)) (dCopies V 5 0 6 1)
  obtain ⟨p,mp,val⟩ := select hR (by
    intro r hr
    obtain ⟨t,mt,cp⟩ := copy_map (V := V) mh ((sx _).mp hr) (fun _ h => h) (fun _ hz => (mh.2 _ hz).1)
    exact ⟨t,(sy _).mpr mt,cp⟩)
  exact ⟨p,mp,fun r hr => (copies_iff (V := V) mh ((sx _).mp hr)
    ((sy _).mp (mp.2 _ hr).1) (fun _ h => h) (fun _ hz => (mh.2 _ hz).1)).mp (val r hr)⟩

theorem project_event (mp : V.Map p x y) (d : V.obj) : ∃ t, Pre V.toSets x p d t := by
  obtain ⟨t,ht⟩ := V.cut x (push p (V.env d)) (fun z =>
    ∃ a, V.atPair (z 1) (z 0) a ∧ V.mem a (z 2)) (by sets16410)
  exact ⟨t,(pull_iff (V := V) mp).mp ht⟩

theorem ctrl_app (sx : Space V j x) (uj : V.sub u j) (ctl : Controls V x a u)
    (rx : V.mem r x) (tx : V.mem t x) (eq : ∀ z, V.mem z u → V.app r z = V.app t z) :
    V.mem r a ↔ V.mem t a := by
  have mr := (sx _).mp rx
  have mt := (sx _).mp tx
  apply ctl r t rx tx
  intro z l hz
  exact ⟨fun h => ((eq _ hz).symm.trans (map_at mr h)) ▸ (mt.2 _ (uj _ hz)).2,
    fun h => ((eq _ hz).trans (map_at mt h)) ▸ (mr.2 _ (uj _ hz)).2⟩

theorem view_support (sx : Space V j x) (sy : Space V i y) (mh : V.Map h i j)
    (mp : V.Map p x y) (rp : View V x i h p) (pre : Pre V.toSets x p d t)
    (vi : V.sub v i) (dep : Controls V y d v) (_wj : V.sub w j)
    (hv : ∀ z, V.mem z v → V.mem (V.app h z) w) : Controls V x t w := by
  intro r l rx lx same
  rw [pre,pre,and_iff_right rx,and_iff_right lx]
  apply ctrl_app sy vi dep (mp.2 _ rx).1 (mp.2 _ lx).1
  intro z hz
  rw [rp r rx _ (vi _ hz),rp l lx _ (vi _ hz)]
  have hj := (mh.2 z (vi _ hz)).1
  exact map_at ((sx _).mp rx) ((same _ _ (hv _ hz)).mpr (((sx _).mp lx).2 _ hj).2)

end
end IU11121.ProductSpace
