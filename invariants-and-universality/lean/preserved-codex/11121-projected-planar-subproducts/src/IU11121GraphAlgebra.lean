import IU11121TraceIdeal
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def GraphPoint (V : ZFCModel.{0}) (i p f h : V.obj) :=
  V.Map h i p ∧ ∀ z, V.mem z i → V.app h z = V.ordered z (V.app f z)

theorem graph_point (mp : ProdSet V.toSets i y p) (mf : V.Map f i y) :
    ∃ h, GraphPoint V i p f h := by
  obtain ⟨R,hR⟩ := V.relate i p (V.env f)
    (fun s => ∃ y, V.atPair (s 2) (s 0) y ∧ s 1 = V.ordered (s 0) y) (by sets16410)
  obtain ⟨h,mh,ev⟩ := select hR (fun z hz =>
    ⟨_,(prod_mem mp).mpr ⟨hz,(mf.2 _ hz).1⟩,_,(mf.2 _ hz).2,rfl⟩)
  refine ⟨h,mh,?_⟩
  intro z hz
  obtain ⟨w,hw,e⟩ := ev z hz
  change V.atPair f z w at hw
  rw [map_at mf hw]
  exact e

def InverseFamily (V : ZFCModel.{0}) (i h d J : V.obj) :=
  ∀ s, V.mem s J ↔ ∃ a, V.mem a d ∧ Pre V.toSets i h a s

theorem inverse_family (sd : Sigma V.toSets p d) (mh : V.Map h i p) :
    ∃ J, InverseFamily V i h d J ∧ Sigma V.toSets i J := by
  obtain ⟨J,m⟩ := V.cut (V.power i) (push d (push i (V.env h)))
    (fun z => ∃ a, V.mem a (z 1) ∧ Pull V (z 2) (z 3) a (z 0)) (by unfold Pull; int16410)
  have fam : InverseFamily V i h d J := by
    intro s
    rw [m]
    exact ⟨fun ⟨_,a,ma,t⟩ => ⟨a,ma,(pull_iff mh).mp t⟩,
      fun ⟨a,ma,t⟩ => ⟨(V.laws.power_spec _ _).mpr (fun x mx => ((t _).mp mx).1),
        a,ma,(pull_iff mh).mpr t⟩⟩
  refine ⟨J,fam,fun _ l => ((m _).mp l).1,(fam _).mpr ⟨p,sd.2.1,
    fun z => ⟨fun hz => ⟨hz,(mh.2 _ hz).1⟩,And.left⟩⟩,?_,?_⟩
  · intro a b t ma mb dt
    obtain ⟨x,mx,px⟩ := (fam _).mp ma
    obtain ⟨y,my,py⟩ := (fam _).mp mb
    obtain ⟨w,dw⟩ := difference V.laws x y
    refine (fam _).mpr ⟨w,sd.2.2.1 _ _ _ mx my dw,?_⟩
    intro z
    rw [dt,px,py,dw]
    tauto
  intro f a mf un
  obtain ⟨R,hR⟩ := V.relate V.omega d (push f (push i (V.env h)))
    (fun e => ∃ t, V.atPair (e 2) (e 0) t ∧ Pull V (e 3) (e 4) (e 1) t)
    (by unfold Pull; int16410)
  obtain ⟨g,mg,val⟩ := select hR (by
    intro n hn
    obtain ⟨t,mt,pr⟩ := (fam _).mp (mf.2 n hn).1
    exact ⟨t,mt,_,(mf.2 _ hn).2,(pull_iff mh).mpr pr⟩)
  have eq (n) (hn : V.mem n V.omega) :
      Pre V.toSets i h (V.app g n) (V.app f n) := by
    obtain ⟨t,mt,pr⟩ := val n hn
    change V.atPair f n t at mt
    rw [map_at mf mt]
    exact (pull_iff mh).mp pr
  obtain ⟨t,mt,ut⟩ := union_event (V := V) sd mg
  refine (fam _).mpr ⟨t,mt,?_⟩
  intro z
  rw [un,ut]
  constructor
  · rintro ⟨n,hn,m⟩
    obtain ⟨hz,w⟩ := (eq n hn z).mp m
    exact ⟨hz,n,hn,w⟩
  exact fun ⟨hz,n,hn,w⟩ => ⟨n,hn,(eq _ hn z).mpr ⟨hz,w⟩⟩

end
end IU11121.Spectra
