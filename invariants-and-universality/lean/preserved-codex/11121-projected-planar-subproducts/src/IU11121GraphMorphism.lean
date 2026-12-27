import IU11121GraphAlgebra
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def GraphSigma (V : ZFCModel.{0}) (i b c f J : V.obj) :=
  Generated V.toSets i J (fun a => V.mem a b ∨ ∃ t, V.mem t c ∧ Pre V.toSets i f t a)

theorem graph_generated (sb : Sigma V.toSets i b) (sc : Sigma V.toSets y c)
    (pr : Product V.toSets i b y c p d) (mf : V.Map f i y)
    (point : GraphPoint V i p f h) (fam : InverseFamily V i h d J)
    (sj : Sigma V.toSets i J) : GraphSigma V i b c f J := by
  refine ⟨sj,?_,?_⟩
  · rintro a (ma|⟨t,mt,pre⟩)
    · obtain ⟨v,av⟩ := V.cartesian a y
      have sub := (V.laws.power_spec _ _).mp (sb.1 _ ma)
      refine (fam _).mpr ⟨v,pr.2.2.1 _ ⟨a,y,ma,sc.2.1,av⟩,?_⟩
      intro z
      constructor
      · intro hz
        have zi := sub z hz
        exact ⟨zi,by rw [point.2 z zi]; exact (prod_mem av).mpr ⟨hz,(mf.2 _ zi).1⟩⟩
      rintro ⟨zi,m⟩
      rw [point.2 z zi] at m
      exact ((prod_mem av).mp m).1
    obtain ⟨v,av⟩ := V.cartesian i t
    refine (fam _).mpr ⟨v,pr.2.2.1 _ ⟨i,t,sb.2.1,mt,av⟩,?_⟩
    intro z
    rw [pre]
    refine and_congr_right fun hz => ?_
    rw [point.2 _ hz,prod_mem av,and_iff_right hz]
  intro K sk hK
  have meas : Meas V.toSets i K p d h := by
    apply generated_read sk pr.2 point.1
    rintro a ⟨u,v,mu,mv,av⟩
    obtain ⟨w,pw⟩ := project_event (V := V) mf v
    obtain ⟨s,ms,cap⟩ := cap_meas sk (hK _ (.inl mu)) (hK _ (.inr ⟨v,mv,pw⟩))
    refine ⟨s,ms,?_⟩
    intro z
    rw [cap,pw]
    by_cases hz : V.mem z i
    · rw [point.2 _ hz,prod_mem av]; tauto
    tauto
  intro a ma
  obtain ⟨v,mv,pv⟩ := (fam _).mp ma
  obtain ⟨s,ms,ps⟩ := meas.2 v mv
  exact pre_eq ps pv ▸ ms

def GraphImage (V : ZFCModel.{0}) (i b y c p d f J K : V.obj) :=
  GraphSigma V i b c f J ∧ V.Map K d J ∧ V.Onto K d J ∧
    (∀ a, V.mem a d → ∀ z, V.mem z (V.app K a) ↔ V.mem z i ∧ V.atPair a z (V.app f z)) ∧
    V.app K p = i ∧ V.Map f i y ∧
    (∀ a t w, V.mem a d → V.mem t d → Diff V.toSets a t w →
      Diff V.toSets (V.app K a) (V.app K t) (V.app K w)) ∧
    ∀ m a, V.Map m V.omega d → UnionSeq V.toSets m a →
      ∀ z, V.mem z (V.app K a) ↔ ∃ n, V.mem n V.omega ∧ V.mem z (V.app K (V.app m n))

theorem graph_image (sb : Sigma V.toSets i b) (sc : Sigma V.toSets y c)
    (pr : Product V.toSets i b y c p d) (mf : V.Map f i y) :
    ∃ J K, GraphImage V i b y c p d f J K := by
  obtain ⟨h,point⟩ := graph_point pr.1 mf
  obtain ⟨J,fam,sj⟩ := inverse_family pr.2.1 point.1
  obtain ⟨R,hR⟩ := V.relate d J (push i (V.env h))
    (fun z => Pull V (z 2) (z 3) (z 0) (z 1)) (by unfold Pull; int16410)
  obtain ⟨K,mK,m⟩ := select hR (by
    intro a ma
    obtain ⟨s,ps⟩ := project_event (V := V) point.1 a
    exact ⟨s,(fam _).mpr ⟨a,ma,ps⟩,(pull_iff point.1).mpr ps⟩)
  have ev (a) (ma : V.mem a d) : Pre V.toSets i h a (V.app K a) := (pull_iff point.1).mp (m a ma)
  refine ⟨J,K,graph_generated sb sc pr mf point fam sj,mK,?_,?_,?_,mf,?_,?_⟩
  · intro s ms
    obtain ⟨a,ma,ps⟩ := (fam _).mp ms
    exact ⟨a,ma,pre_eq (ev _ ma) ps⟩
  · intro a ma z
    rw [ev _ ma]
    exact and_congr_right fun hz => by rw [point.2 _ hz]; rfl
  · exact V.laws.ext _ _ fun z => (ev _ pr.2.1.2.1 z).trans
      ⟨And.left,fun hz => ⟨hz,(point.1.2 _ hz).1⟩⟩
  · intro a t w ma mt dw z
    rw [ev _ (pr.2.1.2.2.1 _ _ _ ma mt dw),ev _ ma,ev _ mt,dw]
    tauto
  intro g a mg un z
  rw [ev _ (pr.2.1.2.2.2 _ _ mg un),un]
  exact ⟨fun ⟨hz,n,hn,v⟩ => ⟨n,hn,(ev _ (mg.2 n hn).1 z).mpr ⟨hz,v⟩⟩,
    fun ⟨n,hn,v⟩ => let u := (ev _ (mg.2 n hn).1 z).mp v; ⟨u.1,n,hn,u.2⟩⟩

end
end IU11121.Spectra
