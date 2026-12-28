import IU11121RowsAllExtensions
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def AgreeCut (V : ZFCModel.{0}) (F G q w : V.obj) :=
  ∃ x y a e, w = V.ordered x y ∧ V.atPair F x a ∧ V.atPair G y e ∧
    (V.mem q a ↔ V.mem q e)

theorem agree_at (mf : V.Map F i S) (mg : V.Map G y S)
    (mx : V.mem x i) (mz : V.mem z y) :
    AgreeCut V F G q (V.ordered x z) ↔ (V.mem q (V.app F x) ↔ V.mem q (V.app G z)) := by
  constructor
  · rintro ⟨_,_,_,_,eq,h,k,r⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    rw [map_at mf h,map_at mg k]
    exact r
  exact fun h => ⟨_,_,_,_,rfl,(mf.2 _ mx).2,(mg.2 _ mz).2,h⟩

theorem agree_observed (bi : BorelI V.toSets i b) (sy : Sigma V.toSets y c)
    (prod : Product V.toSets i b y c p d) (mf : Meas V.toSets i b i b F)
    (mg : Meas V.toSets y c i b G) (q : V.obj) :
    IU11122.Observed V p d (AgreeCut V F G q) := by
  obtain ⟨e,me,read⟩ := complement_query bi q
  obtain ⟨u,mu,pu⟩ := mf.2 _ me
  obtain ⟨v,mv,pv⟩ := mg.2 _ me
  obtain ⟨l,dl⟩ := difference V.laws i u
  obtain ⟨r,dr⟩ := difference V.laws y v
  have ml := bi.2.1.2.2.1 _ _ _ bi.2.1.2.1 mu dl
  have mr := sy.2.2.1 _ _ _ sy.2.1 mv dr
  obtain ⟨A,ca⟩ := V.cartesian u v
  obtain ⟨B,cb⟩ := V.cartesian l r
  obtain ⟨w,mw,un⟩ := IU11122.prefix_event_pair prod.2.1
    (prod.2.2.1 A ⟨_,_,mu,mv,ca⟩) (prod.2.2.1 B ⟨_,_,ml,mr,cb⟩)
  refine ⟨_,mw,?_⟩
  intro t mt
  obtain ⟨x,z,mx,mz,rfl⟩ := (prod.1 _).mp mt
  rw [agree_at mf.1 mg.1 mx mz,un,prod_mem ca,prod_mem cb,dl,dr,pu,pv,read,read]
  have := (mf.1.2 _ mx).1
  have := (mg.1.2 _ mz).1
  tauto

theorem borel_graph (bi : BorelI V.toSets i b) (std : Standard V.toSets i b y c)
    (prod : Product V.toSets i b y c p d) (mh : Meas V.toSets i b y c h) :
    ∃ a, V.mem a d ∧ ∀ x z, V.mem x i → V.mem z y → (V.atPair a x z ↔ V.app h x = z) := by
  obtain ⟨G,g,mG,_,left⟩ := standard_retract bi std
  obtain ⟨F,mF,read⟩ := measurable_follow mh mG
  obtain ⟨Q,f,rq,mf,onto⟩ := IU11122.ratio_codes V
  let rel : IU16410.CohenRealization.GroundRelation V :=
    fun s q w => AgreeCut V (s 0) (s 1) q w
  have dr : IU16410.CohenRealization.InternallyCodedRelation V rel := by
    intro idx q w
    unfold rel AgreeCut
    int16410
  obtain ⟨a,ma,ev⟩ := IU11122.obs_all prod.2.1 (Y := Q) ⟨_,mf,onto⟩ dr (push F (V.env G))
    (fun q _ => agree_observed bi std.2.1 prod mF mG q)
  refine ⟨_,ma,?_⟩
  intro x z mx mz
  have atp := (prod.1 _).mpr ⟨x,z,mx,mz,rfl⟩
  change V.mem (V.ordered x z) a ↔ _
  rw [ev _ atp]
  have test (q) := agree_at (q := q) mF.1 mG.1 mx mz
  constructor
  · intro all
    have eq : V.app F x = V.app G z := by
      apply V.laws.ext
      intro q
      by_cases mq : V.mem q Q
      · exact (test q).mp (all q mq)
      exact iff_of_false
        (fun m => mq ((rq _).mpr (((interval_cut bi.1 (mF.1.2 _ mx).1).2.1 _ m).1)))
        (fun m => mq ((rq _).mpr (((interval_cut bi.1 (mG.1.2 _ mz).1).2.1 _ m).1)))
    rw [read _ mx] at eq
    exact (left _ (mh.1.2 _ mx).1).symm.trans ((congrArg (V.app g) eq).trans (left _ mz))
  intro eq q _
  exact (test q).mpr (by rw [read _ mx,eq])

end
end IU11121.Spectra.FreshRows
