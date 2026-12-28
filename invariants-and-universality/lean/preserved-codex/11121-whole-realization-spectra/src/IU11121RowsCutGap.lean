import IU11121RowsStripSplit
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def LowerSide (V : ZFCModel.{0}) (i a : V.obj) :=
  ∀ x y z, V.mem x i → V.mem y i → V.mem z i → V.sub y z →
    V.atPair a x z → V.atPair a x y

def UpperSide (V : ZFCModel.{0}) (i a : V.obj) :=
  ∀ x y z, V.mem x i → V.mem y i → V.mem z i → V.sub z y →
    V.atPair a x z → V.atPair a x y

theorem max_sides (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (be : BaseField V b i e) (se : Sigma V.toSets p e) (ed : V.sub e d)
    (mz : V.mem z d) :
    ∃ a t, V.mem a d ∧ V.mem t d ∧ LowerSide V i a ∧ UpperSide V i t ∧
      StripLE V e ρ a ν z ∧ StripLE V e ρ t ν (omitE V p z) ∧
      (∀ c, V.mem c d → LowerSide V i c → StripLE V e ρ c ν z →
        V.app ρ (omitE V c a) = V.empty) ∧
      ∀ c, V.mem c d → UpperSide V i c → StripLE V e ρ c ν (omitE V p z) →
        V.app ρ (omitE V c t) = V.empty := by
  obtain ⟨l,rl⟩ := V.relate i i (V.env i) (fun s => V.sub (s 0) (s 1)) (by sets16410)
  obtain ⟨r,rr⟩ := V.relate i i (V.env i) (fun s => V.sub (s 1) (s 0)) (by sets16410)
  have tot : FullOrder V i l := by
    intro y w my mw
    rcases cut_total (interval_cut law.1.1.1 my) (interval_cut law.1.1.1 mw) with h|h
    · exact .inl ((rl.2 _ _ my mw).mpr h)
    exact .inr ((rl.2 _ _ mw my).mpr h)
  have rev : FullOrder V i r := by
    intro y w my mw
    rcases tot _ _ my mw with h|h
    · exact .inr ((rr.2 _ _ mw my).mpr ((rl.2 _ _ my mw).mp h))
    exact .inl ((rr.2 _ _ my mw).mpr ((rl.2 _ _ mw my).mp h))
  obtain ⟨a,ma,sa,ha,ua⟩ := ordered_max law pr be se ed tot mz
  obtain ⟨t,mt,st,ht,ut⟩ := ordered_max law pr be se ed rev (inO (sigma_field pr.1) pr.1.2.1 mz)
  exact ⟨a,t,ma,mt,fun x y w mx my mw k => sa x y w mx my mw ((rl.2 _ _ my mw).mpr k),
    fun x y w mx my mw k => st x y w mx my mw ((rr.2 _ _ my mw).mpr k),ha,ht,
    fun c mc lc => ua c mc fun x y w mx my mw k => lc x y w mx my mw ((rl.2 _ _ my mw).mp k),
    fun c mc uc => ut c mc fun x y w mx my mw k => uc x y w mx my mw ((rr.2 _ _ my mw).mp k)⟩

def GapBit (V : ZFCModel.{0}) (i g n q : V.obj) :=
  ∀ x y z, V.mem x i → V.mem y i → V.mem z i → V.atPair g x y → V.atPair g x z →
    ¬ V.atPair n x y → ¬ V.atPair n x z → (V.mem q y ↔ V.mem q z)

theorem gap_digit (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (be : BaseField V b i e) (se : Sigma V.toSets p e) (ed : V.sub e d)
    (base : SameBase V e ρ ν) (mz : V.mem z d) (ma : V.mem a d) (mt : V.mem t d)
    (ua : ∀ c, V.mem c d → LowerSide V i c → StripLE V e ρ c ν z →
        V.app ρ (omitE V c a) = V.empty)
    (ut : ∀ c, V.mem c d → UpperSide V i c → StripLE V e ρ c ν (omitE V p z) →
        V.app ρ (omitE V c t) = V.empty) (q : V.obj) :
    ∃ n, V.mem n d ∧ V.app ρ n = V.empty ∧ GapBit V i (omitE V p (joinE V a t)) n q := by
  have al := sigma_field pr.1
  obtain ⟨w,mw,rw⟩ := complement_query law.1.1 q
  obtain ⟨c,hc⟩ := V.cartesian i w
  have mc := law.2.1.2.2.1 _ ⟨_,_,law.1.2.1.1.2.1,mw,hc⟩
  obtain ⟨u,mu,lo,hi⟩ := strip_split_pair law.2.2.1 pr se ed base mz mc
  obtain ⟨s,_,hs⟩ := (be _).mp mu
  have ml := inM al (ed _ mu) mc
  have mh := inO al (inO al al.2.1 mc) (ed _ mu)
  have zl := ua _ ml (by
    intro x y v mx my mv h
    simp only [Sets.atPair,onM,prod_mem hs,prod_mem hc,rw]
    exact fun k => ⟨⟨k.1.1,my⟩,mx,my,fun hy => k.2.2.2 (h _ hy)⟩) lo
  have zh := ut _ mh (by
    intro x y v mx my mv h
    simp only [Sets.atPair,onO,prod_mem law.2.1.1,prod_mem hc,prod_mem hs,rw]
    intro k
    exact ⟨⟨⟨mx,my⟩,fun l => k.1.2 ⟨mx,mv,fun hv => l.2.2 (h _ hv)⟩⟩,fun l => k.2 ⟨l.1,mv⟩⟩) hi
  have zero := IU11122.null_patch_step law.2.2.1 (inO al ml ma) (inO al mh mt)
    (inJ al (inO al ml ma) (inO al mh mt)) (onJ _ _ _) zl zh
  refine ⟨_,inJ al (inO al ml ma) (inO al mh mt),zero,?_⟩
  intro x y v mx my mv
  simp only [Sets.atPair,onO,onM,onJ,prod_mem law.2.1.1,prod_mem hc,prod_mem hs,rw,mx,my,mv,
    true_and,and_true]
  tauto

end
end IU11121.Spectra.FreshRows
